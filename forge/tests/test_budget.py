import contextlib
import io
import json
import shlex
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from forge import bench, portfolio, provenance, scheduler, verify
from forge.__main__ import main


FAKE_AGENT = r'''
import json
import re
import sys
import time
from pathlib import Path

prompt = sys.stdin.read()
assert 'A previous attempt' not in prompt
scenario = sys.argv[1]
state = Path(sys.argv[2])
call = int(state.read_text()) + 1 if state.exists() else 1
state.write_text(str(call))
if scenario == 'outage' and call <= 5:
    print(json.dumps({"type": "thread.started", "thread_id": "fake"}))
    print(json.dumps({"type": "turn.failed", "error": {"message": "routing unavailable"}}))
    sys.exit(1)
kind = 'direct'
if 'Write the skeleton to' in prompt:
    kind = 'planner'
elif '(a closed statement;' in prompt:
    kind = 'prover'
match = re.search(r'(?:the skeleton to|Write to|the complete proof to) (.*?\.lean)', prompt)
if match:
    path = Path(match[1])
    name = path.name.split('.')[0]
    path.write_text(f'theorem {name} : True := by\n  ' + ('sorry' if kind == 'planner' else 'trivial'))
    print(kind, path)
if scenario in ('partial', 'timeout') and call == 1:
    if scenario == 'partial':
        for total in (30, 70):
            print(json.dumps({"method": "thread/tokenUsage/updated",
                              "params": {"tokenUsage": {"total": {"totalTokens": total}}}}), flush=True)
    time.sleep(60)
elif scenario != 'missing':
    tokens = int(scenario) if scenario.isdigit() else 100
    print(json.dumps({"type": "turn.completed", "usage": {"input_tokens": tokens - 30,
                      "cached_input_tokens": 20, "output_tokens": 30, "reasoning_output_tokens": 10}}))
'''


class TokenBudgetTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.agent = self.root / 'fake_agent.py'
        self.agent.write_text(FAKE_AGENT, encoding='utf-8')
        patches = contextlib.ExitStack()
        self.addCleanup(patches.close)
        patches.enter_context(mock.patch.object(bench, 'load', return_value=[dict(name='p', statement=': True')]))
        for module, attr, where in (
                (scheduler, 'RUNS', 'runs'), (scheduler, 'SCRATCH', 'scratch'),
                (portfolio, 'STATE_DIR', 'state'), (portfolio, 'LEGACY_STATE_DIR', 'legacy'),
                (bench, 'RUNS', 'bench-runs'), (provenance, 'SCRATCH', 'scratch')):
            patches.enter_context(mock.patch.object(module, attr, self.root / where))
        patches.enter_context(mock.patch.object(provenance, 'legacy_dirs', return_value=[]))

    def cli(self, *args):
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            self.assertIn(main(list(args)), (0, None))
        return json.loads(output.getvalue())

    def run_arm(self, arm, name, cap, usage='100', extra=()):
        agent = ' '.join(shlex.quote(arg) for arg in (sys.executable, str(self.agent), usage, str(self.root / (name + '.count'))))
        options = ['--all'] if arm == 'run' else ['--k', '1']
        return self.cli(arm, '--run', name, '--bench', 'fake', '--problems', 'p', '--workers', '4',
                        '--problem-tokens', str(cap), '--agent-cmd', agent, *options, *extra)

    def test_cli_charges_direct_attempts_and_portfolio_planner_and_prover_equally(self):
        holes = [dict(statement='1 = 1', hash='one'), dict(statement='True ∧ True', hash='two')]
        with mock.patch.object(bench, 'check', return_value=dict(ok=False, solved=False)), \
                mock.patch.object(verify, 'check_sketch', return_value=dict(ok=True, holes=holes)), \
                mock.patch.object(verify, 'check_submission', return_value=dict(ok=True, kind='proved')):
            direct = self.run_arm('run', 'direct', 200)
            planned = self.run_arm('portfolio', 'planned', 200)
        self.assertEqual(direct['tokens'], 200)
        self.assertEqual(planned['tokens'], 200)
        self.assertEqual(planned['solved'], 0)
        ledger = [json.loads(line) for line in (scheduler.RUNS / 'planned.jsonl').read_text().splitlines()]
        self.assertEqual([(row['mode'], row['tokens']) for row in ledger],
                         [('portfolio-sketch', 100), ('portfolio-lemma', 100)])
        drafts = list((self.root / 'scratch/agents/direct').rglob('p.lean'))
        self.assertEqual(len(drafts), 2)
        result = self.cli('run-compare', 'direct', 'planned')
        self.assertEqual(result['problems'], 1)
        for run in result['runs']:
            self.assertEqual({k: run['per_problem']['p'][k] for k in ('solved', 'tokens', 'attempts')},
                             dict(solved=False, tokens=200, attempts=2))

    def test_success_at_cap_and_resume(self):
        with mock.patch.object(bench, 'check', return_value=dict(ok=True, solved=True)), \
                mock.patch.object(verify, 'check_sketch', return_value=dict(ok=True, holes=[dict(statement='1 = 1', hash='one')])), \
                mock.patch.object(verify, 'check_submission', return_value=dict(ok=True, kind='proved')):
            direct = self.run_arm('run', 'direct', 200)
            planned = self.run_arm('portfolio', 'planned', 200)
            resumed = self.run_arm('portfolio', 'planned', 200)
        self.assertEqual((direct['calls'], direct['tokens']), (1, 100))
        self.assertEqual((planned['solved'], planned['tokens']), (1, 200))
        self.assertEqual((resumed['solved'], resumed['tokens'], resumed['calls']), (1, 200, 0))
        self.assertEqual([row['per_problem']['p']['solved'] for row in self.cli('run-compare', 'direct', 'planned')['runs']],
                         [True, True])

    def test_overshoot_is_charged_and_cannot_score(self):
        with mock.patch.object(bench, 'check', return_value=dict(ok=False, solved=False)) as check:
            result = self.run_arm('run', 'direct', 100, usage='60')
        check.assert_called_once()
        self.assertEqual((result['calls'], result['tokens'], result['outcomes']), (2, 120, {'unsolved': 2}))
        self.assertEqual(self.run_arm('run', 'direct', 100, extra=['--resume'])['calls'], 0)

    @contextlib.contextmanager
    def accepted_artifacts(self):
        with mock.patch.object(bench, 'check', return_value=dict(ok=True, solved=True)) as accepted, \
                mock.patch.object(verify, 'check_sketch', return_value=dict(ok=True, holes=[dict(statement='1 = 1', hash='one')])), \
                mock.patch.object(verify, 'check_submission', return_value=dict(ok=True, kind='proved')):
            yield accepted

    def test_missing_usage_still_checks_and_allows_further_calls(self):
        with self.accepted_artifacts():
            for arm in ('run', 'portfolio'):
                result = self.run_arm(arm, arm, 200, usage='missing', extra=['--timeout-charge', '100'])
                calls = 1 if arm == 'run' else 2
                self.assertEqual(result['calls'], calls)
                self.assertEqual(result['problem_usage']['p'], dict(tokens=100 * calls, calls=calls, missing_usage_calls=calls))

    def test_interrupted_call_is_charged_but_resume_can_continue(self):
        runner = scheduler.Scheduler('interrupted', problem_tokens=200, workers=1, timeout_charge=50)
        runner._journal_usage('call-id', 'p', None)
        with self.accepted_artifacts():
            result = self.run_arm('run', 'interrupted', 200, extra=['--resume', '--timeout-charge', '50'])
        self.assertEqual(result['calls'], 1)
        self.assertEqual(result['problem_usage']['p'], dict(tokens=150, calls=2, missing_usage_calls=1))
        with self.assertRaisesRegex(ValueError, 'cap changed'):
            scheduler.Scheduler('interrupted', problem_tokens=400, workers=1)

    def test_outage_cools_down_without_attempt_or_token_charge_and_resumes(self):
        with self.accepted_artifacts(), mock.patch.object(scheduler.Scheduler, '_probe', side_effect=AssertionError('extra call')):
            for arm, calls in [('run', 1), ('portfolio', 2)]:
                for cooldowns in (0, 1):
                    with self.subTest(arm=arm, cooldowns=cooldowns):
                        name = f'{arm}-{cooldowns}'
                        flags = ['--cooldown-minutes', '0', '--cooldowns', str(cooldowns)]
                        result = self.run_arm(arm, name, 300, usage='outage', extra=flags)
                        self.assertEqual(result['outcomes']['agent_error'], 5)
                        self.assertEqual(result['calls'], calls if cooldowns else 0)
                        self.assertEqual(result['tokens'], calls * 100 if cooldowns else 0)
                        self.assertEqual(scheduler.report(name)['calls'], result['calls'])
                        if cooldowns:
                            self.assertIn('retry_after_cooldown', [event['event'] for event in result['events']])
                        if arm == 'run':
                            flags += ['--resume']
                        resumed = self.run_arm(arm, name, 300, usage='outage', extra=flags)
                        self.assertEqual(resumed['calls'], 0 if cooldowns else calls)
                        self.assertEqual(resumed['tokens'], calls * 100)
                        if arm == 'portfolio':
                            self.assertEqual(resumed['solved'], 1)
                        else:
                            self.assertEqual(scheduler.compare([name])['runs'][0]['solved'], 1)

    def test_timeouts_check_written_artifacts_and_resume_in_both_arms(self):
        with self.accepted_artifacts(), mock.patch.object(scheduler.Scheduler, '_call_timeout', return_value=.45):
            for actual in ('partial', 'timeout'):
                for arm, calls in [('run', 1), ('portfolio', 2)]:
                    with self.subTest(actual=actual, arm=arm):
                        name = f'{arm}-{actual}'
                        flags = ['--timeout-charge', '90']
                        summary = self.run_arm(arm, name, 300, usage=actual, extra=flags)
                        expected = (70 if actual == 'partial' else 90) + (calls - 1) * 100
                        self.assertEqual(summary['problem_usage']['p'],
                                         dict(tokens=expected, calls=calls, missing_usage_calls=int(actual == 'timeout')))
                        log = [json.loads(line) for line in (scheduler.RUNS / f'{name}.jsonl').read_text().splitlines()]
                        self.assertTrue(log[0]['timed_out'])
                        self.assertNotEqual(log[0]['outcome'], 'agent_error')
                        self.assertEqual(scheduler.compare([name])['runs'][0]['solved'], 1)
                        if arm == 'run':
                            flags += ['--resume']
                        resumed = self.run_arm(arm, name, 300, usage=actual, extra=flags)
                        self.assertEqual((resumed['calls'], resumed['tokens']), (0, expected))

    def test_compare_warns_on_per_call_limit_mismatch(self):
        with self.accepted_artifacts():
            direct = self.run_arm('run', 'direct', 300, extra=['--task-minutes', '20'])
            planned = self.run_arm('portfolio', 'planned', 300)
        self.assertEqual((direct['call_seconds'], planned['call_seconds']), (1200, 2400))
        result = self.cli('run-compare', 'direct', 'planned')
        self.assertEqual(result['warning'], 'Rounds used different per-call time limits')
        self.assertEqual(result['call_seconds'], dict(direct=[1200], planned=[2400]))
