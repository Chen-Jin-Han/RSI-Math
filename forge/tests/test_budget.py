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
from pathlib import Path

prompt = sys.stdin.read()
assert 'A previous attempt' not in prompt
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
if sys.argv[1] != 'missing':
    print(json.dumps({"type": "turn.completed", "usage": {"input_tokens": int(sys.argv[1]) - 30,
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
        agent = ' '.join(shlex.quote(arg) for arg in (sys.executable, str(self.agent), usage))
        options = ['--all'] if arm == 'run' else ['--k', '1']
        return self.cli(arm, '--run', name, '--bench', 'fake', '--problems', 'p', '--workers', '4',
                        '--problem-tokens', str(cap), '--agent-cmd', agent, *options, *extra)

    def test_cli_charges_direct_attempts_and_portfolio_planner_and_prover_equally(self):
        holes = [dict(statement='True', hash='one'), dict(statement='True ∧ True', hash='two')]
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
                mock.patch.object(verify, 'check_sketch', return_value=dict(ok=True, holes=[dict(statement='True', hash='one')])), \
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

    def test_missing_usage_stops_both_arms(self):
        with mock.patch.object(bench, 'check') as direct_check, mock.patch.object(verify, 'check_sketch') as sketch_check:
            for arm in ('run', 'portfolio'):
                result = self.run_arm(arm, arm, 200, usage='missing')
                self.assertEqual(result['calls'], 1)
                self.assertEqual(result['problem_usage']['p']['missing_usage_calls'], 1)
        direct_check.assert_not_called()
        sketch_check.assert_not_called()

    def test_interrupted_call_cannot_resume_as_unspent_tokens(self):
        runner = scheduler.Scheduler('interrupted', problem_tokens=200, workers=1)
        runner._journal_usage('call-id', 'p', None)
        result = self.run_arm('run', 'interrupted', 200, extra=['--resume'])
        self.assertEqual(result['calls'], 0)
        self.assertEqual(result['problem_usage']['p'], dict(tokens=0, calls=1, missing_usage_calls=1))
        with self.assertRaisesRegex(ValueError, 'cap changed'):
            scheduler.Scheduler('interrupted', problem_tokens=400, workers=1)
