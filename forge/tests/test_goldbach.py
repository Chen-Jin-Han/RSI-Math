import contextlib
import io
import json
import re
import subprocess
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from forge import bench, goldbach, leanrun, portfolio, provenance, scheduler, verify
from forge.__main__ import main
from forge.statement import StatementError, split_signature


class ExternalBenchTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.project = (self.root / 'desk' / 'lean').resolve()
        self.project.mkdir(parents=True)
        (self.project / 'lean-toolchain').write_text('leanprover/lean4:v4.36.0\n')
        for attr in ('BENCH', 'RUNS'):
            patch = mock.patch.object(bench, attr, self.root / attr.lower())
            patch.start()
            self.addCleanup(patch.stop)

    def import_tasks(self, *entries):
        source = self.root / 'gaps.json'
        source.write_text(json.dumps(dict(gaps=list(entries))), encoding='utf-8')
        return bench.import_set('desk', source, lean_project=self.project, goldbach=True,
                                task_ids=['L-exception'])

    def test_import_preserves_task_and_passes_project_to_checks(self):
        entry = dict(id='L-exception', file='lean/Desk/Exception.lean', module='Desk.Exception',
                     imports=['Desk.Definitions'], statement='∀ n : Nat, n = n')
        with mock.patch.object(bench, 'statement_hashes', return_value=['digest']) as hashes:
            result = self.import_tasks(entry, dict(entry, id='L-other'))
        self.assertEqual(result['imported'], 1)
        self.assertEqual(hashes.call_args.args[0], [': ' + entry['statement']])
        self.assertEqual(hashes.call_args.kwargs['imports'], ('Desk.Definitions',))
        self.assertEqual(hashes.call_args.kwargs['project'], str(self.project))
        item, = bench.load('desk')
        self.assertEqual(item['statement'], entry['statement'])
        self.assertEqual(item['imports'], entry['imports'])
        desk_proof = 'import Mathlib\nimport Desk.Definitions\n\ntheorem Desk.Exception : True := trivial\n'
        with mock.patch.object(verify, 'run_source', side_effect=RuntimeError('Lean called')) as run:
            with self.assertRaisesRegex(RuntimeError, 'Lean called'):
                bench.check('desk', item['name'], desk_proof, 'r', 'test')
        self.assertEqual(run.call_args.kwargs['project'], str(self.project))
        self.assertIn('import Desk.Definitions\n', run.call_args.args[0])
        self.assertNotIn('import Mathlib2\n', run.call_args.args[0])
        self.assertIn('theorem L_exception : True := trivial', run.call_args.args[0])
        self.assertIn('"proved" (∀ n : Nat, n = n)', run.call_args.args[0])
        self.assertFalse(bench.check('desk', item['name'], desk_proof.replace('Mathlib', 'Desk.Other'),
                                     'r', 'test')['ok'])
        with mock.patch.object(verify, 'run_source', side_effect=RuntimeError('Lean called')) as run:
            with self.assertRaisesRegex(RuntimeError, 'Lean called'):
                verify.check_sketch(portfolio._task(item), 'theorem L_exception : True := by\n  sorry')
        self.assertEqual(run.call_args.kwargs['project'], str(self.project))
        self.assertIn('"proved" (∀ n : Nat, n = n)', run.call_args.args[0])

    def test_lean_runs_in_selected_project(self):
        process = mock.Mock(returncode=0)
        process.communicate.return_value = ('', '')
        with mock.patch.object(leanrun, 'CHECKS', self.root / 'checks'), \
                mock.patch.object(leanrun, 'find_lake', return_value='lake'), \
                mock.patch.object(leanrun.subprocess, 'Popen', return_value=process) as popen:
            leanrun.run_source('theorem p : True := trivial', project=self.project)
        self.assertEqual(popen.call_args.kwargs['cwd'], self.project)

    def test_desk_tasks_use_desk_submission_rules(self):
        entry = dict(id='L-exception', file='lean/Desk/Exception.lean', module='Desk.Exception',
                     imports=['Desk.Definitions'], statement='∀ n : Nat, n = n')
        with mock.patch.object(bench, 'statement_hashes', return_value=['digest']):
            self.import_tasks(entry)
        item, = bench.load('desk')
        accepted = ('import Mathlib\nnoncomputable def helperValue : Nat := 3\n'
                    'private theorem helper_eq : helperValue = 3 := rfl\n'
                    'instance : Inhabited Nat := ⟨0⟩\n'
                    'theorem L_exception : ∀ n : Nat, n = n := fun _ => rfl\n')
        with mock.patch.object(verify, 'run_source', side_effect=RuntimeError('Lean called')) as run:
            with self.assertRaisesRegex(RuntimeError, 'Lean called'):
                bench.check('desk', item['name'], accepted, 'r', 'test')
        source = run.call_args.args[0]
        self.assertNotIn('namespace Mathlib2', source)
        self.assertIn('private theorem helper_eq', source)
        self.assertEqual(source.count('import Mathlib\n'), 1)
        self.assertIn('#forge_match', source)
        self.assertRegex(source, r'#forge_match "[0-9a-f]+" L_exception "proved"')
        disproof = 'theorem L_exception_disproof : ¬ (∀ n : Nat, n = n) := by\n  simp\n'
        with mock.patch.object(verify, 'run_source', side_effect=RuntimeError('Lean called')) as run:
            with self.assertRaisesRegex(RuntimeError, 'Lean called'):
                bench.check('desk', item['name'], disproof, 'r', 'test')
        self.assertRegex(run.call_args.args[0], r'#forge_match "[0-9a-f]+" L_exception_disproof "disproved"')
        sketch = ('import Mathlib\nnoncomputable def helperValue : Nat := 3\n'
                  'private theorem helper_eq : helperValue = 3 := by\n  sorry\n'
                  'theorem L_exception : ∀ n : Nat, n = n := by\n  intro n\n  sorry\n')
        with mock.patch.object(verify, 'run_source', side_effect=RuntimeError('Lean called')) as run:
            with self.assertRaisesRegex(RuntimeError, 'Lean called'):
                verify.check_sketch(item, sketch)
        source = run.call_args.args[0]
        self.assertNotIn('namespace Mathlib2', source)
        self.assertIn('noncomputable def helperValue', source)
        self.assertEqual(len(re.findall(r'forge_hole "[0-9a-f]{32}"', source)), 2)
        self.assertNotIn('placeholder', source)
        self.assertRegex(source, r'#forge_match "[0-9a-f]+" L_exception "proved"')
        with mock.patch.object(verify, 'run_source', side_effect=RuntimeError('Lean called')):
            bad = verify.check_sketch(item, 'import Desk.Other\n' + sketch)
        self.assertFalse(bad['ok'])
        self.assertIn('import Desk.Other', bad['reason'])
        rejected = {
            'import Desk.Other\ntheorem L_exception : ∀ n : Nat, n = n := fun _ => rfl\n': 'import Desk.Other',
            'theorem L_exception : ∀ n : Nat, n = n := by\n  sorry\n': 'sorry',
            'theorem other : True := trivial\n': 'L_exception',
        }
        with mock.patch.object(verify, 'run_source', side_effect=RuntimeError('Lean called')):
            for body, word in rejected.items():
                result = bench.check('desk', item['name'], body, 'r', 'test')
                self.assertFalse(result['ok'], body)
                self.assertIn(word, result['reason'])

    def test_both_arms_get_the_same_desk_rules(self):
        entry = dict(id='L-exception', file='lean/Desk/Exception.lean', module='Desk.Exception',
                     imports=['Desk.Definitions'], statement='∀ n : Nat, n = n')
        with mock.patch.object(bench, 'statement_hashes', return_value=['digest']):
            self.import_tasks(entry)
        item, = bench.load('desk')
        direct = goldbach.local_check(item, '/tmp/p.lean', blind=False)
        planner = portfolio._check_note(item, '/tmp/p.lean', 'portfolio-sketch-check', blind=False)
        for text in (direct, planner):
            self.assertIn(goldbach.DESK_RULES, text)
        self.assertIn('add_', goldbach.DESK_RULES)
        self.assertNotIn('attributes other than simp', scheduler.GOLDBACH_PROMPT)

    def test_desk_guard_can_come_from_a_newer_desk_checkout(self):
        with tempfile.TemporaryDirectory() as folder:
            guard = Path(folder) / 'goldbach.py'
            guard.write_text('def local_check_proof(lean_bytes, gap, repo_root):\n    raise SystemExit("REFUSED: newer guard")\n')
            goldbach._desk_guard.cache_clear()
            try:
                with mock.patch.dict('os.environ', {'FORGE_DESK_GUARD': str(guard)}):
                    with self.assertRaisesRegex(SystemExit, 'newer guard'):
                        goldbach._desk_guard('/nonexistent')(b'x', {}, Path(folder))
            finally:
                goldbach._desk_guard.cache_clear()

    def test_let_statement_keeps_original_text_for_hash_and_match(self):
        statement = 'let n : Nat := 1; let m := n + 1; m = 2'
        entry = dict(id='L-exception', file='lean/Desk/Exception.lean', module='Desk.Exception',
                     imports=[], statement=statement)
        info = dict(nonce='nonce', name='ForgeBench.b0', hash='digest')
        result = leanrun.Result(0, [dict(severity='information', data='FORGE_INFO ' + json.dumps(info))],
                                '', 0, False, 'nonce')
        with mock.patch.object(verify, 'run_source', return_value=result) as run:
            self.assertEqual(self.import_tasks(entry)['imported'], 1)
        self.assertIn(f'({statement}) := by', run.call_args.args[0])
        self.assertEqual(bench.load('desk')[0]['statement'], statement)
        with mock.patch.object(verify, 'run_source', side_effect=RuntimeError('Lean called')) as run:
            with self.assertRaisesRegex(RuntimeError, 'Lean called'):
                bench.check('desk', 'L_exception', 'theorem L_exception : True := trivial', 'r', 'test')
        self.assertIn(f'"proved" ({statement})', run.call_args.args[0])

    def test_instance_and_have_bindings_are_benchmark_terms(self):
        for term in ('letI := Classical.propDecidable; True',
                     'haveI := Classical.propDecidable; True',
                     'have n : Nat := 0; n = 0'):
            self.assertEqual(split_signature(': ' + term, allow_let=True), ('', term))
        with self.assertRaises(StatementError):
            split_signature(': True := by trivial', allow_let=True)

    def test_import_verifies_frozen_reference_and_keeps_prior_set_on_mismatch(self):
        entry = dict(id='L-exception', file='lean/Desk/Exception.lean', module='Desk.Exception',
                     imports=[], statement='have n := 0; n = 0')
        proof = self.project.parent / entry['file']
        proof.parent.mkdir()
        proof.write_text('theorem Desk.Exception : True := trivial\n', encoding='utf-8')
        with mock.patch.object(bench, 'statement_hashes', return_value=['digest']), \
                mock.patch.object(goldbach, 'build_imports') as build, \
                mock.patch.object(verify, 'check_reference', return_value=dict(ok=True, solved=True)) as verify_origin:
            self.assertEqual(self.import_tasks(entry)['imported'], 1)
            item, = bench.load('desk')
            self.assertEqual(item['origin'], entry['module'])
            self.assertEqual(item['imports'], [])
            self.assertEqual(verify_origin.call_args.args[1:], (entry['module'], 'digest'))
            self.assertEqual(build.call_args.args[1], [entry['module']])
            self.assertTrue(bench.check_desk_reference('desk', 'L_exception', proof)['solved'])
            self.assertFalse(bench.check_desk_reference('desk', 'L_exception', self.root / 'fake.lean')['ok'])
            self.assertFalse(bench.RUNS.exists())
            verify_origin.return_value = dict(ok=False, reason='Statement mismatch with the merged theorem')
            result = self.import_tasks(dict(entry, statement='False'))
            self.assertEqual((result['imported'], result['unfaithful']), (0, ['L_exception']))
            self.assertEqual(bench.load('desk'), [])

    def test_frozen_reference_compares_original_statement_and_standalone_hash(self):
        item = dict(name='L_exception', statement='have n := 0; n = 0', statement_format='term',
                    lean_project=str(self.project), imports=['Desk.Definitions'])
        origin = 'Desk.Exception'

        def checked(source, *, nonce, **_):
            self.assertIn('import Desk.Exception\n', source)
            self.assertIn('import Desk.Definitions\n', source)
            self.assertIn(f'#forge_match "{nonce}" Desk.Exception "proved" ({item["statement"]})', source)
            rows = [('FORGE_INFO', dict(name=origin, kind='theorem', hash='frozen', axioms=['propext'])),
                    ('FORGE_MATCH', dict(name=origin, ok=True))]
            messages = [dict(severity='information', data=tag + ' ' + json.dumps(dict(row, nonce=nonce)))
                        for tag, row in rows]
            return leanrun.Result(0, messages, '', 0, False, nonce)

        with mock.patch.object(verify, 'run_source', side_effect=checked):
            self.assertTrue(verify.check_reference(item, origin, 'frozen')['ok'])
            self.assertFalse(verify.check_reference(item, origin, 'different')['ok'])

    def test_clean_workspace_removes_target_transitive_importers_and_reference_proofs(self):
        desk = self.project.parent
        files = {
            'lean/Desk/Exception.lean': 'import Mathlib\ntheorem Desk.Exception : True := by\n  exact True.intro\n',
            'lean/Desk/Consumer.lean': '/- import Unrelated -/\nimport /- inline -/ Desk.Exception\n',
            'lean/Desk/Chain.lean': 'module\npublic meta import\n  Desk.Consumer\n',
            'lean/Desk/Sibling.lean': 'theorem Duplicate : True := by\n  exact True.intro\n',
            'lean/Desk/Allowed.lean': '-- import Desk.Exception\nimport Mathlib\n',
            'research/reference-proofs/reference.lean': '-- removed\n',
        }
        for name, source in files.items():
            path = desk / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source, encoding='utf-8')
        subprocess.run(['git', 'init', '-q', str(desk)], check=True)
        subprocess.run(['git', 'add', '.'], cwd=desk, check=True)
        (self.project / '.lake/packages').mkdir(parents=True)
        (self.project / '.lake/stale.olean').touch()
        destination = self.root / 'workspace'
        item = dict(name='L_exception', lean_project=str(self.project), task_file='lean/Desk/Exception.lean',
                    task_module='Desk.Exception', imports=['Desk.Allowed'])
        with mock.patch.object(goldbach, 'find_lake', return_value='lake'), \
                mock.patch.object(goldbach, 'subprocess') as process, \
                mock.patch.object(goldbach, 'run_source', return_value=leanrun.Result(0, [], '', 0, False, None)) as check:
            process.check_output.side_effect = lambda args, **kw: (str(self.root) if args[0] == 'lake'
                                                                   else subprocess.check_output(args, **kw))
            workspace = goldbach.prepare(item, destination)
        self.assertEqual(workspace.project, destination / 'lean')
        for name in ('Exception', 'Consumer', 'Chain', 'Sibling'):
            self.assertFalse((workspace.project / f'Desk/{name}.lean').exists())
        self.assertTrue((workspace.project / 'Desk/Allowed.lean').is_file())
        self.assertFalse((destination / 'research/reference-proofs').exists())
        self.assertFalse((destination / '.git').exists())
        self.assertFalse((workspace.project / '.lake/stale.olean').exists())
        self.assertTrue((desk / item['task_file']).is_file())
        process.run.assert_called_once_with(['lake', 'build', 'Desk.Allowed'], cwd=workspace.project,
                                            check=True, timeout=900, capture_output=False, text=False)
        check.assert_called_once_with('import Mathlib\nimport Desk.Allowed\n', project=workspace.project)
        with self.assertRaisesRegex(ValueError, 'ineligible'):
            goldbach.prepare(dict(item, imports=['Desk.Chain']), self.root / 'rejected')

    def test_sibling_proof_is_removed_or_blocks_a_required_import(self):
        desk = self.project.parent
        proof = '  have step_one : Nat := Nat.succ 2\n  exact Nat.zero_le step_one\n'
        files = {
            'lean/Desk/Exception.lean': 'theorem Desk.Exception : True := by\n' + proof,
            'lean/Desk/Sibling.lean': 'theorem Sibling : True := by\n' + proof.replace('  have', '    have'),
            'lean/Desk/Consumer.lean': 'import Desk.Sibling\n',
            'lean/Desk/Clean.lean': '--' + proof.splitlines()[0] + '\nimport Mathlib\n  simp\n',
            'research/copied.md': '```lean\n' + proof + '```\n',
        }
        for name, source in files.items():
            path = desk / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source, encoding='utf-8')
        subprocess.run(['git', 'init', '-q', str(desk)], check=True)
        subprocess.run(['git', 'add', '.'], cwd=desk, check=True)
        item = dict(name='L_exception', lean_project=str(self.project), task_file='lean/Desk/Exception.lean',
                    task_module='Desk.Exception', imports=['Desk.Clean'])
        allowed = goldbach.task_filter(item)
        self.assertFalse(allowed.blocked)
        self.assertEqual({str(path) for path, *_ in allowed.leaks}, {'lean/Desk/Sibling.lean', 'research/copied.md'})
        self.assertIn(Path('lean/Desk/Consumer.lean'), allowed.removed)
        blocked = dict(item, imports=['Desk.Consumer'])
        self.assertEqual(goldbach.task_filter(blocked).blocked,
                         (Path('lean/Desk/Consumer.lean'), Path('lean/Desk/Sibling.lean')))
        with self.assertRaisesRegex(ValueError, 'ineligible'):
            goldbach.prepare(blocked, self.root / 'rejected')
        report = goldbach.eligibility([item, blocked])
        self.assertEqual((report['eligible'], report['ineligible'], report['overlap_ge_80']), (1, 1, 2))

    def test_goldbach_copy_detection_uses_same_sources_in_both_arms(self):
        desk = self.project.parent
        source = self.project / 'Exception.lean'
        sibling = self.project / 'Sibling.lean'
        # 足够长（≥ DESK_MIN_SHARED 个片段）才算得上抄写；很短的证明独立写出来也会一样
        proof = ('  intro original\n'
                 + ''.join(f'  have step{k} : original + {k} ≤ original + {k} + 1 := Nat.le_succ (original + {k})\n'
                           for k in range(6))
                 + '  have previous : 0 ≤ original + 1 := Nat.zero_le (original + 1)\n'
                 '  exact le_trans (Nat.zero_le 0) previous\n')
        distinct = ('  intro other\n'
                    '  have separate : 0 ≤ other + 1 := by positivity\n'
                    '  exact Nat.le_of_lt (Nat.lt_succ_self _)\n'
                    '  simp\n  ring\n  omega\n  exact?\n')
        header = ' : (∀ problem : Nat, 0 ≤ problem + 1) := by\n'
        source.write_text('theorem Exception' + header + proof, encoding='utf-8')
        sibling.write_text('theorem Sibling' + header + proof + '  have sibling_code := Nat.add_comm 27 30\n', encoding='utf-8')
        independent = 'theorem L_exception' + header + distinct
        unrelated = self.project / 'Unrelated.lean'
        unrelated.write_text(independent, encoding='utf-8')
        subprocess.run(['git', 'init', '-q', str(desk)], check=True)
        subprocess.run(['git', 'add', '.'], cwd=desk, check=True)
        scratch = self.root / 'other-arm'
        scratch.mkdir()
        (scratch / 'prior.lean').write_text(independent, encoding='utf-8')
        item = dict(name='L_exception', statement=': True', lean_project=str(self.project),
                    task_file='lean/Exception.lean', task_module='Exception')
        renamed = ('theorem L_exception' + header +
                   proof.replace('original', 'different_name').replace('previous', 'next_step')
                   .replace(':= Nat.zero_le', ':=\n    Nat.zero_le'))
        with mock.patch.object(scheduler, 'RUNS', self.root / 'logs'), \
                mock.patch.object(bench, 'load', return_value=[item]), \
                mock.patch.object(bench, 'check_submission', return_value=dict(ok=True, kind='proved')), \
                mock.patch.object(provenance, 'SCRATCH', scratch), \
                mock.patch.object(provenance, 'legacy_dirs', side_effect=AssertionError('scratch consulted')):
            p = portfolio.Portfolio('planned', blind=True)
            for body, expect in [(source.read_text(), True), (renamed, True), (independent, False)]:
                result = bench.check('desk', item['name'], body, 'direct', 'scheduler', before=time.time() - 60,
                                     blind=True)
                self.assertEqual(result['copy']['copied'], expect, result['copy'])
                self.assertEqual(p._copy_of(body, item=item), result['copy']['source'] if expect else None)
            with mock.patch.object(provenance, 'check_task', side_effect=AssertionError('desk copy check consulted')):
                full = bench.check('desk', item['name'], source.read_text(), 'full', 'scheduler', before=time.time())
                self.assertTrue(full['solved'])
                self.assertIsNone(full['copy'])
                self.assertIsNone(portfolio.Portfolio('planned-full')._copy_of(source.read_text(), item=item))
        self.assertEqual(list(provenance.sources(time.time(), roots=[])), [])

    def test_both_cli_arms_use_the_full_checkout_unless_blind(self):
        item = dict(name='L_exception', statement='True', statement_format='term', lean_project=str(self.project),
                    task_file='lean/Exception.lean', task_module='Exception')
        source = self.project.parent / item['task_file']
        source.write_text('theorem Exception : True := by\n  exact True.intro\n', encoding='utf-8')
        (self.project / '.lake/packages').mkdir(parents=True)
        subprocess.run(['git', 'init', '-q', str(self.project.parent)], check=True)
        subprocess.run(['git', 'add', '.'], cwd=self.project.parent, check=True)
        launches = []

        def launch(command, *, cwd, **_):
            visible = (cwd.parent / item['task_file']).is_file()
            launches.append((command, cwd, visible))
            child = mock.Mock(returncode=0)
            child.communicate.return_value = ('tokens used\n100\n', '')
            return child

        def cli(*args):
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                status = main(list(args))
            return status, json.loads(output.getvalue())

        with mock.patch.object(scheduler, 'SCRATCH', self.root / 'scratch'), \
                mock.patch.object(scheduler, 'RUNS', self.root / 'logs'), \
                mock.patch.object(portfolio, 'STATE_DIR', self.root / 'state'), \
                mock.patch.object(bench, 'load', return_value=[item]), \
                mock.patch.object(goldbach, 'find_lake', return_value='lake'), \
                mock.patch.object(goldbach, 'subprocess') as lake, \
                mock.patch.object(goldbach, 'run_source', return_value=leanrun.Result(0, [], '', 0, False, None)), \
                mock.patch.object(scheduler, 'find_codex', return_value='codex'), \
                mock.patch.object(scheduler, 'subprocess', wraps=subprocess) as agent_process:
            lake.check_output.side_effect = lambda args, **kw: (str(self.root) if args[0] == 'lake'
                                                                else subprocess.check_output(args, **kw))
            agent_process.Popen.side_effect = launch
            for arm in ('run', 'portfolio'):
                for blind in (False, True):
                    name = f'{arm}-{blind}'
                    flags = ['--blind'] if blind else []
                    if arm == 'run' and blind:
                        bench.RUNS.mkdir(exist_ok=True)
                        earlier = dict(problem=item['name'], solved=True, agent='scheduler', blind=False)
                        (bench.RUNS / 'desk.full.jsonl').write_text(json.dumps(earlier) + '\n', encoding='utf-8')
                    if arm == 'portfolio':
                        flags += ['--k', '1']
                    status, result = cli(arm, '--run', name, '--bench', 'desk', '--workers', '1',
                                         '--problems', item['name'], '--problem-tokens', '100', *flags)
                    self.assertEqual(status, 0)
                    self.assertEqual((result['blind'], result['tokens'], result['calls']), (blind, 100, 1))
                    command, cwd, visible = launches[-1]
                    self.assertEqual(visible, not blind)
                    self.assertEqual(command[command.index('-C') + 1], str(cwd))
                    if blind:
                        self.assertNotEqual(cwd, self.project)
                        self.assertIn('permissions.forge-bench.network.enabled=false', command)
                        self.assertIn('web_search="disabled"', command)
                    else:
                        self.assertEqual(cwd, self.project)
                        self.assertIn('permissions.forge-desk.extends=":workspace"', command)
                        self.assertIn('permissions.forge-desk.network.enabled=true', command)
                        self.assertIn('web_search="live"', command)
                    for suffix in ('.jsonl', '.usage.jsonl'):
                        rows = (scheduler.RUNS / f'{name}{suffix}').read_text().splitlines()
                        self.assertTrue(rows)
                        self.assertTrue(all(json.loads(row)['blind'] is blind for row in rows))
            self.assertEqual(len(launches), 4)
            status, error = cli('run-compare', 'run-True', 'portfolio-False')
            self.assertEqual((status, error), (1, dict(ok=False, reason='Cannot compare blind and non-blind rounds')))
            for blind in (False, True):
                status, comparison = cli('run-compare', f'run-{blind}', f'portfolio-{blind}')
                self.assertEqual(status, 0)
                self.assertEqual([row['blind'] for row in comparison['runs']], [blind, blind])
            with self.assertRaisesRegex(ValueError, 'different blind mode'):
                scheduler.Scheduler('run-True', problem_tokens=100)
            source.unlink()
            with self.assertRaisesRegex(ValueError, 'requires solved Goldbach tasks'):
                cli('run', '--run', 'open-blind', '--bench', 'desk', '--blind')
