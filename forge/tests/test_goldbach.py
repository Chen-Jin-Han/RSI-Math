import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from forge import bench, leanrun, portfolio, verify


class ExternalBenchTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.project = self.root / 'desk' / 'lean'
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
