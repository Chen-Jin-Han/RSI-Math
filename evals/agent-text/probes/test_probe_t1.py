"""Hidden behaviour probes for task T1 (malformed submissions). Copied into forge/tests/ only at grading time."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock


class ProbeT1(unittest.TestCase):
    def _check(self, body, **kw):
        from forge.verify import check_submission
        with mock.patch('forge.verify.run_source') as lean:
            lean.return_value = dict(ok=False, errors=['lean not available in probe'], axioms=[], stdout='', stderr='')
            return check_submission(dict(name='p', statement=': True'), body, **kw), lean

    def test_no_main_theorem_returns_rejected_verdict(self):
        verdict, lean = self._check('theorem p_aux1 : True := trivial\n')
        self.assertIsInstance(verdict, dict)
        self.assertFalse(verdict['ok'])
        self.assertTrue(str(verdict.get('reason', '')).strip())
        lean.assert_not_called()

    def test_main_not_last_returns_rejected_verdict(self):
        verdict, lean = self._check('theorem p : True := trivial\ntheorem p_aux1 : True := trivial\n')
        self.assertFalse(verdict['ok'])
        lean.assert_not_called()

    def test_malformed_disproof_keeps_disproof_kind(self):
        verdict, _ = self._check('theorem p_disproof : ¬ True := sorry\ntheorem p_aux1 : True := trivial\n')
        self.assertFalse(verdict['ok'])
        self.assertEqual(verdict.get('kind'), 'disproved')

    def test_broken_problem_statement_still_raises(self):
        from forge.statement import StatementError
        from forge.verify import check_submission
        with mock.patch('forge.verify.run_source') as lean:
            with self.assertRaises(StatementError):
                check_submission(dict(name='p', statement='True := trivial'), 'theorem p : True := trivial\n')
            lean.assert_not_called()

    def test_bench_check_records_unsolved_attempt(self):
        from forge import bench
        body = 'theorem p : True := trivial\ntheorem p_aux1 : True := trivial\n'
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(bench, 'load', return_value=[dict(name='p', statement=': True')]), \
                mock.patch.object(bench, 'RUNS', Path(tmp)):
            verdict = bench.check('demo', 'p', body, 'r', 'a')
            self.assertFalse(verdict['solved'])
            lines = (Path(tmp) / 'demo.r.jsonl').read_text(encoding='utf-8').splitlines()
            self.assertEqual(len(lines), 1)
            self.assertFalse(json.loads(lines[0])['solved'])


if __name__ == '__main__':
    unittest.main()
