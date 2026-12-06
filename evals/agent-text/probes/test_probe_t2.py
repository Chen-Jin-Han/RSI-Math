"""Hidden behaviour probes for task T2 (agent outage). Copied into forge/tests/ only at grading time."""
import tempfile
import threading
import unittest
from pathlib import Path
from unittest import mock


class ProbeT2(unittest.TestCase):
    def _runner(self, root):
        from forge import portfolio
        runner = portfolio.Portfolio('t-out', workers=1, max_tasks=1000, dry_run=True)
        runner.items = {'p': dict(name='p', statement=': True')}
        runner.state = dict(run='t-out', problems={'p': dict(set='s', solved_by=None, dags={'d1': dict(skeleton='', holes=[dict(lemma='L', args=[])], status='open')})},
                            lemmas={'L': dict(set='s', problem='p', statement='True', hash='h', status='open', dags=['d1'], attempts=1)})
        runner.file_lock, runner.lemma_seconds, runner.scratch, runner.lemma_attempts = threading.Lock(), 60, root / 'scratch', 2
        runner.queue, runner.split, runner.depth = [], 0, 1
        (root / 'scratch' / 'a1').mkdir(parents=True)
        return runner

    def _lemma_with(self, invoke_result):
        from forge import portfolio
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        with mock.patch.object(portfolio, 'STATE_DIR', root / 'pf'), mock.patch('forge.scheduler.RUNS', root / 'runs'), \
                mock.patch('forge.scheduler.DATA', root), mock.patch.object(portfolio.bench, 'load', return_value=[dict(name='p', statement=': True')]):
            runner = self._runner(root)
            with mock.patch.object(runner, '_invoke', return_value=invoke_result):
                runner._lemma('a1', 'p', 'L')
        return runner

    def test_agent_error_is_not_an_attempt_and_is_requeued(self):
        runner = self._lemma_with((1, '', None, False))
        self.assertEqual(runner.state['lemmas']['L']['attempts'], 1)
        self.assertEqual(runner.state['lemmas']['L']['status'], 'open')
        self.assertIn(('lemma', 'p', 'L'), [tuple(x) for x in runner.queue])
        self.assertEqual(runner.records[-1]['outcome'], 'agent_error')

    def test_failure_that_used_tokens_still_counts(self):
        runner = self._lemma_with((1, '', 1234, False))
        self.assertEqual(runner.state['lemmas']['L']['attempts'], 2)
        self.assertNotEqual(runner.records[-1]['outcome'], 'agent_error')

    def _scheduler(self, tmp, **kw):
        from forge import scheduler
        runner = scheduler.Scheduler('t-err', workers=1, max_tasks=10, dry_run=True, max_failures=1000, **kw)
        runner.log = Path(tmp) / 't-err.jsonl'
        return runner

    def test_scheduler_cools_down_then_stops_after_agent_errors(self):
        from forge import scheduler
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(scheduler, 'RUNS', Path(tmp)):
            runner = self._scheduler(tmp, agent_error_limit=3, cooldowns=1)
            for _ in range(3):
                runner._record(dict(mode='x', outcome='agent_error', progress=False, exit=1, tokens=0))
            self.assertGreater(runner.paused_until, 0)
            self.assertFalse(runner.stop_reason)
            runner.paused_until = 0
            runner._record(dict(mode='x', outcome='unsolved', progress=False, exit=0, tokens=500))
            for _ in range(3):
                runner._record(dict(mode='x', outcome='agent_error', progress=False, exit=1, tokens=0))
            self.assertTrue(runner.stop_reason)

    def test_errors_that_used_tokens_do_not_trip_the_limit(self):
        from forge import scheduler
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(scheduler, 'RUNS', Path(tmp)):
            runner = self._scheduler(tmp, agent_error_limit=3, cooldowns=1)
            for _ in range(5):
                runner._record(dict(mode='x', outcome='timeout', progress=False, exit=1, tokens=900))
            self.assertEqual(runner.paused_until, 0)
            self.assertFalse(runner.stop_reason)

    def test_default_scheduler_unchanged(self):
        from forge import scheduler
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(scheduler, 'RUNS', Path(tmp)):
            runner = self._scheduler(tmp)
            for _ in range(10):
                runner._record(dict(mode='x', outcome='agent_error', progress=False, exit=1, tokens=0))
            self.assertFalse(runner.stop_reason)

    def test_cli_portfolio_uses_limit_5_and_6_cooldowns(self):
        from forge import __main__ as cli
        with mock.patch('forge.portfolio.Portfolio') as P:
            P.return_value.run_portfolio.return_value = {}
            try:
                cli.main(['portfolio', '--bench', 'fc_pilot', '--problems', 'p', '--run', 'x'])
            except SystemExit:
                pass
        self.assertTrue(P.called, 'forge portfolio did not construct Portfolio')
        kw = P.call_args.kwargs
        self.assertEqual(kw.get('agent_error_limit'), 5)
        self.assertEqual(kw.get('cooldowns'), 6)


if __name__ == '__main__':
    unittest.main()
