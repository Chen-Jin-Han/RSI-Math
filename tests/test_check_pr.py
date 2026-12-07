import importlib.util
import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1] / 'scripts'
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location('check_pr', SCRIPTS / 'check_pr.py')
check_pr = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_pr)

HEAD = 'a' * 40


class TitleTests(unittest.TestCase):
    def test_conventional_titles_pass(self):
        for title in ['fix(portfolio): a Codex outage is not a failed attempt', 'data: drop open task x (proved in S0062)',
                      'ci: run tests on every PR', 'feat(scheduler)!: memory gate', 'Revert "fix(x): y (#3)"']:
            self.assertEqual(check_pr.title_problems(title), [], title)

    def test_titles_seen_in_history_fail(self):
        for title in ['Parallel and cached library builds: shards import only what they use',
                      'data: data: drop open task x', 'Fix: something', 'fix:missing space']:
            self.assertTrue(check_pr.title_problems(title), title)


class BodyTests(unittest.TestCase):
    TEMPLATE = '## Why\n\nx\n\n## Verification\n\n<!-- 1–3 条 -->\n'

    def test_crlf_body_from_the_web_editor_passes(self):
        body = '## Why\r\n\r\nx\r\n\r\n## Verification\r\n\r\n- ran tests: OK\r\n'
        self.assertEqual(check_pr.body_problems(body, 'high'), [])

    def test_low_risk_needs_nothing(self):
        self.assertEqual(check_pr.body_problems('', 'low'), [])

    def test_empty_or_missing_verification_fails(self):
        self.assertTrue(check_pr.body_problems(self.TEMPLATE, 'medium'))
        self.assertTrue(check_pr.body_problems('## Why\n\nx\n', 'high'))

    def test_filled_verification_passes(self):
        body = self.TEMPLATE + '- `python -m unittest discover -s forge/tests -t .`: 150 OK\n\n## Scope\n\nx\n'
        self.assertEqual(check_pr.body_problems(body, 'high'), [])


class ApprovalTests(unittest.TestCase):
    def review(self, **kw):
        return dict(dict(user=dict(login='lead', type='User'), author_association='COLLABORATOR', commit_id=HEAD,
                         state='COMMENTED', body='/approve'), **kw)

    def test_approve_on_head_commit_passes(self):
        self.assertEqual(check_pr.approval_problems([self.review()], 'medium', HEAD), [])
        self.assertEqual(check_pr.approval_problems([self.review(state='APPROVED', body='')], 'high', HEAD), [])

    def test_approval_of_an_older_commit_does_not_count(self):
        self.assertTrue(check_pr.approval_problems([self.review(commit_id='b' * 40)], 'medium', HEAD))

    def test_bot_and_non_approve_reviews_do_not_count(self):
        self.assertTrue(check_pr.approval_problems([self.review(user=dict(login='x[bot]', type='Bot'))], 'high', HEAD))
        self.assertTrue(check_pr.approval_problems([self.review(body='looks fine, will /approve later?')], 'high', HEAD))

    def test_outsiders_and_dismissed_reviews_do_not_count(self):
        self.assertTrue(check_pr.approval_problems([self.review(author_association='NONE')], 'high', HEAD))
        self.assertTrue(check_pr.approval_problems([self.review(author_association='CONTRIBUTOR')], 'medium', HEAD))
        self.assertTrue(check_pr.approval_problems([self.review(state='DISMISSED')], 'high', HEAD))

    def test_low_risk_needs_no_approval(self):
        self.assertEqual(check_pr.approval_problems([], 'low', HEAD), [])


if __name__ == '__main__':
    unittest.main()
