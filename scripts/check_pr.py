"""Check a pull request against the rules a reviewer would otherwise have to remember.

    python scripts/check_pr.py title "<title>"            # Conventional Commits, no doubled prefix
    python scripts/check_pr.py body <tier> < body.md       # medium/high: a non-empty Verification section
    python scripts/check_pr.py size --base <ref>           # warn when the code diff passes ~400 lines
    python scripts/check_pr.py approval <tier> <head_sha> < reviews.json
                                                           # medium/high: an "/approve" review on the head commit

Each command prints what is wrong and exits 1, or exits 0. `size` only warns.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from risk_tier import tier_of  # noqa: E402

TYPES = ('feat', 'fix', 'docs', 'test', 'refactor', 'perf', 'ci', 'build', 'chore', 'data', 'evals', 'revert')
TITLE = re.compile(r'(%s)(\([a-z0-9_./-]+\))?!?: \S.*' % '|'.join(TYPES))
REVERT = re.compile(r'Revert ".+"')  # what GitHub's Revert button writes
SIZE_LIMIT = 400
APPROVERS = ('OWNER', 'MEMBER', 'COLLABORATOR')  # author_association of people with access to the repo


def title_problems(title):
    if REVERT.fullmatch(title):
        return []
    if not TITLE.fullmatch(title):
        return [f'title is not Conventional Commits `type(scope): subject` with type in {", ".join(TYPES)}: {title!r}']
    subject = title.split(': ', 1)[1]
    if TITLE.fullmatch(subject):
        return [f'title repeats its type prefix: {title!r}']
    return []


def body_problems(body, tier):
    if tier == 'low':
        return []
    body = body.replace('\r\n', '\n')  # GitHub's web editor sends CRLF
    match = re.search(r'^## Verification[ \t]*\n(.*?)(?=^## |\Z)', body, flags=re.M | re.S)
    text = re.sub(r'<!--.*?-->', '', match.group(1), flags=re.S).strip() if match else ''
    if not text:
        return [f'{tier}-risk PR needs a "## Verification" section with at least one real run and its result']
    return []


def code_lines(base):
    merge_base = subprocess.run(['git', 'merge-base', base, 'HEAD'], capture_output=True, text=True, check=True).stdout.strip()
    out = subprocess.run(['git', 'diff', '--numstat', merge_base, 'HEAD'], capture_output=True, text=True, check=True).stdout
    total = 0
    for line in out.splitlines():
        added, deleted, path = line.split('\t', 2)
        if added != '-' and tier_of(path) != 'low':
            total += int(added) + int(deleted)
    return total


def approval_problems(reviews, tier, head):
    """An approval counts only on the commit it was given for; GitHub records that commit on every review."""
    if tier == 'low':
        return []
    for review in reviews:
        user = review.get('user') or {}
        if user.get('type') == 'Bot' or review.get('commit_id') != head or review.get('state') == 'DISMISSED' \
                or review.get('author_association') not in APPROVERS:
            continue
        if review.get('state') == 'APPROVED' or re.match(r'\s*/approve\b', review.get('body') or ''):
            return []
    return [f'{tier}-risk PR needs an "/approve" review (or an approval) from the project lead on head commit {head[:12]}']


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if not argv:
        print(__doc__)
        return 2
    command, rest = argv[0], argv[1:]
    if command == 'title':
        problems = title_problems(rest[0])
    elif command == 'body':
        problems = body_problems(sys.stdin.read(), rest[0])
    elif command == 'approval':
        problems = approval_problems(json.load(sys.stdin), rest[0], rest[1])
    elif command == 'size':
        base = rest[rest.index('--base') + 1] if '--base' in rest else 'origin/main'
        lines = code_lines(base)
        if lines > SIZE_LIMIT:
            print(f'::warning::{lines} changed lines of non-low-risk code (> {SIZE_LIMIT}); consider splitting into stacked PRs')
        return 0
    else:
        print(__doc__)
        return 2
    for problem in problems:
        print(f'::error::{problem}')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main())
