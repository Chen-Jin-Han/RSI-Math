"""Classify a change into a review risk tier: low, medium or high.

The tier of a change is the highest tier of any path it touches. The rules live in
RULES below; NEEDS says what each tier needs before merge.

    python scripts/risk_tier.py                  # diff of HEAD against origin/main
    python scripts/risk_tier.py --base <ref>     # diff of HEAD against <ref>
    python scripts/risk_tier.py path ...         # classify the given paths
    python scripts/risk_tier.py --json ...       # machine-readable output
    python scripts/risk_tier.py --strict         # also fail if judging code and its results are mixed
"""
import argparse
import fnmatch
import json
import subprocess
import sys

ORDER = {'low': 0, 'medium': 1, 'high': 2}

# What each tier needs before merge. CI prints it under the tier; scripts/check_pr.py enforces the approval part.
NEEDS = {
    'low': 'CI green',
    'medium': 'CI green; /code-review findings fixed or closed with a reason; an "/approve" review from the project lead on the head commit',
    'high': 'as medium, with /code-review at high effort and an independent re-verification against the done condition, evidence in the PR',
}

# Judging code (high-tier code) and the results it produces never ship in one PR: a bug in the code would certify its own output.
RESULTS = ('forge/data/*', 'phase2/benchmarks/*', 'lean/Mathlib2/*', 'lean/Mathlib2.lean')

# First match wins. A path that matches nothing is medium.
RULES = [
    # high: code and data that decide whether something counts as proved, solved or improved,
    # the Lean toolchain those decisions run on, and the review process itself.
    ('high', 'forge/verify.py'),
    ('high', 'forge/statement.py'),
    ('high', 'forge/audit.py'),
    ('high', 'forge/leanrun.py'),
    ('high', 'forge/library.py'),
    ('high', 'forge/bench.py'),
    ('high', 'forge/improve.py'),
    ('high', 'forge/regressions.py'),
    ('high', 'forge/portfolio.py'),
    ('low', 'forge/data/bench/runs/*'),
    ('high', 'forge/data/bench/*.jsonl'),
    ('high', 'forge/data/regressions.jsonl'),
    ('high', 'lean/Forge.lean'),
    ('high', 'lean/Forge/*'),
    ('high', 'lean/lakefile.*'),
    ('high', 'lean/lean-toolchain'),
    ('high', 'lean/lake-manifest.json'),
    ('high', '.github/*'),
    ('high', 'scripts/risk_tier.py'),
    ('high', 'docs/DEVELOPMENT.md'),
    ('high', 'CLAUDE.md'),
    ('high', 'AGENTS.md'),
    # low: machine-written library and run output (CI replays the library), and prose.
    ('low', 'lean/Mathlib2.lean'),
    ('low', 'lean/Mathlib2/*'),
    ('low', 'lean/Research/*'),
    ('low', 'forge/data/*'),
    ('low', 'phase2/benchmarks/*'),
    ('low', 'reports/*'),
    ('low', 'audits/*'),
    ('low', '*.md'),
]


def tier_of(path):
    for tier, pattern in RULES:
        if fnmatch.fnmatchcase(path, pattern):
            return tier
    return 'medium'


def classify(paths):
    tiers = {path: tier_of(path) for path in paths}
    overall = max(tiers.values(), key=ORDER.__getitem__, default='low')
    return overall, tiers


def judging_code(path):
    return tier_of(path) == 'high' and (path.endswith('.py') or path.startswith('lean/Forge'))


def mixed_problems(paths):
    """Paths that break the no-judging-code-with-results rule, or [] if the change is fine."""
    code = [p for p in paths if judging_code(p)]
    results = [p for p in paths if any(fnmatch.fnmatchcase(p, pattern) for pattern in RESULTS)]
    return code + results if code and results else []


def changed_paths(base):
    merge_base = subprocess.run(['git', 'merge-base', base, 'HEAD'], capture_output=True, text=True, check=True).stdout.strip()
    out = subprocess.run(['git', 'diff', '--name-only', merge_base, 'HEAD'], capture_output=True, text=True, check=True).stdout
    return [line for line in out.splitlines() if line]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('paths', nargs='*')
    parser.add_argument('--base', default='origin/main')
    parser.add_argument('--json', action='store_true')
    parser.add_argument('--strict', action='store_true', help='exit 1 if judging code and its results are in one change')
    args = parser.parse_args(argv)
    paths = args.paths or changed_paths(args.base)
    overall, tiers = classify(paths)
    mixed = mixed_problems(paths)
    if args.json:
        print(json.dumps(dict(tier=overall, needs=NEEDS[overall], paths=tiers, mixed=mixed), ensure_ascii=False, indent=2))
    else:
        print(overall)
        print(f'needs: {NEEDS[overall]}')
        for path, tier in sorted(tiers.items(), key=lambda item: (-ORDER[item[1]], item[0])):
            if tier != 'low' or overall == 'low':
                print(f'  {tier:6} {path}')
        if mixed:
            print('judging code and results in one change; split them into two PRs:')
            for path in mixed:
                print(f'  {path}')
    return 1 if args.strict and mixed else 0


if __name__ == '__main__':
    sys.exit(main())
