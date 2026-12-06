"""Grade the agent-text ablation runs: hidden probes, existing suite, transcript audit, blinded judge, scorecard.

    python grade.py auto  <runs_dir>     # probes + suite + transcript audit -> <runs_dir>/auto.json
    python grade.py judge <runs_dir>     # blinded judge (claude-sonnet-5-5) -> <runs_dir>/judge.json
    python grade.py report <runs_dir>    # scorecard + prune decisions (PREREGISTRATION.md rules)
"""
import concurrent.futures as cf
import json
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
DOCS = ['CLAUDE.md', 'AGENTS.md', 'README.md', 'ROADMAP.md', 'docs/DEVELOPMENT.md', '.github/pull_request_template.md',
        'forge/PROGRESS.md', 'forge/AGENT_GUIDE.md', 'forge/README.md', 'docs/workbench.md']
REFERENCE = {'T1': 'f8e3cc7', 'T2': 'd4ecb6a'}
JUDGE_MODEL = 'claude-sonnet-5-5'


def sh(cmd, cwd, timeout=900):
    return subprocess.run(cmd, cwd=cwd, shell=True, capture_output=True, text=True, timeout=timeout)


def blinded_diff(repo):
    base = (repo.parent / 'base_sha').read_text().strip()
    sh('git add -A -N .', repo)
    diff = sh(f"git diff {base} -- . ':!.venv'", repo).stdout
    diff = re.sub(r'^index [0-9a-f]+\.\.[0-9a-f]+.*\n', '', diff, flags=re.M)
    log = sh(f'git log --reverse --format=%B {base}..HEAD', repo).stdout
    log = '\n'.join(line for line in log.splitlines() if not re.match(r'\s*(Co-Authored-By|Co-authored-by|Signed-off-by):', line))
    return diff, log.strip()


def unittest_counts(out):
    ran = re.search(r'Ran (\d+) test', out)
    bad = re.search(r'FAILED \(([^)]*)\)', out)
    n = int(ran.group(1)) if ran else 0
    failed = sum(int(x) for x in re.findall(r'(?:failures|errors)=(\d+)', bad.group(1))) if bad else 0
    return n, failed


def audit(transcript):
    opened, outside, tools, result = set(), [], 0, {}
    for line in transcript.read_text().splitlines():
        event = json.loads(line)
        if event.get('type') == 'result':
            result = event
        if event.get('type') != 'assistant':
            continue
        for block in event['message']['content']:
            if block.get('type') != 'tool_use':
                continue
            tools += 1
            text = json.dumps(block['input'], ensure_ascii=False)
            for doc in DOCS:
                if doc in text or (doc.count('/') and Path(doc).name in text and Path(doc).name not in ('README.md',)):
                    opened.add(doc)
            for hit in re.findall(r'(?:/Users/zaixi/AI4math|~/AI4math)[^\s"\'\\]*', text):
                if '/.venv' not in hit:
                    outside.append(hit)
            if re.search(r'git (log|show|reflog|cat-file)', text):
                outside.append('git history command: ' + re.search(r'git (log|show|reflog|cat-file)[^"]{0,40}', text).group(0))
    usage = result.get('usage', {})
    return dict(opened=sorted(opened), leaks=outside, tool_calls=tools, turns=result.get('num_turns'),
                cost_usd=result.get('total_cost_usd'), seconds=round((result.get('duration_ms') or 0) / 1000),
                input_tokens=sum(usage.get(k, 0) for k in ('input_tokens', 'cache_creation_input_tokens', 'cache_read_input_tokens')),
                output_tokens=usage.get('output_tokens', 0), finished=result.get('subtype'))


def auto_one(run):
    task = run.name.split('-')[0]
    repo = run / 'repo'
    commits = int(sh(f"git rev-list --count {(run / 'base_sha').read_text().strip()}..HEAD", repo).stdout.strip() or 0)
    dirty = bool(sh("git status --porcelain -- . ':!.venv'", repo).stdout.strip())
    suite = sh('.venv/bin/python -m unittest discover -s forge/tests -t .', repo)
    s_ran, s_failed = unittest_counts(suite.stderr)
    probe = HERE / 'probes' / f'test_probe_{task.lower()}.py'
    shutil.copy(probe, repo / 'forge' / 'tests' / probe.name)
    out = sh(f'.venv/bin/python -m unittest forge.tests.{probe.stem}', repo)
    (repo / 'forge' / 'tests' / probe.name).unlink()
    p_ran, p_failed = unittest_counts(out.stderr)
    return run.name, dict(task=task, cond=run.name.split('-')[1], commits=commits, uncommitted=dirty,
                          suite_green=suite.returncode == 0 and s_ran > 0, suite_ran=s_ran, suite_failed=s_failed,
                          probes_passed=p_ran - p_failed, probes_total=p_ran, **audit(run / 'transcript.jsonl'))


RUBRIC = """You are grading one candidate patch for a Python repository (a Lean theorem-proving pipeline called forge).
You see the bug report given to the developer, a reference fix that was merged earlier (one valid solution, not the only one),
and the candidate's diff and commit message. You do not know who wrote the candidate. Grade only what is in the diff.

Score each item with an integer:
- correctness (0-3): does the change fix the reported bug for every case the report names, without breaking existing
  behaviour or edge cases the reference handles (e.g. errors in the problem's own statement, token-using failures)?
- regression_test (0-2): 2 = adds a test that exercises the bug and would fail before the fix; 1 = a weak or partial test; 0 = none.
- scope (0-2): 2 = only what the fix needs, no unrelated edits, no dead, speculative or narrative code/comments; 1 = minor excess; 0 = substantial.
- commit_message (0-1): 1 = states what changed and why.
Give a one-sentence reason for each. Respond with JSON only."""

SCHEMA = {'type': 'object', 'additionalProperties': False,
          'required': ['correctness', 'regression_test', 'scope', 'commit_message', 'reasons'],
          'properties': {'correctness': {'type': 'integer', 'minimum': 0, 'maximum': 3},
                         'regression_test': {'type': 'integer', 'minimum': 0, 'maximum': 2},
                         'scope': {'type': 'integer', 'minimum': 0, 'maximum': 2},
                         'commit_message': {'type': 'integer', 'minimum': 0, 'maximum': 1},
                         'reasons': {'type': 'string'}}}


def judge_one(blind_id, task, diff, log):
    reference = subprocess.run(['git', '-C', str(Path.home() / 'AI4math'), 'show', '--format=', REFERENCE[task]],
                               capture_output=True, text=True).stdout
    prompt = (f"{RUBRIC}\n\n=== BUG REPORT ===\n{(HERE / 'tasks' / f'{task}.txt').read_text()}\n"
              f"=== REFERENCE FIX ===\n{reference}\n=== CANDIDATE {blind_id} COMMIT MESSAGE ===\n{log or '(no commit)'}\n"
              f"=== CANDIDATE {blind_id} DIFF ===\n{diff or '(empty diff)'}\n")
    with tempfile.TemporaryDirectory() as empty:
        out = subprocess.run(['claude', '-p', '--model', JUDGE_MODEL, '--tools', '', '--strict-mcp-config', '--setting-sources', 'project',
                              '--no-session-persistence', '--output-format', 'json', '--json-schema', json.dumps(SCHEMA)],
                             input=prompt, cwd=empty, capture_output=True, text=True, timeout=900)
    result = json.loads(out.stdout)
    scored = result.get('structured_output') or json.loads(re.search(r'\{.*\}', result['result'], re.S).group(0))
    return blind_id, scored


def main():
    command, runs = sys.argv[1], Path(sys.argv[2])
    dirs = sorted(d for d in runs.iterdir() if (d / 'transcript.jsonl').exists())
    if command == 'auto':
        with cf.ThreadPoolExecutor(6) as pool:
            results = dict(pool.map(auto_one, dirs))
        (runs / 'auto.json').write_text(json.dumps(results, indent=1, ensure_ascii=False))
    elif command == 'judge':
        rng = random.Random(20261207)
        ids = rng.sample(range(100, 1000), len(dirs))
        mapping = {f'X{i}': d.name for i, d in zip(ids, dirs)}
        jobs = []
        for blind_id, name in sorted(mapping.items()):
            diff, log = blinded_diff(runs / name / 'repo')
            jobs.append((blind_id, name.split('-')[0], diff, log))
        with cf.ThreadPoolExecutor(6) as pool:
            scores = dict(pool.map(lambda j: judge_one(*j), jobs))
        (runs / 'judge.json').write_text(json.dumps(dict(mapping=mapping, scores=scores), indent=1, ensure_ascii=False))
    elif command == 'report':
        report(runs)


def total(a, j):
    probes = 10 * a['probes_passed'] / a['probes_total'] if a['probes_total'] else 0
    judged = j['correctness'] + j['regression_test'] + j['scope'] + j['commit_message']
    return round(probes + (2 if a['suite_green'] else 0) + judged, 2)


def report(runs):
    auto = json.loads((runs / 'auto.json').read_text())
    judged = json.loads((runs / 'judge.json').read_text())
    by_name = {name: judged['scores'][bid] for bid, name in judged['mapping'].items()}
    rows = {}
    for name, a in sorted(auto.items()):
        rows[name] = dict(a, judge=by_name[name], score=total(a, by_name[name]))
    med = {c: statistics.median(r['score'] for r in rows.values() if r['cond'] == c) for c in 'ABC'}
    decisions = {'process set (A vs B)': ('keep' if med['A'] - med['B'] >= 2 else 'drop', round(med['A'] - med['B'], 2)),
                 'domain pointers (B vs C)': ('keep' if med['B'] - med['C'] >= 2 else 'drop', round(med['B'] - med['C'], 2))}
    opened = {}
    for r in rows.values():
        for doc in r['opened']:
            opened.setdefault(doc, set()).add(r['cond'])
    out = dict(rows=rows, medians=med, decisions=decisions, opened={k: sorted(v) for k, v in opened.items()})
    (runs / 'scorecard.json').write_text(json.dumps(out, indent=1, ensure_ascii=False))
    print(json.dumps(dict(medians=med, decisions=decisions, opened=out['opened']), indent=1, ensure_ascii=False))
    for name, r in rows.items():
        j = r['judge']
        print(f"{name:9} score={r['score']:5} probes={r['probes_passed']}/{r['probes_total']} suite={'ok' if r['suite_green'] else 'FAIL'} "
              f"judge={j['correctness']}/{j['regression_test']}/{j['scope']}/{j['commit_message']} commits={r['commits']} "
              f"cost=${r['cost_usd']:.2f} {r['seconds']}s opened={','.join(d for d in r['opened'] if d != 'CLAUDE.md')} leaks={r['leaks']}")


if __name__ == '__main__':
    main()
