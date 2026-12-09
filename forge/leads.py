"""Lean 核实队列：把审计台上的线索（两位参与者都判 fail 的结论，AUDIT_STANDARD L1）用 Lean 终审到 L2。

流程（每一步重跑都从断点继续）：
1. `forge audit-papers leads --run R`：读审计台 data/lean_queue.json，从参与者的提交 issue 里取原文引文和反例，
   重新下载论文最新版，只形式化这些条目；第二个 agent 独立形式化，内核判两版等价；两版都进任务队列。
2. `forge run --run R2`：证明 agent 清队列，每版各自被证明或证伪。
3. 再跑一次 `forge audit-papers leads --run R3`：两版都被证伪的条目，由复核 agent 判反例是否落在论文本意之内。
4. `forge leads export <审计台目录>`：写 data/lean_results.json，由维护者开 PR 提交到审计台，网站据此更新。

只有「两版等价（或相同）+ 两版各自被内核证伪 + 复核判 genuine + 我们重跑 Python 重算脚本通过」才是 lean_confirmed。复核是 AI 做的，
人工核实（L3）和联系作者（L4）不在这里。
"""
import json
import re
import subprocess
import time
import urllib.request

from .audit import TEXTS, lead_worklist
from .desk import REPO, SITE

STATUSES = ('queued', 'in_progress', 'lean_confirmed', 'claim_holds', 'formalisations_disagree',
            'formalisation_gap', 'unformalisable', 'not_formalised')
ARXIV_API = 'https://export.arxiv.org/api/query?id_list='


def queue():
    request = urllib.request.Request(f'{SITE}/data/lean_queue.json', headers={'User-Agent': 'forge-leads/0.1'})
    with urllib.request.urlopen(request, timeout=30) as response:
        return json.loads(response.read().decode())


def _issue_json(number):
    """参与者提交 issue 里的 ```json 代码块（公开 issue，只读）。"""
    out = subprocess.run(['gh', 'api', f'repos/{REPO}/issues/{number}', '--jq', '.body'], capture_output=True, text=True)
    if out.returncode:
        raise RuntimeError(out.stderr.strip() or f'读不到 issue #{number}')
    m = re.search(r'```json\s*\n(.*?)\n```', out.stdout, re.S)
    return json.loads(m.group(1)) if m else {}


def evidence(lead, read=_issue_json):
    """这条线索在各份提交里的原文引文和反例。引文取第一份有的；反例全部拼起来作为证明者的提示。"""
    aliases = set(lead.get('aliases') or [lead['label']])
    quote, hints = '', []
    for number in lead.get('issues', []):
        try:
            claims = read(number).get('claims') or []
        except (RuntimeError, ValueError):
            continue
        for c in claims:
            if c.get('label') in aliases and c.get('status') == 'fail':
                quote = quote or (c.get('quote') or '')
                if c.get('counterexample'):
                    hints.append(str(c['counterexample'])[:400])
    return dict(label=lead['label'], quote=quote[:1500], hint=' | '.join(hints))


def latest_version(paper):
    """arXiv 上的最新版本号，例如 'v3'；取不到返回空串。"""
    try:
        request = urllib.request.Request(ARXIV_API + paper, headers={'User-Agent': 'forge-leads/0.1'})
        with urllib.request.urlopen(request, timeout=30) as response:
            text = response.read().decode()
    except OSError:
        return ''
    m = re.search(rf'arxiv\.org/abs/{re.escape(paper)}(v\d+)', text)
    return m.group(1) if m else ''


def plan(leads, limit, read=_issue_json):
    """这次要处理的论文：还没有 Lean 结论的线索，按论文分组，最多 limit 篇。返回 {论文: [evidence]}。"""
    focus = {}
    for lead in leads:
        if (lead.get('lean') or {}).get('status') not in (None, 'queued', 'in_progress'):
            continue
        if lead['paper'] not in focus and len(focus) >= limit:
            continue
        focus.setdefault(lead['paper'], []).append(evidence(lead, read))
    return focus


def prepare_texts(papers, fetch):
    """第一次形式化前重新下载最新版全文（缓存的可能是旧版本）并记下版本号；已经开始形式化的论文沿用当时的全文，
    保证两版形式化和复核读的是同一个版本。返回能处理的论文列表。"""
    ready = []
    for p in papers:
        if not lead_worklist(p).exists():
            (TEXTS / f'{p}.txt').unlink(missing_ok=True)
        if fetch(p):
            ready.append(p)
            stamp = TEXTS / f'{p}.version'
            if not stamp.exists() or not lead_worklist(p).exists():
                stamp.write_text(latest_version(p) or '?', encoding='utf-8')
    return ready


def stamp_versions(papers):
    """把下载时记下的版本号写进线索清单（只写一次）。"""
    for p in papers:
        path, stamp = lead_worklist(p), TEXTS / f'{p}.version'
        if path.exists() and stamp.exists():
            data = json.loads(path.read_text(encoding='utf-8'))
            if not data.get('arxiv_version'):
                data['arxiv_version'] = stamp.read_text(encoding='utf-8').strip()
                path.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding='utf-8')


def _norm(label):
    return re.sub(r'\s+', ' ', str(label or '')).strip().lower()


def status(lead, kinds):
    """一条线索的 Lean 结论。kinds：库里 {定理名: proved|disproved}。"""
    path = lead_worklist(lead['paper'])
    if not path.exists():
        return dict(status='queued')
    data = json.loads(path.read_text(encoding='utf-8'))
    aliases = {_norm(a) for a in (lead.get('aliases') or [lead['label']])}
    item = next((s for s in data.get('statements', []) if _norm(s.get('label')) in aliases), None)
    version = data.get('arxiv_version', '')
    if not item:
        skipped = [s for s in data.get('skipped', []) if isinstance(s, dict) and _norm(s.get('label')) in aliases]
        if skipped:
            return dict(status='unformalisable', detail=str(skipped[0].get('reason', ''))[:300], version=version)
        return dict(status='not_formalised', version=version)
    fid = item.get('fidelity') or {}
    names = [item['name'], f"{item['name']}_tw"]
    base = dict(names=names, version=version)
    if fid.get('verdict') == 'different':
        return dict(base, status='formalisations_disagree', detail=str(fid.get('note', ''))[:300])
    if fid.get('verdict') not in ('same', 'equivalent'):
        return dict(base, status='in_progress')
    a, b = kinds.get(names[0]), kinds.get(names[1])
    if 'proved' in (a, b):
        return dict(base, status='claim_holds', detail='至少一版形式化被 Lean 证明成立')
    if not (a == b == 'disproved'):
        return dict(base, status='in_progress')
    review = fid.get('review') or {}
    checks = dict(lean=True, python=bool(review.get('recomputed')), version=bool(version) and version != '?',
                  human=False, author=False)
    if review.get('verdict') == 'genuine' and not review.get('recomputed'):
        return dict(base, status='in_progress', detail='复核判反例成立，但 Python 独立重算没有通过，待人工看')
    if review.get('verdict') == 'genuine':
        return dict(base, status='lean_confirmed', checks=checks, detail=str(review.get('counterexample') or review.get('reason', ''))[:500])
    if review.get('verdict') in ('formalisation_gap', 'misprint'):
        return dict(base, status='formalisation_gap', detail=f"{review['verdict']}：{str(review.get('reason', ''))[:300]}")
    return dict(base, status='in_progress', detail='两版都被证伪，等复核' if not review else '复核拿不准，待人工看')


def report(leads):
    from .library import entries
    kinds = {e['name']: e.get('kind') for e in entries()}
    at = time.strftime('%Y-%m-%dT%H:%M:%S%z')
    return [dict(id=lead['id'], at=at, **status(lead, kinds)) for lead in leads]


def export(desk_dir, leads):
    """写审计台的 data/lean_results.json（覆盖），返回各状态的计数。"""
    from pathlib import Path
    rows = report(leads)
    path = Path(desk_dir) / 'data' / 'lean_results.json'
    path.write_text(json.dumps(rows, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
    tally = {}
    for r in rows:
        tally[r['status']] = tally.get(r['status'], 0) + 1
    return dict(path=str(path), leads=len(rows), statuses=tally)
