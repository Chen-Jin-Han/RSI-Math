"""从论文审计台领论文。论文池、领取和计分都在审计台（https://lizaixi01.github.io/paper-audit-desk/），
本项目只做 Lean：领到的论文用 `forge audit-papers desk` 做双人形式化和内核判定，结果由审计台维护者导出到站点。

「没人审过」= 审计台待领池里、没有任何领取或提交记录、站点和本地都没有体检结果的论文。按引用数从高到低排（知名论文有赏金）。
领取走审计台的机器人：开一个标题为 `claim <编号>` 的 issue，规则和参与者一样（每人同时最多 50 篇，24 小时没交就释放）。
"""
import json
import os
import subprocess
import urllib.request

from .leanrun import DATA

SITE = os.environ.get('FORGE_DESK_SITE', 'https://lizaixi01.github.io/paper-audit-desk')
REPO = os.environ.get('FORGE_DESK_REPO', 'lizaixi01/paper-audit-desk')
PAPERS = DATA / 'papers'
MAX_CLAIMS = 50


def get(name):
    """站点上的 data/<name>。"""
    request = urllib.request.Request(f'{SITE}/data/{name}', headers={'User-Agent': 'forge-desk/0.1', 'Cache-Control': 'no-cache'})
    with urllib.request.urlopen(request, timeout=30) as response:
        return json.loads(response.read().decode())


def snapshot():
    return {name: get(f'{name}.json') for name in ('tasks', 'claims', 'submissions', 'papers')}


def unaudited(snap):
    """没人审过的待领论文，按引用数从高到低。"""
    touched = set(snap['claims']) | {s['paper'] for s in snap['submissions']} | {p['id'] for p in snap['papers']}
    rows = [t for t in snap['tasks'] if t['id'] not in touched and not (PAPERS / f'{t["id"]}.json').exists()]
    return sorted(rows, key=lambda t: -(t.get('citations') or 0))


def mine(snap, me):
    """我领着、还在有效期里的论文。"""
    return [p for p, c in snap['claims'].items() if c.get('user') == me and c.get('status') == 'claimed']


def whoami():
    out = subprocess.run(['gh', 'api', 'user', '--jq', '.login'], capture_output=True, text=True)
    if out.returncode:
        raise RuntimeError(out.stderr.strip() or 'gh 未登录：先运行 gh auth login')
    return out.stdout.strip()


def claim(paper):
    """在审计台开 claim issue，机器人登记（几十秒后在站点生效）。返回 issue 链接。"""
    out = subprocess.run(['gh', 'issue', 'create', '-R', REPO, '--title', f'claim {paper}',
                          '--body', f'领取 https://arxiv.org/abs/{paper} 进行 Lean 审计（forge audit-papers desk）。'],
                         capture_output=True, text=True)
    if out.returncode:
        raise RuntimeError(out.stderr.strip() or 'gh issue create 失败')
    return out.stdout.strip()


def pick(snap, me, limit, has_text):
    """这次要体检的论文：先是我已经领着的，再从没人审过的里按知名度补到 limit 篇（不超过每人 MAX_CLAIMS 篇的领取上限）。
    has_text(编号) 为假（arXiv 没有 HTML 全文）的跳过、不领。返回 (要体检的, 要新领的, 跳过的)。"""
    held = mine(snap, me)
    ready = [p for p in held if has_text(p)][:limit]
    room = min(limit - len(ready), MAX_CLAIMS - len(held))
    new, skipped = [], []
    for t in unaudited(snap):
        if len(new) >= room:
            break
        (new if has_text(t['id']) else skipped).append(t['id'])
    return ready + new, new, skipped
