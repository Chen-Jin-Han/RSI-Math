"""论文池：等待体检的 arXiv 论文，一篇一个文件 forge/data/pool/<编号>.json。

谁都可以往池里加论文（`forge pool add`，再开数据 PR）。加之前先查三处，做过的不收：
1. 池里已经有了（别人已经加过）；
2. 本项目已经体检过（forge/data/papers/<编号>.json 存在）；
3. DeepMind formal-papers 已经整篇形式化过（github.com/google-deepmind/formal-papers-<年份>/arxiv/<编号>）。
一篇一个文件，两个人在不同 PR 里加同一篇会在同一路径上冲突，重复在合并时就能看出来。

领取（照哥德巴赫台 / 论文审计台）：`forge pool claim [编号]` 在仓库开一个标题为 `claim <编号>` 的 issue，
不用另配机器人。每人同时最多 3 篇，24 小时没交就过期；同一篇有多人领，最早开 issue 的人算数。
体检完（命题清单入库）就算交了，`forge pool release` 主动放弃。
"""
import getpass
import json
import os
import re
import subprocess
import time
from datetime import datetime, timedelta, timezone
import urllib.error
import urllib.request

from .leanrun import DATA

POOL = DATA / 'pool'
PAPERS = DATA / 'papers'
REPO = os.environ.get('FORGE_POOL_REPO', 'dabuliudi/RSI-Math')
CLAIM_HOURS = 24
MAX_CLAIMS = 3
ARXIV_ID = re.compile(r'(\d{4}\.\d{4,5})(v\d+)?')


def normalise(ref):
    """arXiv 编号或链接 → 不带版本号的编号。认不出的抛 ValueError。"""
    text = ref.strip().removeprefix('arXiv:').removeprefix('arxiv:')
    match = re.fullmatch(r'(?:https?://)?(?:www\.)?arxiv\.org/(?:abs|pdf|html)/' + ARXIV_ID.pattern + r'(?:\.pdf)?/?', text) \
        or re.fullmatch(ARXIV_ID.pattern, text)
    if not match:
        raise ValueError(f'不是 arXiv 编号或链接：{ref}（只收 2007 年以后的新式编号，如 2611.07141）')
    return match.group(1)


def deepmind_url(paper):
    return f'https://github.com/google-deepmind/formal-papers-20{paper[:2]}/tree/main/arxiv/{paper}'


def _token():
    """GITHUB_TOKEN，没有就用 gh 已登录的 token；都没有返回空串（匿名每小时只能查 60 次）。"""
    if os.environ.get('GITHUB_TOKEN'):
        return os.environ['GITHUB_TOKEN']
    try:
        return subprocess.run(['gh', 'auth', 'token'], capture_output=True, text=True, timeout=10).stdout.strip()
    except Exception:  # noqa: BLE001 - 没装 gh
        return ''


def in_deepmind(paper):
    """True / False；网络或额度出错返回 None（查不了）。"""
    url = f'https://api.github.com/repos/google-deepmind/formal-papers-20{paper[:2]}/contents/arxiv/{paper}'
    headers = {'User-Agent': 'forge-paper-pool/0.1', 'Accept': 'application/vnd.github+json'}
    token = _token()
    if token:
        headers['Authorization'] = f'Bearer {token}'
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=20):
            return True
    except urllib.error.HTTPError as error:
        return False if error.code == 404 else None
    except Exception:  # noqa: BLE001 - 断网、超时
        return None


def _who():
    try:
        name = subprocess.run(['git', 'config', 'user.name'], capture_output=True, text=True, timeout=5).stdout.strip()
    except Exception:  # noqa: BLE001
        name = ''
    return name or getpass.getuser()


def worklist(paper):
    """本项目这篇论文的命题清单（带不带版本号都算），没有返回 None。"""
    exact = PAPERS / f'{paper}.json'
    if exact.exists():
        return exact
    return next(iter(sorted(PAPERS.glob(f'{paper}v*.json'))), None)


def _load(path):
    """读一个池文件；坏文件（手改坏了、合并冲突标记）返回 None，不让整个池跟着崩。"""
    try:
        record = json.loads(path.read_text(encoding='utf-8'))
        return record if isinstance(record, dict) and record.get('arxiv') == path.stem else None
    except (OSError, ValueError):
        return None


def _save(record):
    POOL.mkdir(parents=True, exist_ok=True)
    (POOL / f'{record["arxiv"]}.json').write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


def done_by(paper):
    """这篇已经有人做过就返回原因，否则 None。"""
    entry = POOL / f'{paper}.json'
    if entry.exists():
        record = _load(entry)
        if record is None:
            return dict(reason='in_pool', detail=f'论文池里已有这篇，但文件损坏：forge/data/pool/{paper}.json，请修好或删掉')
        return dict(reason='in_pool', detail=f'{record.get("by", "有人")} 在 {str(record.get("added_at", "?"))[:10]} 已加入论文池')
    found = worklist(paper)
    if found:
        return dict(reason='audited', detail=f'本项目已体检过，见 forge/data/papers/{found.name}')
    return None


def add(ref, note='', by=None, check_remote=True):
    try:
        paper = normalise(ref)
    except ValueError as error:
        return dict(ok=False, ref=ref, reason='bad_id', detail=str(error))
    done = done_by(paper)
    if done:
        return dict(ok=False, paper=paper, **done)
    remote = in_deepmind(paper) if check_remote else None
    if remote:
        return dict(ok=False, paper=paper, reason='deepmind',
                    detail=f'DeepMind formal-papers 已整篇形式化：{deepmind_url(paper)}')
    record = dict(arxiv=paper, url=f'https://arxiv.org/abs/{paper}', by=by or _who(),
                  added_at=time.strftime('%Y-%m-%dT%H:%M:%S%z'), note=note, deepmind_checked=remote is False)
    _save(record)
    out = dict(ok=True, paper=paper, record=record)
    if not check_remote:
        out['warning'] = '按 --offline 没查 DeepMind formal-papers；体检前（audit-papers pool）会补查'
    elif remote is None:
        out['warning'] = '没查到 DeepMind formal-papers（断网或 GitHub 限流），已照常加入；体检前（audit-papers pool）会补查'
    return out


def entries(status=None, claims=None):
    """池里的论文。status：queued（没人领、还没体检）、claimed（有人领了）、audited（已有命题清单）、broken（文件损坏）；
    None 列全部。claims 是 active_claims() 的结果，不给就不看领取（不联网）。"""
    rows = []
    for path in sorted(POOL.glob('*.json')):
        record = _load(path)
        if record is None:
            record = dict(arxiv=path.stem, status='broken', detail=f'文件损坏：forge/data/pool/{path.name}')
        elif worklist(record['arxiv']):
            record['status'] = 'audited'
        elif claims and record['arxiv'] in claims:
            claim = claims[record['arxiv']]
            record.update(status='claimed', claimed_by=claim['by'], claim_expires=claim['expires'], claim_issue=claim['url'])
        else:
            record['status'] = 'queued'
        if status in (None, record['status']):
            rows.append(record)
    return rows


def ready_for_audit(claims=None, me=None):
    """体检前的最后一道查重：别人领了的不审，没查过 DeepMind 的补查，已被形式化的不审。返回 (要审的编号, 跳过的说明)。"""
    ids, skipped = [], []
    for record in entries(claims=claims):
        if record['status'] == 'claimed' and record['claimed_by'] == me:
            record['status'] = 'queued'
        if record['status'] == 'claimed':
            skipped.append(dict(paper=record['arxiv'], reason='claimed', detail=f'{record["claimed_by"]} 领了，{record["claim_issue"]}'))
            continue
        if record['status'] != 'queued':
            continue
        for key in ('claimed_by', 'claim_expires', 'claim_issue'):
            record.pop(key, None)
        if not record.get('deepmind_checked'):
            remote = in_deepmind(record['arxiv'])
            if remote:
                skipped.append(dict(paper=record['arxiv'], reason='deepmind', detail=deepmind_url(record['arxiv'])))
                continue
            if remote is False:
                record.pop('status'); record['deepmind_checked'] = True; _save(record)
        ids.append(record['arxiv'])
    return ids, skipped


def mark_no_html(papers):
    """记下这些论文 arXiv 上没有 HTML 全文、体检时跳过了，pool list 里能看到。"""
    for paper in papers:
        record = _load(POOL / f'{paper}.json')
        if record is not None:
            record['no_html_at'] = time.strftime('%Y-%m-%dT%H:%M:%S%z')
            _save(record)


def remove(ref):
    try:
        paper = normalise(ref)
    except ValueError as error:
        return dict(ok=False, ref=ref, reason='bad_id', detail=str(error))
    entry = POOL / f'{paper}.json'
    if not entry.exists():
        return dict(ok=False, paper=paper, reason='not_in_pool')
    entry.unlink()
    return dict(ok=True, paper=paper)


# ---- 领取：GitHub issue 当登记簿 ----
def _gh(*args):
    try:
        out = subprocess.run(['gh', *args], capture_output=True, text=True, timeout=60)
    except FileNotFoundError:
        raise RuntimeError('没装 gh：见 https://cli.github.com ，装好后运行 gh auth login') from None
    except subprocess.TimeoutExpired:
        raise RuntimeError('gh 60 秒没响应，检查网络') from None
    if out.returncode:
        raise RuntimeError(out.stderr.strip() or 'gh 失败：先装 gh 并运行 gh auth login')
    return out.stdout


def whoami():
    return _gh('api', 'user', '-q', '.login').strip()


def _parse_time(text):
    return datetime.fromisoformat(text.replace('Z', '+00:00'))


def active_claims(now=None):
    """{编号: 领取}：标题 `claim <编号>`、开着、24 小时内的 issue。同一篇多人领，取最早的。
    不用 --search：搜索索引要滞后几秒，刚开的领取会看不见，两人可能同时领到同一篇。"""
    now = now or datetime.now(timezone.utc)
    issues = json.loads(_gh('issue', 'list', '-R', REPO, '--state', 'open',
                            '--limit', '1000', '--json', 'number,title,author,createdAt,url'))
    claims = {}
    for issue in sorted(issues, key=lambda i: (i['createdAt'], i['number'])):
        match = re.fullmatch(r'claim\s+' + ARXIV_ID.pattern, issue['title'].strip())
        if not match:
            continue
        created = _parse_time(issue['createdAt'])
        expires = created + timedelta(hours=CLAIM_HOURS)
        if expires <= now or match.group(1) in claims:
            continue
        claims[match.group(1)] = dict(by=(issue.get('author') or {}).get('login') or 'ghost', number=issue['number'], url=issue['url'],
                                      created=issue['createdAt'], expires=expires.strftime('%Y-%m-%dT%H:%M:%SZ'))
    return claims


def tasks(limit=20):
    """可以领的论文：在池里、没体检、没人领，按加入先后排。"""
    claims = active_claims()
    return [r for r in entries('queued', claims=claims)][:limit]


def claim(ref=None):
    """领一篇；不给编号就领最早加入、还没人领的那篇。"""
    me = whoami()
    claims = active_claims()
    for p, c in list(claims.items()):
        if c['by'] == me and worklist(p):  # 体检已入库：关掉自己的领取 issue，不占名额
            _gh('issue', 'close', str(c['number']), '-R', REPO, '--comment', f'命题清单 forge/data/papers/{p}.json 已入库，领取结束。')
            del claims[p]
    mine = sorted(p for p, c in claims.items() if c['by'] == me)
    if ref is None:
        free = entries('queued', claims=claims)
        if not free:
            return dict(ok=False, reason='empty', detail='本地论文池里没有可以领的论文了；先 git pull 拉别人新加的，或用 forge pool add 加')
        paper = free[0]['arxiv']
    else:
        try:
            paper = normalise(ref)
        except ValueError as error:
            return dict(ok=False, ref=ref, reason='bad_id', detail=str(error))
    if paper in claims:
        c = claims[paper]
        if c['by'] == me:
            return dict(ok=True, paper=paper, issue=c['url'], expires=c['expires'], detail='你已经领了这篇')
        return dict(ok=False, paper=paper, reason='claimed', detail=f'{c["by"]} 已领，{c["expires"]} 过期：{c["url"]}')
    record = _load(POOL / f'{paper}.json') if (POOL / f'{paper}.json').exists() else None
    if record is None:
        return dict(ok=False, paper=paper, reason='not_in_pool', detail='本地论文池里没有这篇（或文件损坏）。别人刚加的要先 git pull 拉到本地；没人加过就先 forge pool add')
    found = worklist(paper)
    if found:
        return dict(ok=False, paper=paper, reason='audited', detail=f'已体检过，见 forge/data/papers/{found.name}')
    if len(mine) >= MAX_CLAIMS:
        return dict(ok=False, paper=paper, reason='limit', detail=f'每人同时最多领 {MAX_CLAIMS} 篇，你手上有：{",".join(mine)}')
    body = (f'领取 https://arxiv.org/abs/{paper} 做体检（`forge audit-papers {paper} --run <名字>`）。\n\n'
            f'{CLAIM_HOURS} 小时内没交（命题清单 forge/data/papers/{paper}.json 没入库）就自动过期。'
            f'放弃：`forge pool release {paper}`。')
    url = _gh('issue', 'create', '-R', REPO, '--title', f'claim {paper}', '--body', body).strip()
    winner = active_claims().get(paper)
    if winner and winner['by'] != me:
        _gh('issue', 'close', url, '-R', REPO, '--comment', f'{winner["by"]} 先领了（{winner["url"]}），这条作废。')
        return dict(ok=False, paper=paper, reason='claimed', detail=f'{winner["by"]} 比你早一步：{winner["url"]}')
    number = url.rstrip('/').rsplit('/', 1)[-1]
    return dict(ok=True, paper=paper, issue=url, expires=(winner or {}).get('expires'),
                next=f'forge audit-papers {paper} --run <名字>，体检完把 forge/data/papers/{paper}.json 开 PR 提交，'
                     f'PR 描述里写 Closes #{number}')


def release(ref):
    try:
        paper = normalise(ref)
    except ValueError as error:
        return dict(ok=False, ref=ref, reason='bad_id', detail=str(error))
    me = whoami()
    c = active_claims().get(paper)
    if not c or c['by'] != me:
        return dict(ok=False, paper=paper, reason='not_yours', detail='你没有领这篇（或已过期）')
    _gh('issue', 'close', str(c['number']), '-R', REPO, '--comment', '放弃领取。')
    return dict(ok=True, paper=paper)
