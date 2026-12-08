"""论文池：等待体检的 arXiv 论文，一篇一个文件 forge/data/pool/<编号>.json。

谁都可以往池里加论文（`forge pool add`，再开数据 PR）。加之前先查三处，做过的不收：
1. 池里已经有了（别人已经加过）；
2. 本项目已经体检过（forge/data/papers/<编号>.json 存在）；
3. DeepMind formal-papers 已经整篇形式化过（github.com/google-deepmind/formal-papers-<年份>/arxiv/<编号>）。
一篇一个文件，两个人在不同 PR 里加同一篇会在同一路径上冲突，重复在合并时就能看出来。
"""
import getpass
import json
import os
import re
import subprocess
import time
import urllib.error
import urllib.request

from .leanrun import DATA

POOL = DATA / 'pool'
PAPERS = DATA / 'papers'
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


def entries(status=None):
    """池里的论文。status：queued（还没体检）、audited（已有命题清单）、broken（文件损坏）；None 列全部。"""
    rows = []
    for path in sorted(POOL.glob('*.json')):
        record = _load(path)
        if record is None:
            record = dict(arxiv=path.stem, status='broken', detail=f'文件损坏：forge/data/pool/{path.name}')
        else:
            record['status'] = 'audited' if worklist(record['arxiv']) else 'queued'
        if status in (None, record['status']):
            rows.append(record)
    return rows


def ready_for_audit():
    """体检前的最后一道查重：没查过 DeepMind 的补查，已被形式化的不审。返回 (要审的编号, 跳过的说明)。"""
    ids, skipped = [], []
    for record in entries('queued'):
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
