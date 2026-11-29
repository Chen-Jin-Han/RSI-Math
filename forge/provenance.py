"""抄写检测：评测题解出后，看这份证明是不是从更早的轮次留下的证明里抄来的。

事故（2026-11-17）：agent 在仓库里能读到以前各轮留下的草稿和证明（forge/data/staging），改进循环的几轮里
有 2–5 道题的“解出”和更早的证明重合 30%–70%，例如 erdos 1062 抄了组合拆解 pf-k6-1 的拼装结果。
这样的解出量的是“能不能找到旧答案”，不是 harness 的水平，不能拿来比较配置。

草稿已经移出仓库（leanrun.SCRATCH），但 agent 仍然读得到整个磁盘，所以这里是最后一道关：
把解出的证明逐行和本轮开始之前就存在的所有草稿、拆解状态比，取重合最多的一份。
只比较草稿和拆解状态，不比较 Mathlib2 库本身——引用库里的定理是知识复利，正是想要的。
"""
import json
import re
import subprocess
import threading
import time
from functools import lru_cache
from pathlib import Path

from . import goldbach
from .leanrun import CHECKS, DATA, ROOT, SCRATCH

# 旧位置（移出仓库之前）：里面的文件还在，照样算作可能被抄的来源
LEGACY = (DATA / 'staging' / 'agents', DATA / 'staging' / 'portfolio')
# 同一仓库的其他检出（git worktree）在各自的 forge/data/staging 下也有 agents/ 和 portfolio/，agent 读得到，所以都要比。
# Lean 检查的临时文件（leanrun.CHECKS）不比：没有轮次信息，分不出是不是自己的；它们由 leanrun 清掉。
STAGING_REL = Path('forge') / 'data' / 'staging'
CHECKOUTS_TTL = 300   # 检出列表缓存 5 分钟：每份证明都要比，不必每次都调 git
_checkouts = [0.0, None]
THRESHOLD = 0.3     # 证明里超过三成的行在某一份旧文件里原样出现，就算抄写
MIN_SHARED = 5      # 至少 5 行相同：很短的证明里一两行定理头相同不算
MIN_LINE = 20       # 短于 20 个字符的行（simp、omega、· 等）到处都有，不参与比较

_cache = {}
_cache_lock = threading.Lock()


def lines(text):
    """参与比较的行：去掉首尾空白、把连续空白压成一个，丢掉注释和太短的行。"""
    out = set()
    for raw in text.splitlines():
        line = ' '.join(raw.split())
        if len(line) >= MIN_LINE and not line.startswith('--'):
            out.add(line)
    return out


def _strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for v in value.values():
            yield from _strings(v)
    elif isinstance(value, list):
        for v in value:
            yield from _strings(v)


def _file_lines(path, mtime):
    key = str(path)
    with _cache_lock:
        hit = _cache.get(key)
        if hit and hit[0] == mtime:
            return hit[1]
    try:
        text = path.read_text(encoding='utf-8', errors='replace')
        if path.suffix == '.json':  # 拆解状态：证明以字符串存在 JSON 里
            text = '\n'.join(_strings(json.loads(text)))
    except (OSError, ValueError):
        return set()
    found = lines(text)
    with _cache_lock:
        _cache[key] = (mtime, found)
    return found


def checkouts():
    """这个仓库的所有检出（主检出和各个 worktree）的根目录，当前检出在第一个；git 不可用时只有当前检出。"""
    with _cache_lock:
        if _checkouts[1] is not None and time.time() - _checkouts[0] < CHECKOUTS_TTL:
            return list(_checkouts[1])
    found = [ROOT]
    try:
        out = subprocess.run(['git', 'worktree', 'list', '--porcelain'], cwd=ROOT, capture_output=True,
                             text=True, encoding='utf-8', errors='replace', timeout=30).stdout
    except (OSError, subprocess.SubprocessError):
        return found   # 不缓存失败：下一次再试，免得 5 分钟里都看不到其他检出
    seen = {ROOT.resolve()}
    for line in out.splitlines():
        path = Path(line[len('worktree '):]) if line.startswith('worktree ') else None
        if path and path.resolve() not in seen:
            seen.add(path.resolve())
            found.append(path)
    with _cache_lock:
        _checkouts[:] = [time.time(), found]
    return list(found)


def legacy_dirs():
    """所有检出里的旧位置：本检出的 LEGACY，加上其他检出的 staging/agents 和 staging/portfolio。"""
    dirs = list(LEGACY)
    for checkout in checkouts()[1:]:
        dirs += [checkout / STAGING_REL / 'agents', checkout / STAGING_REL / 'portfolio']
    return dirs


def _walk(root):
    root = Path(root)
    if root.is_dir():
        yield from root.rglob('*')


def sources(before, roots=None, exclude=()):
    """在 before（时间戳）之前就存在的草稿和拆解状态文件；exclude 里的目录和文件不算。
    不给 roots 时比 SCRATCH（除了 Lean 检查的临时文件）和所有检出里的旧位置（legacy_dirs）。"""
    exclude = [Path(e) for e in exclude] + ([CHECKS] if roots is None else [])
    selected = (SCRATCH, *legacy_dirs()) if roots is None else roots
    for path in (p for r in selected for p in _walk(r)):
        if path.suffix not in ('.lean', '.json') or not path.is_file():
            continue
        if any(path == e or e in path.parents for e in exclude):
            continue
        try:
            mtime = path.stat().st_mtime
        except OSError:
            continue
        if mtime < before:
            yield path, mtime


TOKEN = re.compile(rf'{goldbach.IDENT}(?:\.{goldbach.IDENT})*|\d+|:=|=>|[^\s]')
BINDERS = re.compile(rf'[({{\[⦃]\s*((?:{goldbach.IDENT}\s+)*{goldbach.IDENT})\s*:')
LOCAL = re.compile(rf'\b(?:haveI?|letI?|replace|suffices)\s+({goldbach.IDENT})\s*(?=:=|:)')
INTRO = re.compile(rf'\b(?:intro|intros|rintro)\s+((?:{goldbach.IDENT}[ \t]+)*{goldbach.IDENT})')
LAMBDA = re.compile(rf'\bfun\s+((?:{goldbach.IDENT}\s+)*{goldbach.IDENT})\s*=>')
PATTERN = re.compile(r'\b(?:obtain|rcases)\b[^;\n]*?⟨([^⟩]*)⟩')
GRAM_WIDTH = 8
DESK_OVERLAP = .75
# 短证明用同样的 Mathlib 引理，独立写出来也会很像：筛选时独立证明的重合常在 0.4–0.6，至少 40 个相同片段才算抄写
DESK_MIN_SHARED = 40


def _fingerprints(text):
    source = goldbach._without_comments(text)
    declarations = list(goldbach.DECLARATION.finditer(source))
    spans = [(match.end(), declarations[i + 1].start() if i + 1 < len(declarations) else len(source))
             for i, match in enumerate(declarations)]
    blocks = []
    for start, end in spans:
        marker = goldbach.PROOF_START.search(source, start, end)
        if not marker:
            marker = re.compile(':=').search(source, start, end)
        if marker:
            blocks.append((source[start:marker.start()], source[marker.end():end]))
    if not declarations:
        blocks.append(('', source))
    for header, body in blocks:
        locals_ = {name for group in BINDERS.findall(header + '\n' + body) for name in group.split()}
        for pattern in (LOCAL, INTRO, LAMBDA, PATTERN):
            locals_.update(name for group in pattern.findall(body) for name in goldbach.MODULE_NAME.findall(group))
        tokens = ['<local>' if token in locals_ else token
                  for line in goldbach.significant_lines(body)
                  for token in TOKEN.findall(line)]
        grams = {hash(tuple(tokens[i:i + GRAM_WIDTH])) for i in range(len(tokens) - GRAM_WIDTH + 1)}
        if grams:
            yield grams


@lru_cache(maxsize=32)
def _desk_fingerprints(path, mtime):
    return set().union(*_fingerprints(path.read_text(encoding='utf-8', errors='replace')))


def _check_desk(item, body):
    root = Path(item['lean_project']).parent
    known = goldbach.task_filter(item)
    references = [Path(item['task_file']), *sorted(known.leak_removed)]
    mine = list(_fingerprints(body))
    best = dict(copied=False, overlap=0.0, shared=0, source=None)
    if not mine:
        return best
    for relative in references:
        path = root / relative
        if not path.is_file():
            continue
        source = _desk_fingerprints(path, path.stat().st_mtime_ns)
        for grams in mine:
            shared = len(grams & source)
            overlap = shared / len(grams)
            copied = shared >= DESK_MIN_SHARED and overlap >= DESK_OVERLAP
            if (copied, overlap, shared) > (best['copied'], best['overlap'], best['shared']):
                best.update(copied=copied, overlap=overlap, shared=shared, source=str(path))
    best['overlap'] = round(best['overlap'], 3)
    return best


def check_task(item, body, before, exclude=()):
    if item.get('task_file'):
        return _check_desk(item, body)
    return check(body, before, exclude=exclude)


def check(text, before, roots=None, exclude=()):
    """返回和这份证明重合最多的旧文件：dict(copied, overlap, shared, source)。没有可比的行时 overlap 为 0。
    exclude：不算来源的目录和文件，例如组合拆解接着跑时它自己上一次留下的引理。"""
    mine = lines(text)
    best = dict(copied=False, overlap=0.0, shared=0, source=None)
    if not mine:
        return best
    for path, mtime in sources(before, roots, exclude):
        shared = len(mine & _file_lines(path, mtime))
        if shared > best['shared']:
            best.update(shared=shared, overlap=round(shared / len(mine), 3), source=str(path))
    best['copied'] = best['overlap'] >= THRESHOLD and best['shared'] >= MIN_SHARED
    return best
