"""固定评测集：衡量“系统有没有真的变强”，而不是只看库里条目数涨没涨。

* 评测题存在 forge/data/bench/<集合>.jsonl，每行 {name, statement, hash}；hash 与分诊用的结构哈希相同。
* 评测题受保护：任何新命题、任何提交里的主定理或辅助引理，只要命题与评测题结构相同，一律拒收，
  防止把测试题当成训练题写进库里（那样分数会虚高）。
* 评测提交只判对错、不入库；每次尝试记在 forge/data/bench/runs/<集合>.<轮次>.jsonl，按轮次出成绩。
"""
import json
import re
import time
from contextlib import nullcontext
from pathlib import Path

from .leanrun import DATA
from .statement import StatementError, split_signature
from .verify import check_submission, constant_hashes, statement_hashes, task_signature

BENCH = DATA / 'bench'
RUNS = BENCH / 'runs'


def _path(name):
    if not name.replace('_', '').replace('-', '').isalnum():
        raise ValueError('评测集名称只能含字母、数字、- 和 _')
    return BENCH / f'{name}.jsonl'


def load(name):
    path = _path(name)
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text(encoding='utf-8').splitlines() if line.strip()]


def import_set(name, source, opens='', lean_project=None, goldbach=False, task_ids=()):
    """从 JSONL（每行 {name, statement}）导入一个评测集；求出每题的结构哈希，类型检查不过的题丢弃并报告。

    `opens`：题目依赖的记号设置（如 `Real Nat`），随题目一起保存，校验证明时自动加上。
    """
    if goldbach:
        from .goldbach import build_imports, check_reference, reference_file
        from .importers import goldbach_problems
        if lean_project is None:
            raise ValueError('--goldbach requires --lean-project')
        items = goldbach_problems(json.loads(source.read_text(encoding='utf-8')), task_ids)
    else:
        if task_ids:
            raise ValueError('--task requires --goldbach')
        items = [json.loads(line) for line in source.read_text(encoding='utf-8').splitlines() if line.strip()]
    project = str(Path(lean_project).expanduser().resolve()) if lean_project else None
    if project and not (Path(project) / 'lean-toolchain').is_file():
        raise ValueError(f'No lean-toolchain in {project}')
    unusable = []
    for item in items:
        try:
            split_signature(task_signature(item), allow_let=True)
        except StatementError:
            unusable.append(item['name'])
    items = [item for item in items if item['name'] not in unusable]
    groups = {}
    default_imports = tuple(sorted({m for item in items for m in item.get('imports', [])}))
    for item in items:
        imports = tuple(item.get('imports', [])) if project else default_imports
        groups.setdefault(imports, []).append(item)
    from .library import locked
    hashes, original = {}, {}
    with nullcontext() if project else locked():
        for imports, group in groups.items():
            if goldbach:
                build_imports(Path(project), imports, capture=True)
            digests = statement_hashes([task_signature(item) for item in group],
                                       opens=[item.get('opens', opens) for item in group],
                                       preambles=[item.get('preamble', '') for item in group], imports=imports, project=project)
            hashes.update(zip((item['name'] for item in group), digests))
            origins = [item['origin'] for item in group if item.get('origin')]
            if origins:
                constants = constant_hashes(origins, imports=imports, project=project)
                original.update((item['name'], constants.get(item.get('origin'))) for item in group)
    kept, dropped, unfaithful = [], [], []
    for item in items:
        digest, item_opens = hashes[item['name']], item.get('opens', opens)
        row = dict(name=item['name'], statement=item['statement'], hash=digest)
        if project:
            row['lean_project'] = project
        if item_opens:
            row['opens'] = item_opens
        for key in ('preamble', 'imports', 'origin', 'source', 'category', 'context',
                    'statement_format', 'task_file', 'task_module', 'task_id'):
            if key in item:
                row[key] = item[key]
        if not digest:
            dropped.append(row)
        elif item.get('origin') and original.get(item['name']) != digest:
            unfaithful.append(row)
        else:
            if goldbach and reference_file(row).is_file():
                verdict = check_reference(row, digest)
                if not verdict['ok']:
                    # 研究台的 gaps.json 和合并后的定理对不上：这道题不导入，列进 unfaithful，其余题照常导入
                    row['reason'] = (f'Goldbach reference check failed: {verdict["reason"]}'
                                     f' (bench hash {digest}, merged hash {verdict.get("actual_hash")})')
                    unfaithful.append(row)
                    continue
                row['origin'] = item['task_module']
            kept.append(row)
    BENCH.mkdir(parents=True, exist_ok=True)
    _path(name).write_text(''.join(json.dumps(i, ensure_ascii=False) + '\n' for i in kept), encoding='utf-8')
    return dict(set=name, imported=len(kept), dropped=[d['name'] for d in dropped],
                unfaithful=[d['name'] for d in unfaithful], unusable=unusable)


def reserved():
    """所有评测题的结构哈希 -> “集合/题名”。"""
    out = {}
    if BENCH.exists():
        for path in BENCH.glob('*.jsonl'):
            for item in load(path.stem):
                out[item['hash']] = f'{path.stem}/{item["name"]}'
    return out


def _library_mid_build(result):
    return any('.olean' in e.get('message', '') and 'does not exist' in e.get('message', '')
               for e in result.get('errors') or [])


def _desk_body(item, body):
    """Accept the desk's qualified declaration with its original import header."""
    module = item.get('task_module')
    if not module:
        return body
    declaration = re.compile(r'^(theorem|lemma) ' + re.escape(module) + r'(?=\s|:)', re.M)
    if not declaration.search(body):
        return body
    allowed = {'Mathlib', *item.get('imports', [])}
    prefix = re.match(r'(?:\s*import [^\n]+\n)*', body).group()
    if any(m not in allowed for line in prefix.splitlines() if line.strip() for m in line.split()[1:]):
        return body  # let the submission checker reject unexpected imports
    return declaration.sub(lambda m: f'{m[1]} {item["name"]}', body[len(prefix):], count=1)


def check_desk_reference(name, problem, file):
    from . import goldbach
    item = next((i for i in load(name) if i['name'] == problem), None)
    if not item or not item.get('task_file'):
        return dict(ok=False, solved=False, reason='No Goldbach task with that name')
    expected = goldbach.reference_file(item)
    if not expected.is_file() or file.resolve() != expected.resolve():
        return dict(ok=False, solved=False, reason='Expected the frozen desk proof file', file=str(expected))
    return dict(goldbach.check_reference(item, item['hash']), file=str(expected))


def check(name, problem, body, run, agent, before=None, exclude=(), inherited=None, *, blind=False):
    """对一道评测题校验一份证明：只判对错，不入库，结果记入该轮次。
    给了 before（本轮开始的时间戳）就对解出的证明做抄写检测（provenance.py）：抄来的记下来源，成绩里不算解出。
    inherited：调用方已知证明里用了抄来的部分（例如组合拆解的某条子引理），直接记为抄来的。"""
    item = next((i for i in load(name) if i['name'] == problem), None)
    if item is None:
        return dict(ok=False, reason=f'评测集 {name} 里没有 {problem}')
    task = dict(item, benchmark=True)
    result = check_submission(task, _desk_body(item, body))
    if not item.get('lean_project') and _library_mid_build(result):
        # 别的进程正在入库重建时 Mathlib2 的 .olean 会暂时缺失，这不是证明的错；拿着库锁重查一次
        from .library import locked
        with locked():
            result = check_submission(task, body)
    solved = bool(result['ok']) and result['kind'] == 'proved'
    copy = None
    if solved and before is not None and (blind or not item.get('task_file')):
        from . import provenance
        copy = provenance.check_task(item, body, before, exclude=exclude)
        if inherited and not copy['copied']:
            copy.update(copied=True, source=inherited)
    RUNS.mkdir(parents=True, exist_ok=True)
    # 交的是反证且内核通过：说明评测集里这道题的 Lean 写法本身为假（写错的题），单独记下，不算没做出。
    record = dict(problem=problem, run=run, agent=agent, blind=blind, solved=solved, reason=result.get('reason', ''),
                  refuted=bool(result['ok']) and result['kind'] == 'disproved',
                  at=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
    if copy:
        record.update(copied=copy['copied'], copy_overlap=copy['overlap'], copy_source=copy['source'])
    with open(RUNS / f'{name}.{run}.jsonl', 'a', encoding='utf-8') as handle:
        handle.write(json.dumps(record, ensure_ascii=False) + '\n')
    return dict(result, solved=solved, copy=copy)


def score(name):
    """每个轮次的成绩：解出的题数 / 总题数，以及尝试次数。轮次按名字排序，便于看趋势。"""
    total = len(load(name))
    rows = []
    for path in sorted(RUNS.glob(f'{name}.*.jsonl')) if RUNS.exists() else []:
        records = [json.loads(line) for line in path.read_text(encoding='utf-8').splitlines() if line.strip()]
        solved = sorted({r['problem'] for r in records if r['solved'] and not r.get('copied')})  # 抄来的不算
        # 旧记录没有 refuted 字段：校验通过却不算解出，只可能是交了反证
        refuted = sorted({r['problem'] for r in records if r.get('refuted', r.get('reason', '').startswith('通过') and not r['solved'])}
                         - set(solved))
        valid = total - len(refuted)
        rows.append(dict(run=path.name[len(name) + 1:-len('.jsonl')], solved=len(solved), total=total,
                         rate=round(len(solved) / total, 4) if total else None, attempts=len(records),
                         refuted=refuted, rate_on_true=round(len(solved) / valid, 4) if valid else None))
    # 同一轮次分在几台机器上跑时，轮次名写成 “名字@机器”；这里把它们合并成一行总成绩。
    combined = {}
    for path in sorted(RUNS.glob(f'{name}.*@*.jsonl')) if RUNS.exists() else []:
        base = path.name[len(name) + 1:-len('.jsonl')].split('@')[0]
        if base.endswith('-practice'):
            continue
        records = [json.loads(line) for line in path.read_text(encoding='utf-8').splitlines() if line.strip()]
        entry = combined.setdefault(base, dict(solved=set(), attempts=0, machines=[]))
        entry['solved'].update(r['problem'] for r in records if r['solved'] and not r.get('copied'))
        entry['attempts'] += len(records)
        entry['machines'].append(path.name.split('@')[1][:-len('.jsonl')])
    merged = [dict(run=base, machines=sorted(e['machines']), solved=len(e['solved']), total=total,
                   rate=round(len(e['solved']) / total, 4) if total else None, attempts=e['attempts'])
              for base, e in sorted(combined.items())]
    return dict(set=name, problems=total, runs=rows, combined=merged)
