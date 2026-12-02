"""组合拆解：一道难题同时拆成 K 张不同的引理 DAG，各组并行证明子引理，哪一张先拼完整就算解出。

单张 DAG 的拆法多半是错的（某个子引理其实不成立，或者比原题还难），所以不把赌注押在一张图上：
1. sketch：K 个规划者各自独立写一份证明骨架，卡住的步骤留成 `sorry`。内核先确认“空洞都成立，原题就成立”，
   再把每个空洞提取成精确的子命题。每个规划者拿到不同的策略提示，让 K 张图尽量不同。
2. lemma：每个子命题交给一个证明者。它可以证明，也可以证伪（交 `<名>_disproof`）；证伪说明这张图的拆法不成立，
   整张图作废，图里其余子命题不再派人。不同图里结构相同的子命题（结构哈希一样）只证一次，各图共用。
3. assemble：一张图的子命题全部证出，就把各引理的证明和骨架拼成完整证明，交评测检查器（与直接证明同一个裁判）。
   机械拼装失败时再派一个 agent 手工拼。
所有检查都由 Lean 内核做；证明里有 sorry、额外公理或 native_decide 一律不收，所以不需要 agent 互相复核“有没有 sorry”。

子引理来自评测题，不进 Mathlib2（否则评测题的解法会漏进库里，以后的成绩就不干净了）。全部记录在
~/.rsi-math/scratch/portfolio/<轮次>.json（仓库外，见 provenance.py；旧轮次仍在 forge/data/staging/portfolio）。
"""
import json
import re
import threading
import time
from pathlib import Path

from . import bench, goldbach, provenance
from .leanrun import DATA, PROJECT, ROOT, SCRATCH
from .scheduler import FORGE, PREAMBLE_NOTE, SOURCE_NOTE, Scheduler
from .statement import StatementError
from .verify import task_signature

STATE_DIR = SCRATCH / 'portfolio'  # 在仓库外：状态里有证明原文，见 provenance.py
LEGACY_STATE_DIR = DATA / 'staging' / 'portfolio'

STRATEGIES = [
    'Prove it the most direct way you can see; make each hole a substantial, self-contained step.',
    'Argue by contradiction or contrapositive; put the key impossibility claims into holes.',
    'Reduce the statement to a chain of known Mathlib facts; holes should be the links Mathlib lacks.',
    'Introduce a well-chosen auxiliary object (function, sequence, set, bound) and put its key properties into holes.',
    'Split into cases (small/large, parity, structure); each hard case becomes a hole.',
    'Use induction or a strengthened statement; the strengthened claim and the induction step are holes.',
    'Prove a more general or more symmetric statement first; the general claim is a hole.',
    'Work from the conclusion backwards: what intermediate inequality or identity would finish it? Make those holes.',
]

SKETCH_PROMPT = '''You are planner {k} of {K} for a hard Lean 4 + Mathlib problem in the project at {root} (agent `{agent}`).
Problem `{name}`, signature `<binders> : <conclusion>`{opens_note}:
{statement}
{notes}
Do NOT try to finish the proof. Write a proof SKELETON: a complete Lean proof of the theorem in which the hard steps are
left as `sorry`. Each `sorry` becomes a lemma that another agent proves on its own, in parallel; the kernel extracts each
hole's exact goal (with all local hypotheses) as a standalone statement.
Strategy for you (other planners use other strategies): {strategy}
Good skeletons have 2-10 holes, each clearly easier than the whole problem and TRUE (a false hole kills your plan).
Use `have hk : <claim> := by sorry` for the hard steps and finish the rest of the proof yourself.

Write the skeleton to {file} as
  theorem {name} <binders> : <conclusion> := by
    ...
{check}
No axioms, no native_decide. Do not edit other files. End with one line: RESULT: sketched (<n> holes) | failed.
'''

LEMMA_PROMPT = '''In a Lean 4 + Mathlib project at {root} (agent `{agent}`), prove one lemma of a larger proof plan.
Lemma `{lemma}` (a closed statement; it is one step in a decomposition of the problem `{problem}`){opens_note}:
{statement}
{notes}
Write to {file} either
- `theorem {lemma} : <the statement above> := by ...`   (a proof), or
- `theorem {lemma}_disproof : ¬ (<the statement above>) := by ...`   (if it is false - that tells us the plan is wrong).
Helper lemmas are fine but their names must start with `{lemma}_aux` and they must come BEFORE the main theorem:
the main theorem (`{lemma}` or `{lemma}_disproof`) must be the LAST declaration in the file. No sorry, no axiom, no native_decide.
{check}
You have up to {minutes} minutes:
keep going; try several approaches before you stop. Do not edit other files.{previous}
End with one line: RESULT: proved | disproved | unsolved.
'''

PREVIOUS_NOTE = '''
An earlier agent tried this lemma and failed. Its file is {path} (read it; do not edit it). The checker said: {reason}
Reuse whatever is correct in it (proved helpers, partial arguments), fix what is wrong, or try another route.'''

SPLIT_NOTE = '''This statement is itself a lemma in a decomposition of `{problem}` that direct proof attempts failed on.
Decompose it further: every hole should be clearly easier than this lemma (a hole that restates the whole lemma is rejected).
'''

ASSEMBLE_PROMPT = '''In a Lean 4 + Mathlib project at {root} (agent `{agent}`): all lemmas of a proof plan for `{name}` are proved.
Skeleton (with sorry holes): {skeleton}
Proved lemma files (each defines `theorem <lemma> : <closed statement>` and helpers): {lemmas}
Write ONE file {file} that starts with the skeleton's definitions (everything before its main theorem; the lemma
statements use them), then all lemma proofs (copy them, renaming every lemma and helper to start with `{name}_aux`, as
the checker requires for extra theorems) followed by the final `theorem {name} ...` whose proof is the skeleton with every
sorry replaced by a use of the matching lemma. {check}
Do not edit other files. End with one line: RESULT: solved | failed.
'''

ASSEMBLE_LEMMA_PROMPT = '''In a Lean 4 + Mathlib project at {root} (agent `{agent}`): all parts of a decomposition of the lemma
`{name}` are proved, but mechanical assembly failed ({reason}).
Skeleton (with sorry holes): {skeleton}
Proved part files (each defines `theorem <part> : <closed statement>` and helpers): {lemmas}
Write ONE file {file} that starts with the skeleton's definitions (everything before its main theorem; the part
statements use them), then all part proofs (copy them, renaming every part and helper to start with `{name}_aux`, as
the checker requires for extra theorems) followed by the final `theorem {name} ...` (LAST in the file) whose proof is the
skeleton with every sorry replaced by a use of the matching part. {check} Do not edit other files.
End with one line: RESULT: proved | failed.
'''

AUDIT_PROMPT = '''In a Lean 4 + Mathlib project at {root} (agent `{agent}`): a proof plan for the problem `{problem}` reduced it
to several lemmas. All are proved except `{lemma}`, which several provers failed to prove. Find out whether `{lemma}` is
really easier than the problem, or just the problem itself in another form.
Prove that the problem, together with the {n} proved lemmas, implies `{lemma}`:
theorem {name} :
  {goal} := by ...
(the first hypothesis is the problem, the last formula is `{lemma}`, the ones in between are the proved lemmas).
{notes}
Write it to {file}. If you prove it, the plan made no progress (its last step is as hard as the problem) and a new plan
will be made. If the implication looks false or out of reach, write nothing to that file.
If on the way you can prove `{lemma}` itself, write `theorem {lemma} : <its statement> := by ...` to {direct} instead.
Helper lemmas must come before the main theorem. No sorry, no axiom, no native_decide.
{check}
You have up to an hour; do not edit other files. End with one line: RESULT: equivalent | not_shown | proved.
'''

REJECTED_NOTE = '''
Earlier plans for this problem were thrown away because their last open step turned out to be the problem itself in
another form (Lean proved: the problem plus that plan's other steps implies the step). Do not reduce the problem to any of
these statements or to anything equivalent; every hole must be strictly easier than the problem:
{statements}
'''

HOLE = re.compile(r'(?<![\w.\'])sorry(?![\w\'])')


def _same(a, b):
    return ' '.join(a.split()) == ' '.join(b.split())


def _notes(item):
    notes = ''
    if item.get('preamble'):
        notes += PREAMBLE_NOTE.format(preamble=item['preamble'])
    if item.get('imports'):
        if item.get('lean_project'):
            notes += f'\nThe checker imports {", ".join(item["imports"])}.\n'
        else:
            source = PROJECT / '.lake' / 'packages' / 'formal_conjectures' / item['source'] if item.get('source') else '(not recorded)'
            notes += SOURCE_NOTE.format(imports=', '.join(item['imports']), source=source)
    return notes


def _opens_note(item):
    return f' (notation assumes `open {item["opens"]}`)' if item.get('opens') else ''


def _check_note(item, path, command, *, blind):
    if item.get('task_file'):
        return goldbach.local_check(item, path, blind=blind)
    return f'Check with `{FORGE} {command} {path}`.'


def _state_path(run):
    legacy = LEGACY_STATE_DIR / f'{run}.json'
    # 移出仓库之前开始的拆解轮次：状态还在旧位置，接着在那里跑
    return legacy if legacy.exists() and not (STATE_DIR / f'{run}.json').exists() else STATE_DIR / f'{run}.json'


def load_state(run):
    path = _state_path(run)
    return json.loads(path.read_text(encoding='utf-8')) if path.exists() else dict(run=run, problems={}, lemmas={})


def _task(item, name=None, statement=None):
    """检查用的任务：评测题本身，或者它的一个子引理（闭命题）——都带上题目的导入、前置定义和记号设置。"""
    task = dict(item, name=name or item['name'], library=False, benchmark=True)
    if statement is not None:
        task['statement'] = statement
        task.pop('statement_format', None)
    return task


def _join(*parts):
    return '\n\n'.join(p.strip() for p in parts if p and p.strip())


def _main_decl(text, name):
    return re.search(r"^(?:theorem|lemma)\s+" + re.escape(name) + r"(?![\w'])", text, re.M)


def plan_context(skeleton, name):
    """骨架里主定理之前的部分：规划者写的定义和辅助声明。子引理的命题会用到它们（例如 `cut89Model n`），
    所以检查子引理时由检查器放在证明前面，证明者不能自己重写一份（重写的版本可能和骨架里的不一样）。"""
    m = _main_decl(skeleton or '', name)
    return skeleton[:m.start()].strip() if m else ''


def lemma_context(state, name):
    """一条子引理所在拆法的定义：题目图的骨架前缀；再拆一层的子引理还要加上父引理子图的骨架前缀。
    旧状态里没记 context 的引理按它所在的图现算。"""
    info = state['lemmas'][name]
    if 'context' in info:
        return info['context']
    for d in info.get('dags', []):
        dag = state['problems'][info['problem']]['dags'].get(d)
        if dag and dag.get('skeleton'):
            return plan_context(dag['skeleton'], info['problem'])
    for parent, sdag in info.get('parents', []):
        split = state['lemmas'][parent].get('splits', {}).get(sdag, {})
        if split.get('skeleton'):
            return _join(lemma_context(state, parent), plan_context(split['skeleton'], parent))
    return ''


def lemma_task(item, state, lemma, name=None, statement=None):
    """检查子引理 `lemma`（或另一条用到它所在拆法的命题 `name : statement`）用的任务：
    题目的导入和设置，加上这条引理所在拆法的定义（作为前置部分）。"""
    task = _task(item, name or lemma, ': ' + (statement if statement is not None else state['lemmas'][lemma]['statement']))
    context = lemma_context(state, lemma)
    if context:
        task['preamble'] = _join(item.get('preamble', ''), context)
    return task


def _blocks(text):
    """按顶格的行把文件切成一段段声明（注释和缩进的行跟着前一段）。"""
    blocks, current = [], []
    for line in text.splitlines():
        if line and not line[0].isspace() and current and not line.startswith(('--', '/-')):
            blocks.append('\n'.join(current))
            current = []
        current.append(line)
    if current:
        blocks.append('\n'.join(current))
    return blocks


def drop_redefinitions(body, context):
    """去掉证明里和拆法定义逐字相同的副本（以前的证明者得自己抄一份定义；拼装时和骨架里的那份会重名）。
    和骨架不同的“同名定义”不去掉：那样的证明证的不是这张图要的命题，拼装应当失败。"""
    if not context:
        return body
    norm = lambda b: ' '.join(re.sub(r'\b(?:private|protected)\s+', '', b).split())
    fixed = {norm(b) for b in _blocks(context) if b.strip()}
    return '\n'.join(b for b in _blocks(body) if not b.strip() or norm(b) not in fixed)


def problem_prop(item):
    """题目的闭命题（Lean 项），没有就返回 None：桌面题本来就是项；`: P` 形式的签名去掉冒号就是。"""
    statement = (item.get('statement') or '').strip()
    if item.get('statement_format') == 'term':
        return statement
    if statement.startswith(':'):
        return statement[1:].strip()
    return None


def sketch_check(run, problem, path):
    from .verify import check_sketch
    state = load_state(run)
    info = state['problems'].get(problem)
    lemma = state['lemmas'].get(problem)  # 再拆一层时，“题目”是一条子引理
    if not info and not lemma:
        return dict(ok=False, reason=f'轮次 {run} 里没有题目或引理 {problem}')
    try:
        if lemma:
            item = next(i for i in bench.load(lemma['set']) if i['name'] == lemma['problem'])
            return check_sketch(lemma_task(item, state, problem), Path(path).read_text(encoding='utf-8'),
                                closed=lemma['statement'])
        item = next(i for i in bench.load(info['set']) if i['name'] == problem)
        return check_sketch(_task(item), Path(path).read_text(encoding='utf-8'))
    except Exception as exc:  # noqa: BLE001 - 静态检查的报错（名称不符、禁用词）原样告诉 agent
        return dict(ok=False, reason=str(exc))


def lemma_check(run, lemma, path):
    from .verify import check_submission
    state = load_state(run)
    info = state['lemmas'].get(lemma)
    if not info:
        return dict(ok=False, reason=f'轮次 {run} 里没有引理 {lemma}')
    item = next(i for i in bench.load(info['set']) if i['name'] == info['problem'])
    try:
        return check_submission(lemma_task(item, state, lemma),
                                main_last(Path(path).read_text(encoding='utf-8'), lemma), closed=info['statement'])
    except Exception as exc:  # noqa: BLE001
        return dict(ok=False, reason=str(exc))


def main_last(body, lemma):
    """把主定理（`lemma` 或 `lemma_disproof`）那一段挪到文件最后：agent 常把辅助引理写在主定理后面，内容没错只是顺序不合规。
    只在原文被静态检查拒收时才动；分段用去掉注释后的文本（块注释里顶格的行不能当成新声明）。"""
    from .statement import StatementError, analyse_submission, strip_comments
    disproof = re.search(r'^(?:theorem|lemma)\s+' + re.escape(lemma) + r'_disproof(?![\w\'])', strip_comments(body), re.M)
    try:
        analyse_submission(body, lemma, bool(disproof))
        return body
    except StatementError:
        pass
    blocks, current = [], []
    for line in strip_comments(body).splitlines():
        if line and not line[0].isspace() and current and not line.startswith(('--', '/-', '@[')) \
                and not (current[-1].startswith('@[') and not current[-1][0].isspace()):
            blocks.append(current)
            current = []
        current.append(line)
    if current:
        blocks.append(current)
    head = re.compile(r'(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+(' + re.escape(lemma) + r'(?:_disproof)?)(?![\w\'])')
    mains = [i for i, b in enumerate(blocks) if head.match(b[0])]
    if len(mains) != 1 or mains[0] == len(blocks) - 1:
        return body
    i = mains[0]
    rest = blocks[:i] + blocks[i + 1:]
    return '\n'.join('\n'.join(b) for b in rest + [blocks[i]]).rstrip('\n') + '\n'


def aux_names(name, text):
    """评测检查器要求附加定理都叫 `<题名>_aux…`：把子引理 `<题名>_d<k>_h<i>`（及其辅助引理）改名成 `<题名>_aux_d<k>_h<i>`。
    左边界：`pp_d1_h1`、`Foo.p_d1_h1` 这类只是包含题名的标识符不改。"""
    return re.sub(r"(?<![\w.'])" + re.escape(name) + r'_(d\d+_h\d+)', name + r'_aux_\1', text)


def assemble_body(name, skeleton, lemma_bodies, lemma_args):
    """机械拼装：骨架里的定义最先（引理的命题用到它们），然后是引理证明，最后是主定理，
    骨架里每个 sorry 处把所有引理挨个试（sorry 与目标不必一一对应）。"""
    context = plan_context(skeleton, name)
    if context:
        skeleton = skeleton[_main_decl(skeleton, name).start():]
    lemma_bodies = [aux_names(name, drop_redefinitions(b, context)) for b in lemma_bodies]
    lemma_args = [(aux_names(name, lemma), args) for lemma, args in lemma_args]
    options = []
    for lemma, args in lemma_args:
        if args:
            options.append(f'exact @{lemma} {" ".join(args)}')
        options += [f'exact {lemma}', f'apply {lemma} <;> assumption', f'simpa using {lemma}']
    combined = '(first | ' + ' | '.join(options) + ')'
    return _join(context, *lemma_bodies) + '\n\n' + HOLE.sub(lambda _: combined, skeleton)


class Portfolio(Scheduler):
    """在调度器上加几种工作项：sketch、lemma、assemble，以及卡住的子引理再拆一层用的 split、split_sketch，
    放在一个共享队列里，前一步完成后把下一步放进去。"""
    split, depth = 0, 1
    audit = True  # 最后一个没证出的空洞先查是不是原题换了说法（见 _audit）

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.active_problems = set()
        self.queue_changed = threading.Condition(self.lock)

    def run_portfolio(self, set_name, problems, k=6, lemma_minutes=None, lemma_attempts=2, revive=False, split=0, depth=1):
        # split：一条子引理用完尝试次数还没证出、而且还有图在等它时，再把它拆成 split 张子图（递归，最多 depth 层）
        self.set_name, self.k, self.lemma_attempts = set_name, k, lemma_attempts
        self.split, self.depth = split, depth
        self.lemma_seconds = self.task_seconds if lemma_minutes is None else lemma_minutes * 60
        if self.problem_tokens and self.lemma_seconds != self.task_seconds:
            raise ValueError('Token-budgeted portfolio uses the same --task-minutes for planners and provers')
        self.items = {i['name']: i for i in bench.load(set_name) if i['name'] in set(problems)}
        missing = set(problems) - set(self.items)
        if missing:
            raise ValueError(f'评测集里没有这些题：{sorted(missing)}')
        desk_round = self._configure_bench_mode(self.items.values())
        self.state = load_state(self.run)
        if self.state['problems'] and (self.state.get('blind', False) != self.blind or
                                       desk_round and 'blind' not in self.state):
            raise ValueError(f'Round {self.run} has different or unrecorded blind mode; use a new round name')
        self.state['blind'] = self.blind
        legacy = DATA / 'staging' / 'agents' / self.run
        if legacy.is_dir() and not self.scratch.exists():
            self.scratch = legacy  # 旧轮次接着跑：引理文件都在旧位置
        for p in problems:
            self.state['problems'].setdefault(p, dict(set=set_name, dags={}, solved_by=None))
        self._save()
        if revive:
            # 旧版本把检查器拒收的引理记成 uncheckable 并让用到它的图作废：这些引理重新开放，
            # 只因它们作废的图（有 uncheckable 引理、没有被证伪的引理）恢复。只动这一轮的题。
            for p in problems:
                for d in self.state['problems'][p]['dags'].values():
                    holes = [self.state['lemmas'][h['lemma']]['status'] for h in d['holes']]
                    if d['status'] == 'dead' and 'uncheckable' in holes and 'disproved' not in holes:
                        d['status'] = 'open'
            for lemma in self.state['lemmas'].values():
                if lemma['status'] == 'uncheckable' and lemma['problem'] in set(problems):
                    lemma.update(status='open', attempts=0)
        for lemma in self.state['lemmas'].values():
            lemma['queued'] = False  # 排队标记只在本次运行内有效
        # 接着上次的状态跑：已有骨架的图不再重写；没证完的子引理、该拼装的图重新排队
        self.queue = [('sketch', p, i) for p in problems
                      for i in [*range(1, k + 1), *self.state['problems'][p].get('resketch', [])]
                      if f'd{i}' not in self.state['problems'][p]['dags']]
        for name, lemma in self.state['lemmas'].items():
            lemma['splitting'] = False  # 和 queued 一样只在本次运行内有效
            for d in lemma.get('splits', {}).values():
                if d['status'] == 'assembling':
                    d['status'] = 'open'
            if lemma['problem'] not in self.items or lemma['status'] not in ('open', 'unsolved') or not self._live(lemma):
                continue
            if lemma.get('attempts', 0) < lemma_attempts:
                lemma['status'], lemma['queued'] = 'open', True
                self.queue.append(('lemma', lemma['problem'], name))
            elif lemma.get('audit') == 'queued' or self._may_audit(name):
                lemma['audit'] = 'queued'
                self.queue.append(('audit', lemma['problem'], name))
            elif self._may_split(lemma):
                self.queue.append(('split', lemma['problem'], name))
            elif lemma.get('splits'):
                # 上次已经拆过：没写出的子图补派规划者
                self.queue += [('split_sketch', lemma['problem'], name, i) for i in range(1, split + 1)
                               if f'd{i}' not in lemma['splits']]
        for p in problems:
            for d in self.state['problems'][p]['dags'].values():
                if d['status'] == 'assembling':  # 上次拼装到一半被打断
                    d['status'] = 'open'
        self.busy = 0
        self.file_lock = threading.Lock()
        for p in problems:
            self._maybe_assemble(p)
        for name, lemma in list(self.state['lemmas'].items()):
            if lemma['problem'] in self.items and lemma.get('splits'):
                self._maybe_assemble_lemma(name)
        out = self._run_threads(self._worker, ())
        solved = [p for p in problems if self.state['problems'][p]['solved_by']]
        return dict(out or {}, solved=len(solved), problems=len(problems), solved_list=solved,
                    state=str(_state_path(self.run)))

    # ---- 状态 ----
    def _save(self):
        _state_path(self.run).parent.mkdir(parents=True, exist_ok=True)
        tmp = _state_path(self.run).with_suffix('.tmp')
        tmp.write_text(json.dumps(self.state, ensure_ascii=False, indent=1), encoding='utf-8')
        tmp.replace(_state_path(self.run))

    def _take(self):
        with self.queue_changed:
            while True:
                if self.stop_reason:
                    return None
                # 已经解出的题不再派活
                self.queue = [w for w in self.queue if not self.state['problems'][w[1]]['solved_by']
                              and (self._can_call(w[1]) or w[0] == 'assemble' and self._can_use_result(w[1]))]
                eligible = [i for i, work in enumerate(self.queue) if work[1] not in self.active_problems]
                if eligible:
                    self.busy += 1
                    # 先做离拼完一张题目图最近的活（同分时先来先做）：工人少时别把时间花在还差很多步的图上
                    best = min(eligible, key=lambda i: (self._distance(self.queue[i]), i))
                    work = self.queue.pop(best)
                    if self.problem_tokens:
                        # Usage is known at the call boundary, so two in-flight calls cannot share a remaining budget.
                        self.active_problems.add(work[1])
                    return work
                if not self.busy:
                    self.stop_reason = '所有题目的拆解都已处理完'
                    return None
                self.queue_changed.wait()

    def _push(self, *items):
        with self.queue_changed:
            self.queue.extend(items)
            self.queue_changed.notify_all()

    def _live(self, info):
        """还有没有人在等这条引理：题目的某张图还开着，或者某个父引理的某张子图还开着（父引理本身也还活着）。"""
        if any(self.state['problems'][info['problem']]['dags'][d]['status'] == 'open' for d in info['dags']):
            return True
        for parent, sdag in info.get('parents', []):
            up = self.state['lemmas'][parent]
            # 子图登记到一半（父链接已加、子图还没存）时按“还开着”算
            if up['status'] != 'proved' and up.get('splits', {}).get(sdag, {}).get('status', 'open') == 'open' and self._live(up):
                return True
        return False

    def _missing(self, holes):
        return len({h['lemma'] for h in holes if self.state['lemmas'][h['lemma']]['status'] != 'proved'})

    def _need(self, info, seen=()):
        """证出这条引理之后，离拼完某张还开着的题目图最少还差几条别的引理（没有活路时为无穷大）。"""
        best = float('inf')
        for d in info['dags']:
            dag = self.state['problems'][info['problem']]['dags'][d]
            if dag['status'] == 'open':
                best = min(best, self._missing(dag['holes']) - 1)
        for parent, sdag in info.get('parents', []):
            up = self.state['lemmas'][parent]
            split = up.get('splits', {}).get(sdag, {})
            if parent in seen or up['status'] == 'proved' or split.get('status', 'open') != 'open':
                continue
            best = min(best, self._missing(split.get('holes', [])) - 1 + self._need(up, seen + (parent,)))
        return best

    def _distance(self, work):
        """排队用的优先级：越小越先做。骨架（新的图）最先；拼装次之；引理和再拆按离拼完的距离。"""
        kind = work[0]
        if kind in ('sketch', 'assemble', 'assemble_lemma'):
            return -1
        info = self.state['lemmas'].get(work[2])
        if not info:
            return 0
        need = self._need(info)
        return need + (0.5 if kind in ('split', 'split_sketch') else 0)  # 同样距离时先直接证，再拆

    def _may_split(self, info):
        return (self.split and info['status'] == 'unsolved' and info.get('depth', 0) < self.depth
                and not info.get('splits') and not info.get('splitting'))

    def _kill_users(self, info):
        """这条引理被证伪：用到它的题目图、父引理的子图全部作废。"""
        for d in info['dags']:
            self.state['problems'][info['problem']]['dags'][d]['status'] = 'dead'
        for parent, sdag in info.get('parents', []):
            self.state['lemmas'][parent]['splits'][sdag]['status'] = 'dead'

    def _resolved(self, lemma):
        """引理证出后，看看用到它的题目图和父引理子图能不能拼装。"""
        info = self.state['lemmas'][lemma]
        self._maybe_assemble(info['problem'])
        for parent, _ in info.get('parents', []):
            self._maybe_assemble_lemma(parent)
        # 兄弟空洞证出后，一条早已试够的引理可能成了图里最后一步：这时才查它是不是原题换了说法
        for d in info['dags']:
            for h in self.state['problems'][info['problem']]['dags'][d]['holes']:
                if self._may_audit(h['lemma']):
                    with self.file_lock:
                        self.state['lemmas'][h['lemma']]['audit'] = 'queued'
                    self._push(('audit', info['problem'], h['lemma']))

    def _agent_down(self, code, used, agent, work, began, slow=False):
        """agent 本身没跑起来（退出码非 0 且一个 token 都没用）：多半是 Codex 服务或网络故障，不是题难。
        不算一次尝试、不记失败的骨架，把这项活原样放回队列；连续几次这样由调度器暂停、探测、必要时停下。"""
        problem = work[1]
        if not self._can_use_result(problem):
            self._record(dict(mode='portfolio-' + work[0].replace('_', '-'), problem=problem,
                              task='/'.join(str(x) for x in work[1:3]), worker=agent, outcome='token_budget',
                              progress=bool(used), seconds=round(time.time() - began), tokens=used, exit=code,
                              timed_out=slow, reason='Per-problem token budget exceeded',
                              message=self.last_raw.get(agent, '')[-800:]))
            return True
        if code == 0 or used:
            return False
        self._record(dict(mode='portfolio-' + work[0].replace('_', '-'), problem=problem,
                          task='/'.join(str(x) for x in work[1:3]), worker=agent,
                          outcome='agent_error', progress=False, seconds=round(time.time() - began), tokens=0, exit=code,
                          timed_out=slow, reason='agent 没有跑起来（退出码非 0、没有用 token），放回队列',
                          message=self.last_raw.get(agent, '')[-800:]))  # Codex 的原始输出：看得出是限额、断线还是别的
        if self.problem_tokens:
            with self.lock:
                self.started -= 1
        self._push(work)
        return True

    def _worker(self, index):
        agent = f'{self.run}-w{index}'
        (self.scratch / agent).mkdir(parents=True, exist_ok=True)
        while True:
            self._wait_for_memory()  # 先等内存再挑活：等完再按当时的优先级挑，挑到的活不会在等待中过时
            work = self._take()
            if work is None:
                return
            try:
                if self._may_start():
                    getattr(self, '_' + work[0])(agent, *work[1:])
            finally:
                with self.queue_changed:
                    self.busy -= 1
                    self.active_problems.discard(work[1])
                    self.queue_changed.notify_all()

    # ---- sketch ----
    def _agent_context(self, item, agent):
        workspace = self._problem_workspace(item)
        folder = (self.scratch / 'goldbach-drafts' / item['name'] / agent
                  if workspace else self.scratch / agent)
        folder.mkdir(parents=True, exist_ok=True)
        return workspace, folder

    def _rejected_note(self, problem):
        rejected = self.state['problems'][problem].get('rejected', [])
        if not rejected:
            return ''
        return REJECTED_NOTE.format(statements='\n'.join(f'- {r["statement"][:2000]}' for r in rejected))

    def _sketch(self, agent, problem, k):
        from .verify import check_sketch
        item = self.items[problem]
        dag = f'd{k}'
        workspace, folder = self._agent_context(item, agent)
        path = folder / f'{problem}.{dag}.sketch.lean'
        path.unlink(missing_ok=True)
        prompt = SKETCH_PROMPT.format(k=k, K=self.k, root=workspace.project if workspace else item.get('lean_project', ROOT),
                                      agent=agent, name=problem, statement=task_signature(item),
                                      opens_note=_opens_note(item), notes=_notes(item) + self._rejected_note(problem), file=path,
                                      check=_check_note(item, path, f'portfolio-sketch-check {self.run} {problem}', blind=self.blind),
                                      strategy=STRATEGIES[(k - 1) % len(STRATEGIES)])
        began = time.time()
        code, message, used, slow = self._invoke_for_problem(prompt, agent, workspace, folder, problem=problem, artifact=path)
        if self._agent_down(code, used, agent, ('sketch', problem, k), began, slow):  # Codex 出错（不是题难）：不算一次尝试，放回队列
            return
        check = dict(ok=False, reason='没有交出骨架')
        if path.is_file() and not path.is_symlink():
            try:
                check = check_sketch(_task(item), path.read_text(encoding='utf-8'))
            except Exception as exc:  # noqa: BLE001
                check = dict(ok=False, reason=str(exc))
        prop = problem_prop(item)
        if check.get('ok') and prop and any(_same(h['statement'], prop) for h in check['holes']):
            check = dict(ok=False, reason='骨架把原题原样留成了空洞，等于没拆')
        holes = []
        if check.get('ok'):
            with self.file_lock:
                holes = self._register_holes(problem, f'{problem}_{dag}', check['holes'], depth=0, dag=dag,
                                             context=plan_context(path.read_text(encoding='utf-8'), problem))
                self.state['problems'][problem]['dags'][dag] = dict(skeleton=path.read_text(encoding='utf-8'), holes=holes,
                                                                    status='open', planner=agent)
                self._save()
        self._record(dict(mode='portfolio-sketch', problem=problem, task=f'{problem}/{dag}', worker=agent,
                          outcome=f'{len(holes)} holes' if check.get('ok') else 'failed', progress=bool(holes),
                          seconds=round(time.time() - began), tokens=used, exit=code, timed_out=slow,
                          reason=check.get('reason', '')[:300], message=message[-500:]))
        for h in holes:
            lemma = self.state['lemmas'][h['lemma']]
            if lemma['status'] == 'open' and not lemma.get('queued'):
                lemma['queued'] = True
                self._push(('lemma', problem, h['lemma']))
        self._maybe_assemble(problem)

    def _register_holes(self, problem, prefix, found, depth, dag=None, parent=None, context=''):
        """把骨架的空洞登记成子引理。结构相同的子命题只证一次，各处共用；子图的空洞只和同一父引理下的共用，
        因为拼装时附加定理必须叫 `<父引理>_aux…`。"""
        holes = []
        for h_index, hole in enumerate(found, 1):
            # 同名的定义在不同拆法里可以不一样：只有定义也相同时才共用
            same = next((n for n, l in self.state['lemmas'].items() if l['problem'] == problem and l['hash'] == hole['hash']
                         and lemma_context(self.state, n) == context
                         and (not parent or n.startswith(parent[0] + '_'))), None)
            lemma = same or f'{prefix}_h{h_index}'
            if not same:
                self.state['lemmas'][lemma] = dict(set=self.set_name, problem=problem, statement=hole['statement'],
                                                   hash=hole['hash'], status='open', dags=[], depth=depth, context=context)
            info = self.state['lemmas'][lemma]
            info['depth'] = min(info.get('depth', 0), depth)  # 共用时按最浅的用法算层数
            if dag:
                info['dags'].append(dag)
            if parent:
                info.setdefault('parents', []).append(list(parent))
            holes.append(dict(lemma=lemma, args=hole.get('args', [])))
        return holes

    # ---- split：把卡住的子引理再拆一层 ----
    def _split(self, agent, problem, lemma):
        info = self.state['lemmas'][lemma]
        with self.file_lock:
            if info['status'] == 'proved' or not self._live(info) or info.get('splitting') or info.get('splits'):
                return
            info['splitting'] = True
        self._push(*[('split_sketch', problem, lemma, i) for i in range(1, self.split + 1)])

    def _split_sketch(self, agent, problem, lemma, k):
        from .verify import check_sketch
        info = self.state['lemmas'][lemma]
        if info['status'] == 'proved' or not self._live(info):
            return
        item = self.items[problem]
        sdag = f'd{k}'
        workspace, folder = self._agent_context(item, agent)
        path = folder / f'{lemma}.{sdag}.sketch.lean'
        path.unlink(missing_ok=True)
        task = lemma_task(item, self.state, lemma)
        prompt = SKETCH_PROMPT.format(k=k, K=self.split, root=workspace.project if workspace else ROOT,
                                      agent=agent, name=lemma, statement=': ' + info['statement'],
                                      opens_note=_opens_note(item), notes=_notes(task) + SPLIT_NOTE.format(problem=problem),
                                      check=_check_note(task, path, f'portfolio-sketch-check {self.run} {lemma}', blind=self.blind),
                                      file=path, strategy=STRATEGIES[(k - 1) % len(STRATEGIES)])
        began = time.time()
        code, message, used, slow = self._invoke_for_problem(prompt, agent, workspace, folder, problem=problem, artifact=path)
        if self._agent_down(code, used, agent, ('split_sketch', problem, lemma, k), began, slow):
            return
        check = dict(ok=False, reason='没有交出骨架')
        if path.is_file() and not path.is_symlink():
            try:
                check = check_sketch(lemma_task(item, self.state, lemma), path.read_text(encoding='utf-8'),
                                     closed=info['statement'])
            except Exception as exc:  # noqa: BLE001
                check = dict(ok=False, reason=str(exc))
        if check.get('ok') and any(_same(h['statement'], info['statement']) for h in check['holes']):
            check = dict(ok=False, reason='骨架把整条引理原样留成了空洞，等于没拆')
        holes = []
        with self.file_lock:
            if check.get('ok'):
                info.setdefault('splits', {})[sdag] = dict(skeleton=path.read_text(encoding='utf-8'), holes=[],
                                                           status='open', planner=agent)
                holes = self._register_holes(problem, f'{lemma}_{sdag}', check['holes'], depth=info.get('depth', 0) + 1,
                                             parent=(lemma, sdag),
                                             context=_join(lemma_context(self.state, lemma),
                                                           plan_context(path.read_text(encoding='utf-8'), lemma)))
                info['splits'][sdag]['holes'] = holes
            else:  # 记下失败，接着跑时不再重派这个规划者
                info.setdefault('splits', {})[sdag] = dict(skeleton='', holes=[], status='failed', planner=agent)
            self._save()
        self._record(dict(mode='portfolio-split', problem=problem, task=f'{lemma}/{sdag}', worker=agent,
                          outcome=f'{len(holes)} holes' if check.get('ok') else 'failed', progress=bool(holes),
                          seconds=round(time.time() - began), tokens=used, exit=code, timed_out=slow,
                          reason=check.get('reason', '')[:300], message=message[-500:]))
        for h in holes:
            sub = self.state['lemmas'][h['lemma']]
            with self.file_lock:
                fresh = sub['status'] == 'open' and not sub.get('queued')
                sub['queued'] = sub.get('queued') or fresh
            if fresh:
                self._push(('lemma', problem, h['lemma']))
        self._maybe_assemble_lemma(lemma)

    def _maybe_assemble_lemma(self, lemma):
        """子图的空洞全部证出：机械拼成这条引理的证明，由内核按这条引理的命题检查。"""
        from .verify import check_submission
        info = self.state['lemmas'][lemma]
        if not self._can_use_result(info['problem']):
            return
        with self.file_lock:
            if info['status'] == 'proved':
                return
            ready = [(s, d) for s, d in info.get('splits', {}).items() if d['status'] == 'open' and d['holes']
                     and all(self.state['lemmas'][h['lemma']]['status'] == 'proved' for h in d['holes'])]
            for _, d in ready:
                d['status'] = 'assembling'
            self._save()
        item = self.items[info['problem']]
        for sdag, d in ready:
            subs = list(dict.fromkeys(h['lemma'] for h in d['holes']))
            body = main_last(assemble_body(lemma, d['skeleton'], [self.state['lemmas'][l]['body'] for l in subs],
                                           [(h['lemma'], h['args']) for h in d['holes']]), lemma)
            result = check_submission(lemma_task(item, self.state, lemma), body, closed=info['statement'])
            if not result.get('ok'):  # 机械拼装失败：派一个 agent 手工拼（排队，不在这里同步等）
                self._push(('assemble_lemma', info['problem'], lemma, sdag, result.get('reason', '')[:300]))
                self._record(dict(mode='portfolio-lemma-assemble', problem=info['problem'],
                                  task=f'{lemma}/{sdag}', worker='-', outcome='mechanical failed',
                                  progress=False, seconds=0, tokens=0, exit=0, timed_out=False,
                                  reason=result.get('reason', '')[:300], message=''))
                continue
            with self.file_lock:
                d['status'] = 'solved' if result.get('ok') else 'assembly_failed'
                if result.get('ok') and info['status'] != 'proved':
                    info.update(status='proved', body=body, proved_by=sdag, copied=self._copy_of(body, subs, item=item))
                self._save()
            self._record(dict(mode='portfolio-lemma-assemble', problem=info['problem'],
                              task=f'{lemma}/{sdag}', worker='-', copied=info.get('copied'),
                              outcome='proved' if result.get('ok') else 'failed', progress=bool(result.get('ok')),
                              seconds=0, tokens=0, exit=0, timed_out=False, reason=result.get('reason', '')[:300], message=''))
            if result.get('ok'):
                self._resolved(lemma)
                return

    def _assemble_lemma(self, agent, problem, lemma, sdag, reason):
        from .verify import check_submission
        info = self.state['lemmas'][lemma]
        d = info['splits'][sdag]
        if info['status'] == 'proved':
            with self.file_lock:
                d['status'] = 'open'
            return
        item = self.items[problem]
        workspace, folder = self._agent_context(item, agent)
        subs = list(dict.fromkeys(h['lemma'] for h in d['holes']))
        files = []
        for l in subs:
            f = folder / f'{l}.proved.lean'
            f.unlink(missing_ok=True)
            f.write_text(self.state['lemmas'][l]['body'], encoding='utf-8')
            files.append(str(f))
        skel = folder / f'{lemma}.{sdag}.skeleton.lean'
        skel.unlink(missing_ok=True)
        skel.write_text(d['skeleton'], encoding='utf-8')
        out = folder / f'{lemma}.{sdag}.final.lean'
        out.unlink(missing_ok=True)
        prompt = ASSEMBLE_LEMMA_PROMPT.format(root=workspace.project if workspace else ROOT, agent=agent, name=lemma,
                                             reason=reason, skeleton=skel, lemmas=', '.join(files), file=out,
                                             check=_check_note(item, out, f'portfolio-lemma-check {self.run} {lemma}', blind=self.blind))
        began = time.time()
        code, message, used, slow = self._invoke_for_problem(prompt, agent, workspace, folder, problem=problem, artifact=out)
        if self._agent_down(code, used, agent, ('assemble_lemma', problem, lemma, sdag, reason), began, slow):
            if not self._can_use_result(problem):
                with self.file_lock:
                    d['status'] = 'token_budget'
                    self._save()
            return
        result = dict(ok=False, reason='没有交出拼装结果')
        if out.is_file() and not out.is_symlink():
            body = main_last(out.read_text(encoding='utf-8'), lemma)
            result = check_submission(lemma_task(item, self.state, lemma), body, closed=info['statement'])
        ok = result.get('ok') and result.get('kind') == 'proved'
        with self.file_lock:
            d['status'] = 'solved' if ok else 'assembly_failed'
            if ok and info['status'] != 'proved':
                info.update(status='proved', body=body, proved_by=sdag, copied=self._copy_of(body, subs, item=item))
            self._save()
        self._record(dict(mode='portfolio-lemma-assemble', problem=problem,
                          task=f'{lemma}/{sdag}', worker=agent, copied=info.get('copied'),
                          outcome='proved' if ok else 'failed', progress=bool(ok), seconds=round(time.time() - began),
                          tokens=used, exit=code, timed_out=slow, reason='agent: ' + result.get('reason', '')[:280],
                          message=message[-300:]))
        if ok:
            self._resolved(lemma)

    # ---- 抄写检测 ----
    def _own_files(self):
        """本轮自己的草稿和状态（新位置，和所有检出里的旧位置）：接着上次跑时，自己上一次证出的引理不算抄写的来源。"""
        own = [SCRATCH / 'agents' / self.run, STATE_DIR / f'{self.run}.json']
        for d in provenance.legacy_dirs():   # 同名轮次在任何检出里留下的旧草稿和状态都是自己的
            own += [d / self.run, d / f'{self.run}.json']
        return own

    def _copy_of(self, body, lemmas=(), item=None):
        """证出的引理或题目是不是抄来的：自己和本轮开始前就有的别的文件比；用到的子引理里有抄来的，也算抄来的。
        返回来源（文件路径或 `lemma:<名字>`），不是抄的返回 None。"""
        item = item or {}
        if item.get('task_file') and not self.blind:
            return None
        for l in lemmas:
            if self.state['lemmas'][l].get('copied'):
                return f'lemma:{l}'
        copy = provenance.check_task(item, body, self.began,
                                     exclude=() if item.get('task_file') else self._own_files())
        return copy['source'] if copy['copied'] else None

    # ---- lemma ----
    def _lemma(self, agent, problem, lemma):
        from .verify import check_submission
        info = self.state['lemmas'][lemma]
        if info['status'] == 'proved' or not self._live(info):  # 用到它的图都已作废，或已经由子图拼出
            return
        item = self.items[problem]
        workspace, folder = self._agent_context(item, agent)
        path = folder / f'{lemma}.lean'
        path.unlink(missing_ok=True)
        last = info.get('last_attempt')
        previous = ''
        if last and Path(last['file']).is_file():
            earlier = Path(last['file'])
            if workspace and self.blind:
                draft = folder / f'{lemma}.previous.lean'
                draft.unlink(missing_ok=True)
                draft.write_text(earlier.read_text(encoding='utf-8'), encoding='utf-8')
                earlier = draft
            previous = PREVIOUS_NOTE.format(path=earlier, reason=last['reason'][:1500])
        task = lemma_task(item, self.state, lemma)  # 带着拆法的定义：提示里给证明者看，自检的命令也带上
        prompt = LEMMA_PROMPT.format(root=workspace.project if workspace else ROOT, agent=agent, lemma=lemma,
                                     problem=problem, statement=info['statement'],
                                     opens_note=_opens_note(item), notes=_notes(task), file=path,
                                     check=_check_note(task, path, f'portfolio-lemma-check {self.run} {lemma}', blind=self.blind),
                                     minutes=self.lemma_seconds // 60, previous=previous)
        began = time.time()
        code, message, used, slow = self._invoke_for_problem(prompt, agent, workspace, folder, problem=problem, artifact=path,
                                                            seconds=self.lemma_seconds)
        if self._agent_down(code, used, agent, ('lemma', problem, lemma), began, slow):
            return
        status, reason = 'unsolved', '没有交出证明'
        if path.is_file() and not path.is_symlink():
            body = main_last(path.read_text(encoding='utf-8'), lemma)
            try:
                result = check_submission(task, body, closed=info['statement'])
            except StatementError as exc:  # 提交本身不合规（剩 sorry、辅助引理名不对……）：算没证出来，可以再试
                result = dict(ok=False, reason=str(exc))
            reason = result.get('reason', '')
            if result.get('errors'):
                reason += '\n' + json.dumps(result['errors'], ensure_ascii=False)[:1200]
            if not result.get('ok'):
                # 留一份失败的提交给下一次尝试参考（工人目录下次会被覆盖，所以另存）
                keep = self.scratch / 'attempts' / f'{lemma}.{info.get("attempts", 0) + 1}.lean'
                keep.parent.mkdir(parents=True, exist_ok=True)
                keep.write_text(body, encoding='utf-8')
                with self.file_lock:  # 别的线程可能正在 _save 里序列化这个字典
                    info['last_attempt'] = dict(file=str(keep), reason=reason)
            if result.get('ok'):
                status = 'disproved' if result['kind'] == 'disproved' else 'proved'
                copied = self._copy_of(body, item=item) if status == 'proved' else None
        with self.file_lock:  # 别的线程可能正在 _save 里序列化状态：改共享字典都在锁里
            if status == 'proved':
                info.update(body=body, copied=copied)
            info['status'] = status
            info['attempts'] = info.get('attempts', 0) + 1
            if status == 'disproved':  # 拆法不成立：用到它的图（题目图、父引理的子图）全部作废
                self._kill_users(info)
            self._save()
        self._record(dict(mode='portfolio-lemma', problem=problem, task=lemma, worker=agent, outcome=status,
                          progress=status != 'unsolved', copied=info.get('copied'),
                          seconds=round(time.time() - began), tokens=used, exit=code, timed_out=slow,
                          reason=reason[:300], message=message[-500:]))
        if status == 'proved':
            self._resolved(lemma)
        elif status == 'unsolved' and info['attempts'] < self.lemma_attempts:
            self._push(('lemma', problem, lemma))  # 再派一个人接着试（放到队尾，先让别的图推进）
        elif status == 'unsolved':
            self._stuck(problem, lemma)

    def _stuck(self, problem, lemma):
        """试够了还没证出：它若是某张图里唯一没证出的空洞，先查它是不是原题换了个说法（是就整张图作废、重新拆）；
        否则（或查不出）照旧再拆一层。"""
        info = self.state['lemmas'][lemma]
        if self._may_audit(lemma):
            info['audit'] = 'queued'
            self._push(('audit', problem, lemma))
        elif self._may_split(info) and self._live(info):
            self._push(('split', problem, lemma))

    # ---- audit：最后一步是不是原题换了说法 ----
    def _last_hole_dags(self, lemma):
        """这条引理是唯一没证出的空洞的那些还开着的题目图。"""
        info = self.state['lemmas'][lemma]
        dags = self.state['problems'][info['problem']]['dags']
        return [d for d in info['dags'] if dags[d]['status'] == 'open' and
                {h['lemma'] for h in dags[d]['holes'] if self.state['lemmas'][h['lemma']]['status'] != 'proved'} == {lemma}]

    def _may_audit(self, lemma):
        info = self.state['lemmas'][lemma]
        return bool(self.audit and info['status'] == 'unsolved' and info.get('attempts', 0) >= self.lemma_attempts
                    and not info.get('audit') and info['problem'] in self.items and problem_prop(self.items[info['problem']])
                    and self._last_hole_dags(lemma))

    def _audit(self, agent, problem, lemma):
        from .verify import check_submission
        info = self.state['lemmas'][lemma]
        dags = self._last_hole_dags(lemma)
        if info['status'] == 'proved' or not dags:
            with self.file_lock:
                info['audit'] = 'skipped'
                self._save()
            return self._stuck(problem, lemma) if info['status'] != 'proved' else None
        item = self.items[problem]
        dag = self.state['problems'][problem]['dags'][dags[0]]
        others = [self.state['lemmas'][l]['statement'] for l in dict.fromkeys(h['lemma'] for h in dag['holes']) if l != lemma]
        goal = ' →\n  '.join(f'({s})' for s in [problem_prop(item), *others, info['statement']])
        name = f'{lemma}_audit'
        task = lemma_task(item, self.state, lemma, name=name, statement=goal)
        workspace, folder = self._agent_context(item, agent)
        path, direct = folder / f'{name}.lean', folder / f'{lemma}.lean'
        path.unlink(missing_ok=True)
        direct.unlink(missing_ok=True)
        prompt = AUDIT_PROMPT.format(root=workspace.project if workspace else ROOT, agent=agent, problem=problem,
                                     lemma=lemma, n=len(others), name=name, goal=goal, notes=_notes(task), file=path,
                                     direct=direct, check=_check_note(task, path, f'portfolio-lemma-check {self.run} {lemma}',
                                                                      blind=self.blind))
        began = time.time()
        code, message, used, slow = self._invoke_for_problem(prompt, agent, workspace, folder, problem=problem, artifact=path,
                                                            seconds=self.lemma_seconds)
        if self._agent_down(code, used, agent, ('audit', problem, lemma), began, slow):
            return
        outcome, reason = 'not_shown', '没有交出蕴含的证明'
        if direct.is_file() and not direct.is_symlink():  # 顺手把这一步本身证出来了：按普通证明收
            body = main_last(direct.read_text(encoding='utf-8'), lemma)
            try:
                result = check_submission(lemma_task(item, self.state, lemma), body, closed=info['statement'])
            except StatementError as exc:
                result = dict(ok=False, reason=str(exc))
            if result.get('ok') and result.get('kind') == 'proved':
                with self.file_lock:
                    info.update(status='proved', body=body, copied=self._copy_of(body, item=item), audit='proved_instead')
                    self._save()
                self._record(dict(mode='portfolio-audit', problem=problem, task=lemma, worker=agent, outcome='proved',
                                  progress=True, seconds=round(time.time() - began), tokens=used, exit=code,
                                  timed_out=slow, reason='proved the lemma itself', message=message[-500:]))
                return self._resolved(lemma)
        if path.is_file() and not path.is_symlink():
            try:
                result = check_submission(task, main_last(path.read_text(encoding='utf-8'), name), closed=goal)
            except StatementError as exc:
                result = dict(ok=False, reason=str(exc))
            reason = result.get('reason', '')
            if result.get('ok') and result.get('kind') == 'proved':
                outcome = 'equivalent'
        with self.file_lock:
            info['audit'] = outcome
            if outcome == 'equivalent':
                # 原题加上已证的其余空洞就推出这一步：这一步不比原题容易，整张图没有进展
                p = self.state['problems'][problem]
                for d in dags:
                    p['dags'][d].update(status='dead', dead_reason=f'no_progress:{lemma}')
                p.setdefault('rejected', []).append(dict(dags=dags, lemma=lemma, statement=info['statement']))
                again = len(p.setdefault('resketch', [])) < self.k
                if again:
                    index = max([int(d[1:]) for d in p['dags']] + p['resketch'] + [self.k]) + 1
                    p['resketch'].append(index)
            self._save()
        self._record(dict(mode='portfolio-audit', problem=problem, task=lemma, worker=agent, outcome=outcome,
                          progress=outcome == 'equivalent', seconds=round(time.time() - began), tokens=used, exit=code,
                          timed_out=slow, reason=reason[:300], message=message[-500:]))
        if outcome == 'equivalent':
            if again:
                self._push(('sketch', problem, index))
        elif self._may_split(info) and self._live(info):
            self._push(('split', problem, lemma))

    # ---- assemble ----
    def _maybe_assemble(self, problem):
        if not self._can_use_result(problem):
            return
        with self.file_lock:
            p = self.state['problems'][problem]
            for dag, d in p['dags'].items():
                if d['status'] == 'open' and d['holes'] and all(self.state['lemmas'][h['lemma']]['status'] == 'proved' for h in d['holes']):
                    d['status'] = 'assembling'
                    self._push(('assemble', problem, dag))
            self._save()

    def _assemble(self, agent, problem, dag):
        d = self.state['problems'][problem]['dags'][dag]
        lemmas = list(dict.fromkeys(h['lemma'] for h in d['holes']))
        bodies = [self.state['lemmas'][l]['body'] for l in lemmas]
        began = time.time()
        body = assemble_body(problem, d['skeleton'], bodies, [(h['lemma'], h['args']) for h in d['holes']])
        item = self.items[problem]
        check = dict(before=self.began, exclude=() if item.get('task_file') else self._own_files(),
                     inherited=next((f'lemma:{l}' for l in lemmas if self.state['lemmas'][l].get('copied')), None))
        if self.blind:
            check['blind'] = True
        result = _safe_check(self.set_name, problem, body, self.run, **check)
        used, code, slow, message, how = 0, 0, False, '', 'mechanical'
        if not result.get('solved') and self._can_call(problem):
            # 机械拼装失败：派一个 agent 手工拼，结果仍由评测检查器判定
            workspace, folder = self._agent_context(item, agent)
            files = []
            for l, b in zip(lemmas, bodies):
                f = folder / f'{l}.proved.lean'
                f.unlink(missing_ok=True)
                f.write_text(b, encoding='utf-8')
                files.append(str(f))
            skel = folder / f'{problem}.{dag}.skeleton.lean'
            skel.unlink(missing_ok=True)
            skel.write_text(d['skeleton'], encoding='utf-8')
            out = folder / f'{problem}.{dag}.final.lean'
            out.unlink(missing_ok=True)
            prompt = ASSEMBLE_PROMPT.format(root=workspace.project if workspace else ROOT, agent=agent, name=problem,
                                            skeleton=skel, lemmas=', '.join(files), file=out,
                                            check=_check_note(item, out, f'bench-check --run {self.run}-practice {self.set_name} {problem}',
                                                              blind=self.blind))
            code, message, used, slow = self._invoke_for_problem(prompt, agent, workspace, folder, problem=problem, artifact=out)
            if self._agent_down(code, used, agent, ('assemble', problem, dag), began, slow):
                if not self._can_use_result(problem):
                    with self.file_lock:
                        d['status'] = 'token_budget'
                        self._save()
                return
            how = 'agent'
            if out.is_file() and not out.is_symlink():
                result = _safe_check(self.set_name, problem, out.read_text(encoding='utf-8'), self.run, **check)
        with self.file_lock:
            copied = (result.get('copy') or {}).get('copied')
            if result.get('solved') and copied:
                # 抄来的（拼出的证明或用到的子引理大段和本轮开始前就有的文件相同）：不算解出，别的图接着做
                d.update(status='copied', copied=result['copy']['source'])
            elif result.get('solved'):
                d['status'] = 'solved'
                self.state['problems'][problem]['solved_by'] = self.state['problems'][problem]['solved_by'] or dag
            else:
                d['status'] = 'assembly_failed'
            self._save()
        self._record(dict(mode='portfolio-assemble', problem=problem, task=f'{problem}/{dag}', worker=agent,
                          outcome=('copied' if copied else 'solved') if result.get('solved') else 'failed',
                          progress=bool(result.get('solved')) and not copied,
                          seconds=round(time.time() - began), tokens=used, exit=code, timed_out=slow,
                          reason=f'{how}: ' + result.get('reason', '')[:280], message=message[-300:],
                          **({'copied': result['copy']['copied'], 'copy_source': result['copy']['source']} if result.get('copy') else {})))


def _safe_check(set_name, problem, body, run, **copy_check):
    """评测检查器；静态检查拒收（命名、禁用词）时记为没解出。Lean、磁盘等基础设施错误照常抛出，不当成没解出。"""
    try:
        return bench.check(set_name, problem, body, run, 'scheduler', **copy_check)
    except StatementError as exc:
        return dict(ok=False, solved=False, reason=str(exc))


def summary(run):
    state = load_state(run)
    rows = []
    for p, info in state['problems'].items():
        dags = info['dags']
        lemmas = [l for l in state['lemmas'].values() if l['problem'] == p]
        rows.append(dict(problem=p, solved_by=info['solved_by'], dags=len(dags),
                         dag_status={s: sum(d['status'] == s for d in dags.values()) for s in {d['status'] for d in dags.values()}},
                         lemmas=len(lemmas), proved=sum(l['status'] == 'proved' for l in lemmas),
                         disproved=sum(l['status'] == 'disproved' for l in lemmas), copied_lemmas=sum(bool(l.get('copied')) for l in lemmas)))
    return dict(run=run, solved=sum(bool(r['solved_by']) for r in rows), problems=len(rows), rows=rows)
