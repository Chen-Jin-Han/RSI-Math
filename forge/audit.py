"""批量论文体检：每篇论文的命题由两个互不相干的 agent 各自形式化，再让 Lean 判定两版是否等价。

为什么这样做：Lean 只能保证“证明对”，保证不了“命题译对了”（statement fidelity），这是论文形式化公认的难点。
两个 agent 独立地从原文译出同一条命题，如果内核能证明两版等价，说明两人读出的意思一致，可信度比单人译高得多；
证出不等价或判不出来的，标成“存疑”交给人看。两人犯同一个错仍然可能，所以等价只是更可信，不是保证。

流程（每一步都是调度器里的一个工作项，多个工人并行地从同一个队列里取）：
1. formalise：一个 agent 读论文全文，写出命题清单 forge/data/papers/<编号>.json（原文、Lean 命题、备注），
   需要的新定义用 `forge define` 入库。不证明、不提交到队列。
2. twin：另一个 agent 只拿到原文和定义列表（不看第一版），为每条命题独立写一版 Lean 命题。
3. compare：两版结构哈希相同就直接算一致；否则让第三个 agent 证明 `A ↔ B` 或 `¬ (A ↔ B)`，由内核检查。
4. 一致的命题提交到任务队列（之后用 `forge run --prefix` 清队列证明或证伪）；不一致和判不出的写进清单等人看。
"""
import json
import re
import time
from pathlib import Path

from . import tasks
from .leanrun import DATA, ROOT
from .scheduler import FORGE, Scheduler
from .statement import closed_form

PAPERS = DATA / 'papers'
TEXTS = DATA / 'staging' / 'papers'

FORMALISE_PROMPT = '''You are auditing a mathematics paper in a Lean 4 + Mathlib project at {root}. Agent name: `{agent}`.
The paper's full text (LaTeX formulas inline) is in {text}. Paper id: {paper}.

Task: write a worklist of ALL the paper's mathematical claims, each formalised as a Lean statement, to {worklist}.
Format (JSON):
{{"arxiv": "{paper}", "title": "...", "url": "https://arxiv.org/abs/{paper}", "auditor": "{agent}",
  "definitions": [{{"name": "...", "lean": "<the def>", "notes": "..."}}],
  "statements": [{{"label": "Theorem 2.1", "name": "{prefix}thm2_1", "original": "<the claim, copied from the paper>",
                   "lean": "<binders> : <conclusion>", "notes": "<how you interpreted it>",
                   "implicit_assumptions": ["<condition the paper takes for granted> (<where it comes from>)"]}}],
  "skipped": [{{"label": "Remark 3.2", "reason": "..."}}]}}
Rules:
- Cover every claim, with no upper limit: all theorems, propositions, lemmas and corollaries, and also the checkable
  assertions in examples, remarks, tables (each row or entry that states a value), conjectures (formalise the statement;
  label it "Conjecture ...") and algorithms (their claimed output or correctness property). One statement per claim;
  split a numbered result with several parts into several statements (label "Theorem 2.1(ii)"). Skip only claims that
  need theory far beyond Mathlib or that are too vague to state; list every skipped claim in "skipped" with the reason.
- Every name starts with `{prefix}`. "original" must be the paper's own wording (LaTeX allowed), not a paraphrase.
- Formalise exactly what is printed, including hypotheses. Do not fix the paper; if it looks wrong, formalise it as
  printed and say so in notes.
- Implicit assumptions: papers leave conditions unstated that their formulas or setting need. For each statement list
  them in "implicit_assumptions" and ALSO put them in the Lean statement as hypotheses: global conventions
  ("throughout", "we always assume", notation sections, the section's setting), divisibility (q/2 means q even),
  non-zero denominators, positive dimension / length / exponent, a prime exponent >= 1, the characteristic (0 or odd
  when the paper divides by 2 or works over the reals), non-degenerate / non-trivial / non-empty objects. Each entry says
  where it comes from (a quoted sentence or the formula that needs it); do not add a condition the paper does not
  intend. A claim that is false only in such a degenerate case is a formalisation gap, not a paper error.
- If a statement needs a new definition, add it with `{forge} define <name> <file> --agent {agent}` (file containing one
  `def`; write it under {scratch}). Prefer Mathlib's existing notions; check with `{forge} lookup "<fragment>"`.
- Check every statement typechecks: `{forge} check-statement "<binders> : <conclusion>"`.
- Do not prove anything, do not run `{forge} propose`, do not edit files other than the worklist and your scratch files.
End with one line: RESULT: <number of statements> statements.
'''

TWIN_PROMPT = '''You are formalising one claim from a mathematics paper in a Lean 4 + Mathlib project at {root}. Agent: `{agent}`.
Another agent formalised the same claim separately; your version will be compared with theirs by the Lean kernel, so
work only from the paper. Do NOT open anything under forge/data/papers/ or other agents' scratch directories.

Paper text: {text} (read the surrounding section for notation and standing assumptions).
Claim ({label}):
{original}

Library definitions made for this paper (use them where the paper uses that notion; inspect with `{forge} source <name>`):
{definitions}

Write the statement as one line `<binders> : <conclusion>` to {out}. Formalise exactly what is printed, with all
hypotheses (including standing assumptions stated earlier in the paper). Also include the conditions the paper takes
for granted without stating them in the claim: divisibility (q/2 means q even), non-zero denominators, positive
dimension / length / exponent, the characteristic (0 or odd when the paper divides by 2), non-degenerate / non-trivial /
non-empty objects. List each such condition, one per line with where it comes from, in {assumptions}. Check it with
`{forge} check-statement "<binders> : <conclusion>"` until it typechecks. Do not prove it. Do not edit other files.
End with one line: RESULT: written.
'''

SECOND_EQUIV_NOTE = '''
This is a second attempt: an earlier agent could not decide. Search hard for a concrete instance where they differ
(small parameters, edge cases) as well as for a proof.
'''

EQUIV_PROMPT = '''In a Lean 4 + Mathlib project at {root} (agent `{agent}`), two people formalised the same claim from a paper.
Decide with a kernel-checked proof whether their versions are equivalent.

Version A: {a}
Version B: {b}

Write ONE of these to {proof}, in the project's checking format (the file is placed inside `namespace Mathlib2`):
- `theorem {name} : {closed} := by ...`              (they are equivalent)
- `theorem {name}_disproof : ¬ ({closed}) := by ...` (they are not equivalent: give a concrete instance where they differ)
Check your file with `{forge} equiv-check {name} {proof}` until it says ok. No sorry, axiom, or native_decide.
If after a real attempt you can do neither, leave no file and explain the difference you suspect in one sentence.
End with one line: RESULT: equivalent | different | unknown.
'''


PART_NOTE = '''
This paper is being formalised in {total} parts by different agents at the same time. You handle part {index}:
lines {first}-{last} of the text file (read earlier lines only for notation, definitions and standing assumptions).
Take every claim stated in your lines (no upper limit). Name new definitions `{prefix}p{index}_<name>` so they
cannot clash with other parts. If your lines hold no suitable claim, write the worklist with an empty statements list.
'''


FOCUS_NOTE = '''
SCOPE: formalise ONLY the claims listed below (they were selected for checking), plus the definitions they need.
Ignore every other claim in the paper. Use exactly these labels. If one of them cannot be stated, put it in "skipped"
with the reason. The text you have is the latest arXiv version; if a listed claim no longer appears in it as quoted
(for example it was corrected), formalise what the latest version says and explain in notes.
{claims}
'''

REVIEW_PROMPT = '''In a Lean 4 + Mathlib project at {root} (agent `{agent}`), two independent formalisations of one claim from a
paper were BOTH disproved by the Lean kernel. Before anyone says the paper is wrong, decide whether the disproof
refutes the claim as the authors intended, or only a formalisation that misses something the paper intends.

Paper text (latest arXiv version): {text}
Claim ({label}): {original}
Version A ({name}): {a}
Version B ({name}_tw): {b}
Conditions the formalisers listed as implicit: {assumptions}
Read the disproofs with `{forge} source {name}` and `{forge} source {name}_tw`.

Check, reading the whole relevant part of the paper (standing assumptions, notation sections, earlier definitions):
- does the counterexample violate a standing assumption, convention or notation of the paper?
- is it a degenerate case the paper clearly excludes (empty, trivial, zero, characteristic 2, ...)?
- is a definition misread (indexing, normalisation, which object a symbol denotes)?
- is it only a typo, where the paper's own proof or later use shows the intended statement holds?
Then recompute the counterexample independently of Lean: write a standalone Python 3 script to {script} that
computes the paper's two sides (or the claimed property) for the concrete instance FROM THE PAPER'S DEFINITIONS, not
from the Lean code, prints both values, and exits with status 0 only if the claim fails there. Run it.
Write JSON to {out}:
{{"verdict": "genuine" | "formalisation_gap" | "misprint" | "unsure", "reason": "<two or three sentences>",
  "counterexample": "<the counterexample in plain words with the concrete numbers, as a reader would check it>"}}
Use "genuine" only if you are confident the claim as intended is false. Do not edit any other file.
End with one line: RESULT: <verdict>.
'''


def split_lines(text, parts):
    """按行把论文切成 parts 段（1 起的闭区间行号），尽量在空行处切；去掉参考文献。"""
    lines = text.splitlines()
    end = len(lines)
    for i in range(len(lines) - 1, len(lines) // 2, -1):
        if re.match(r'\s*(References|Bibliography|REFERENCES)\s*$', lines[i]):
            end = i
            break
    parts = max(1, min(parts, end // 40 or 1))
    cuts, size = [0], end / parts
    for k in range(1, parts):
        j = int(k * size)
        while j < end - 1 and lines[j].strip():
            j += 1
        cuts.append(max(j, cuts[-1] + 1))
    cuts.append(end)
    return [(cuts[k] + 1, cuts[k + 1]) for k in range(parts) if cuts[k + 1] > cuts[k]]


def read_part(paper, index):
    """读一份部分清单；不存在或不是合法 JSON 对象时返回 None。"""
    try:
        d = json.loads((PAPERS / f'{paper}.part{index}.json').read_text(encoding='utf-8'))
    except (OSError, json.JSONDecodeError):
        return None
    return d if isinstance(d, dict) else None


def merge_parts(paper, total):
    """所有部分都能读时才合并并删掉部分文件；有任何一份读不了就什么都不写、不删，返回读不了的编号。"""
    parts = [read_part(paper, i) for i in range(total)]
    bad = [i for i, d in enumerate(parts) if d is None]
    if bad:
        return bad
    merged = dict(arxiv=paper, url=f'https://arxiv.org/abs/{paper}', definitions=[], statements=[], skipped=[])
    names = set()
    for d in parts:
        merged.setdefault('title', d.get('title'))
        merged['definitions'] += d.get('definitions') or []
        skipped = d.get('skipped')
        merged['skipped'] += skipped if isinstance(skipped, list) else ([skipped] if skipped else [])
        for st in d.get('statements') or []:
            if st.get('name') and st['name'] not in names:
                names.add(st['name'])
                merged['statements'].append(st)
    (PAPERS / f'{paper}.json').write_text(json.dumps(merged, ensure_ascii=False, indent=1), encoding='utf-8')
    for i in range(total):
        (PAPERS / f'{paper}.part{i}.json').unlink(missing_ok=True)
    return []


def prefix_for(paper):
    return 'x' + re.sub(r'[^0-9a-z]+', '_', paper.lower().split('v')[0]).strip('_') + '_'


def lead_prefix(paper):
    """Lean 核实队列里的命题另起前缀，不和整篇体检的命名冲突。"""
    return 'l' + prefix_for(paper)[1:]


def lead_worklist(paper):
    """线索的命题清单单独存放：它只含被核实的几条，不能算作整篇体检（站点导出只认 <编号>.json）。"""
    return PAPERS / f'{paper}.leads.json'


def equiv_task(name, a, b):
    return dict(name=name, statement=f': ({closed_form(a)}) ↔ ({closed_form(b)})')


def equiv_check(name, path):
    """供 agent 自检：读出两版命题，校验它写的等价证明或反例。"""
    from .verify import check_submission
    pair = _pairs().get(name)
    if not pair:
        return dict(ok=False, reason=f'没有等价检查任务 {name}')
    return _checked(equiv_task(name, pair['a'], pair['b']), Path(path).read_text(encoding='utf-8'))


def _checked(task, body):
    """内核校验；没通过就持入库锁再校验一次，排除“别的进程正在重建库、.olean 暂时不在”造成的误判。"""
    from .library import locked
    from .verify import check_submission
    result = check_submission(task, body)
    if not result['ok'] and result.get('errors'):
        with locked():
            result = check_submission(task, body)
    return result


PAIRS = DATA / 'staging' / 'audit_pairs.json'

# 先不叫 agent：多数“两版不同哈希”只是写法差异，常用自动化策略几秒就能证等价。
# 每个分支以 done 结尾：simp_all 有进展但没证完时要换下一个分支，而不是带着剩余目标失败。
CHEAP_EQUIV = '''by
  first
  | exact Iff.rfl
  | (constructor <;> intro h <;> intros <;> simp_all <;> done)
  | (constructor <;> intro h <;> intros <;> grind <;> done)
  | (constructor <;> intro h <;> intros <;> aesop <;> done)
  | (constructor <;> intro h <;> intros <;> simp_all [and_comm, and_left_comm, or_comm, mul_comm, add_comm, ne_comm] <;> done)
  | (constructor <;> intro h <;> intros <;> (try simp_all) <;> grind <;> done)'''


def _pairs():
    return json.loads(PAIRS.read_text(encoding='utf-8')) if PAIRS.exists() else {}


def _compare(original, twin):
    """两版命题的结构哈希：相同 → same；都有效但不同 → pending（要判等价）；有一版算不出 → *_invalid。

    别的进程正在重建库时 Mathlib2 的 .olean 会短暂消失，命题会被误判为无效；所以先不持锁算一次，
    算不出再持入库锁重算一次（锁内库是完整的）。"""
    from .library import locked
    from .verify import statement_hashes
    hashes = statement_hashes([original, twin])
    if None in hashes:
        with locked():
            hashes = statement_hashes([original, twin])
    if None in hashes:
        return 'twin_invalid' if hashes[0] else 'original_invalid'
    return 'same' if hashes[0] == hashes[1] else 'pending'


class PaperAudit(Scheduler):
    """在调度器上加三种工作项。工作项放在一个共享队列里，前一步完成后把下一步放进去。"""

    def run_audit(self, papers, propose=True, parts=1, focus=None):
        """focus: {论文: [{label, quote, hint}]}，只形式化这些条目（Lean 核实队列）；这时 parts 不起作用。"""
        self.propose = propose
        self.focus = focus or {}
        self.parts = 1 if self.focus else max(1, parts)
        self.parts_left = {}
        self.queue = [('formalise', p) for p in papers]
        self.busy = 0
        self.file_lock = __import__('threading').Lock()
        return self._run_threads(self._audit_worker, ())

    # ---- 队列 ----
    def _take(self):
        while True:
            with self.lock:
                if self.stop_reason:
                    return None
                if self.queue:
                    self.busy += 1
                    return self.queue.pop(0)
                if not self.busy:
                    self.stop_reason = '所有论文都已处理完'
                    return None
            time.sleep(5)

    def _push(self, *items):
        with self.lock:
            self.queue.extend(items)

    def _audit_worker(self, index):
        agent = f'{self.run}-w{index}'
        (self.scratch / agent).mkdir(parents=True, exist_ok=True)
        while True:
            item = self._take()
            if item is None:
                return
            try:
                if self._may_start():
                    getattr(self, '_' + item[0])(agent, *item[1:])
                    self._release_memory_slot()  # 做完了：它的内存要么已经释放、要么已经算进空闲读数，退回预留
            finally:
                with self.lock:
                    self.busy -= 1

    def _wl(self, paper):
        return lead_worklist(paper) if paper in getattr(self, 'focus', {}) else PAPERS / f'{paper}.json'

    def _prefix(self, paper):
        return lead_prefix(paper) if paper in getattr(self, 'focus', {}) else prefix_for(paper)

    # ---- 三种工作项 ----
    def _formalise(self, agent, paper):
        text = TEXTS / f'{paper}.txt'
        worklist = self._wl(paper)
        began = time.time()
        if not worklist.exists() and getattr(self, 'parts', 1) > 1:
            # 分段并行：每段一个 agent，各写一份部分清单，最后一段做完时合并
            ranges = split_lines(text.read_text(encoding='utf-8'), self.parts)
            with self.lock:
                self.parts_left[paper] = len(ranges)
            self._push(*[('formalise_part', paper, i, a, b, len(ranges)) for i, (a, b) in enumerate(ranges)])
            return
        if not worklist.exists():
            prompt = FORMALISE_PROMPT.format(root=ROOT, agent=agent, text=text, paper=paper, worklist=worklist,
                                             prefix=self._prefix(paper), forge=FORGE, scratch=self.scratch / agent)
            if paper in self.focus:
                prompt += FOCUS_NOTE.format(claims='\n'.join(f'- {c["label"]}: {c.get("quote") or "(see the paper)"}'
                                                              for c in self.focus[paper]))
            code, message, used, slow = self._invoke(prompt, agent)
        else:
            code, message, used, slow = 0, 'worklist already exists', 0, False
        self._after_worklist(agent, paper, code, message, used, slow, began)

    def _formalise_part(self, agent, paper, index, first, last, total):
        part = PAPERS / f'{paper}.part{index}.json'
        began = time.time()
        if read_part(paper, index) is None:
            if part.exists():  # 上次写坏的段：留一份证据再重做
                part.replace(part.with_suffix('.invalid.json'))
            prompt = FORMALISE_PROMPT.format(root=ROOT, agent=agent, text=TEXTS / f'{paper}.txt', paper=paper, worklist=part,
                                             prefix=f'{prefix_for(paper)}', forge=FORGE, scratch=self.scratch / agent)
            prompt += PART_NOTE.format(first=first, last=last, index=index, total=total,
                                       prefix=prefix_for(paper))
            code, message, used, slow = self._invoke(prompt, agent)
        else:
            code, message, used, slow = 0, 'part already exists', 0, False
        n = 0
        try:
            n = len(json.loads(part.read_text(encoding='utf-8')).get('statements', [])) if part.exists() else 0
        except json.JSONDecodeError:
            pass
        self._record(dict(mode='audit-formalise-part', task=f'{paper}#{index}', worker=agent, outcome=f'{n} statements',
                          progress=bool(n), seconds=round(time.time() - began), tokens=used, exit=code, timed_out=slow,
                          message=message[-500:]))
        with self.lock:
            self.parts_left[paper] -= 1
            done = self.parts_left[paper] == 0
        if not done:
            return
        missing = merge_parts(paper, total)
        if missing:  # 有段缺失或不是合法 JSON：不合并、不删任何部分文件，重跑时补
            self._record(dict(mode='audit-formalise', task=paper, worker=agent, outcome=f'parts missing or invalid: {missing}',
                              progress=False, seconds=0, tokens=0, exit=0, timed_out=False, message='not merged'))
            return
        self._after_worklist(agent, paper, 0, 'merged parts', 0, False, time.time())

    def _after_worklist(self, agent, paper, code, message, used, slow, began):
        worklist = self._wl(paper)
        statements = []
        if worklist.exists():
            try:
                statements = [s for s in json.loads(worklist.read_text(encoding='utf-8')).get('statements', [])
                              if s.get('name', '').startswith(self._prefix(paper)) and s.get('lean')]
            except json.JSONDecodeError:
                message = 'worklist is not valid JSON'
        self._record(dict(mode='audit-formalise', task=paper, worker=agent, outcome=f'{len(statements)} statements',
                          progress=bool(statements), seconds=round(time.time() - began), tokens=used, exit=code,
                          timed_out=slow, message=message[-500:]))
        # 重跑同一批论文时从断点继续：没有第二版的补第二版；哈希没算出来的重算；还没判等价的去判等价
        for s in statements:
            fidelity = s.get('fidelity') or {}
            if not fidelity.get('twin'):
                self._push(('twin', paper, s['name']))
            elif fidelity.get('verdict') in ('original_invalid', 'twin_invalid'):
                self._push(('rehash', paper, s['name']))
            elif fidelity.get('verdict') == 'pending' or (fidelity.get('verdict') == 'unknown' and fidelity.get('equiv_attempts', 1) < 2):
                # 判不出等价的再给一次机会（第一次可能赶上服务中断）；两次都判不出才留给人
                self._push(('equiv', paper, s['name']))
            elif paper in self.focus and fidelity.get('verdict') in ('same', 'equivalent'):
                if not fidelity.get('queued'):
                    self._accept(paper, s['name'])
                elif not fidelity.get('review') and both_disproved(s['name']):
                    self._push(('review', paper, s['name']))

    def _statement(self, paper, name):
        data = json.loads(self._wl(paper).read_text(encoding='utf-8'))
        return data, next(s for s in data['statements'] if s['name'] == name)

    def _update(self, paper, name, **fields):
        with self.file_lock:
            path = self._wl(paper)
            data = json.loads(path.read_text(encoding='utf-8'))
            for s in data['statements']:
                if s['name'] == name:
                    s.setdefault('fidelity', {}).update(fields)
            path.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding='utf-8')

    def _twin(self, agent, paper, name):
        data, item = self._statement(paper, name)
        out = self.scratch / agent / f'{name}.twin.txt'
        out.unlink(missing_ok=True)
        assumptions = self.scratch / agent / f'{name}.assumptions.txt'
        assumptions.unlink(missing_ok=True)
        defs = '\n'.join(f'- {d["name"]}: {d.get("notes", "")}' for d in data.get('definitions', [])) or '(none)'
        prompt = TWIN_PROMPT.format(root=ROOT, agent=agent, text=TEXTS / f'{paper}.txt', label=item.get('label', ''),
                                    original=item.get('original', ''), definitions=defs, forge=FORGE, out=out,
                                    assumptions=assumptions)
        began = time.time()
        code, message, used, slow = self._invoke(prompt, agent, effort='high')
        twin = out.read_text(encoding='utf-8').strip() if out.exists() else ''
        verdict = _compare(item['lean'], twin) if twin else 'no_twin'
        listed = assumptions.read_text(encoding='utf-8').strip() if assumptions.exists() else ''
        self._update(paper, name, twin=twin, twin_by=agent, verdict=verdict,
                     twin_assumptions=[l.strip('- ').strip() for l in listed.splitlines() if l.strip()])
        self._record(dict(mode='audit-twin', task=name, worker=agent, outcome=verdict, progress=bool(twin),
                          seconds=round(time.time() - began), tokens=used, exit=code, timed_out=slow, message=message[-500:]))
        self._after_compare(paper, name, verdict)

    def _rehash(self, agent, paper, name):
        _, item = self._statement(paper, name)
        verdict = _compare(item['lean'], item['fidelity']['twin'])
        self._update(paper, name, verdict=verdict)
        self._after_compare(paper, name, verdict)

    def _after_compare(self, paper, name, verdict):
        if verdict == 'same':
            self._accept(paper, name)
        elif verdict == 'pending':
            self._push(('equiv', paper, name))

    def _equiv(self, agent, paper, name):
        _, item = self._statement(paper, name)
        a, b = item['lean'], item['fidelity']['twin']
        eq = f'{name}_eqv'
        with self.file_lock:
            pairs = _pairs()
            pairs[eq] = dict(a=a, b=b)
            PAIRS.parent.mkdir(parents=True, exist_ok=True)
            PAIRS.write_text(json.dumps(pairs, ensure_ascii=False, indent=1), encoding='utf-8')
        proof = self.scratch / agent / f'{eq}.lean'
        proof.unlink(missing_ok=True)
        task = equiv_task(eq, a, b)
        began = time.time()
        cheap = f"theorem {eq} : {task['statement'][2:]} := {CHEAP_EQUIV}"
        from .verify import check_submission
        # 直接查一次、不持库锁重查：这一步多半不通过，持锁重查会让每对命题都在入库锁后面排队
        if not self.dry_run and check_submission(task, cheap)['ok']:
            self._update(paper, name, verdict='equivalent', equivalence_proof=cheap, note='tactic-only')
            self._record(dict(mode='audit-equiv', task=name, worker=agent, outcome='equivalent', progress=True,
                              seconds=round(time.time() - began), tokens=0, exit=0, timed_out=False, message='tactic-only'))
            self._accept(paper, name)
            return
        prompt = EQUIV_PROMPT.format(root=ROOT, agent=agent, a=a, b=b, proof=proof, name=eq,
                                     closed=task['statement'][2:], forge=FORGE)
        if (item.get('fidelity') or {}).get('verdict') == 'unknown':
            # 第二次尝试：agent 命令可以据此换一个模型（两家模型擅长的难题不同）
            prompt += SECOND_EQUIV_NOTE
        code, message, used, slow = self._invoke(prompt, agent)
        verdict, reason = 'unknown', message[-300:]
        if proof.exists():
            result = _checked(task, proof.read_text(encoding='utf-8'))
            if result['ok']:
                verdict = 'different' if result['kind'] == 'disproved' else 'equivalent'
            reason = result['reason']
        attempts = (item.get('fidelity') or {}).get('equiv_attempts', 1 if item.get('fidelity', {}).get('verdict') == 'unknown' else 0) + 1
        self._update(paper, name, verdict=verdict, equiv_attempts=attempts, equivalence_proof=proof.read_text(encoding='utf-8') if verdict != 'unknown' else '',
                     note=reason[:500])
        self._record(dict(mode='audit-equiv', task=name, worker=agent, outcome=verdict, progress=verdict != 'unknown',
                          seconds=round(time.time() - began), tokens=used, exit=code, timed_out=slow, message=message[-500:]))
        if verdict == 'equivalent':
            self._accept(paper, name)

    def _accept(self, paper, name):
        """两版一致：把第一版提交到任务队列，之后由清队列的 agent 证明或证伪。
        Lean 核实队列的条目两版都进队列：只有两版各自被内核证伪，才算 Lean 确认（AUDIT_STANDARD L2）。"""
        if not self.propose or tasks.load(name)[0]:
            return
        data, item = self._statement(paper, name)
        source = data.get('url', paper)
        if paper not in self.focus:
            self._update(paper, name, queued=queue_statement(name, item, source, self.run).get('status'))
            return
        hint = next((c.get('hint') for c in self.focus[paper] if c['label'] == item.get('label')), '')
        first = queue_statement(name, item, source, self.run, hint=hint).get('status')
        twin = dict(item, lean=item['fidelity']['twin'])
        second = queue_statement(f'{name}_tw', twin, source, self.run, hint=hint).get('status')
        self._update(paper, name, queued=first, twin_queued=second)

    def _review(self, agent, paper, name):
        """两版都被证伪后，复核反例是否落在论文本意之内（排除形式化错误，AUDIT_STANDARD L2 第 5 项）。"""
        _, item = self._statement(paper, name)
        out = self.scratch / agent / f'{name}.review.json'
        script = self.scratch / agent / f'{name}.recompute.py'
        out.unlink(missing_ok=True)
        script.unlink(missing_ok=True)
        fid = item.get('fidelity') or {}
        listed = (item.get('implicit_assumptions') or []) + (fid.get('twin_assumptions') or [])
        prompt = REVIEW_PROMPT.format(root=ROOT, agent=agent, text=TEXTS / f'{paper}.txt', label=item.get('label', ''),
                                      original=item.get('original', ''), name=name, a=item['lean'], b=fid.get('twin', ''),
                                      assumptions='; '.join(listed) or '(none)', forge=FORGE, out=out, script=script)
        began = time.time()
        code, message, used, slow = self._invoke(prompt, agent)
        review = {}
        try:
            review = json.loads(out.read_text(encoding='utf-8')) if out.exists() else {}
        except json.JSONDecodeError:
            pass
        if review.get('verdict') not in ('genuine', 'formalisation_gap', 'misprint', 'unsure'):
            review = {}
        if review:
            review.update(recompute(script), by=agent, at=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
            self._update(paper, name, review=review)
        self._record(dict(mode='audit-review', task=name, worker=agent, outcome=review.get('verdict', 'no verdict'),
                          progress=bool(review), seconds=round(time.time() - began), tokens=used, exit=code,
                          timed_out=slow, message=message[-500:]))


def recompute(script):
    """由我们自己重跑复核 agent 写的 Python 重算脚本（不信 agent 的自述）：退出码 0 才算重算出反例。"""
    import subprocess
    import sys
    if not script.exists():
        return dict(recomputed=False, recompute_output='没有重算脚本')
    try:
        run = subprocess.run([sys.executable, '-I', str(script)], capture_output=True, text=True, timeout=600,
                             cwd=script.parent)
    except subprocess.TimeoutExpired:
        return dict(recomputed=False, recompute_output='重算超时（600 秒）', recompute_script=script.read_text(encoding='utf-8'))
    return dict(recomputed=run.returncode == 0, recompute_output=(run.stdout + run.stderr)[-1500:],
                recompute_script=script.read_text(encoding='utf-8'))


def both_disproved(name):
    """两版（name 与 name_tw）都已被内核证伪入库。"""
    from .library import entries
    kinds = {e['name']: e.get('kind') for e in entries() if e.get('name') in (name, f'{name}_tw')}
    return kinds.get(name) == 'disproved' and kinds.get(f'{name}_tw') == 'disproved'


def queue_statement(name, item, source, run, hint=''):
    """把一条命题放进任务队列。类型检查没过时持入库锁再试一次：别的进程正在重建库时 Mathlib2 的 .olean 会短暂消失，
    已判等价的命题会被误判为无效、永远进不了队列（2026-12-07 一晚丢了 51 条）。
    hint：参与者报告的反例，只作提示给证明者看；是否成立由内核判定。"""
    informal = item.get('label', '')
    if hint:
        informal += f'. Participants reported a possible counterexample (unverified, may be wrong): {hint[:600]}'

    def go():
        return tasks.propose(name, item['lean'], informal=informal, origin='paper', source=source,
                             proposed_by=run, original=item.get('original', ''))
    result = go()
    if result.get('status') in ('invalid', 'busy') and result.get('reason') != '名称已被占用，换一个':
        from .library import locked
        with locked():
            result = go()
    return result


# ---- 取论文 ----
class _Text(__import__('html.parser').parser.HTMLParser):
    """把 arXiv 的 HTML 版论文转成纯文本：公式取 LaTeX 原文（alttext），跳过脚本、样式、导航。"""
    SKIP = {'script', 'style', 'nav', 'header', 'footer'}

    def __init__(self):
        super().__init__()
        self.parts, self.skip = [], 0

    def handle_starttag(self, tag, attrs):
        if tag in self.SKIP:
            self.skip += 1
        elif tag == 'math' and not self.skip:
            alt = dict(attrs).get('alttext')
            if alt:
                self.parts.append(f' ${alt}$ ')
            self.skip += 1
        elif tag in ('p', 'div', 'h1', 'h2', 'h3', 'h4', 'li', 'tr', 'br'):
            self.parts.append('\n')

    def handle_endtag(self, tag):
        if tag in self.SKIP or tag == 'math':
            self.skip = max(0, self.skip - 1)

    def handle_data(self, data):
        if not self.skip:
            self.parts.append(data)


def html_to_text(html):
    parser = _Text()
    parser.feed(html)
    text = ''.join(parser.parts)
    return re.sub(r'\n\s*\n+', '\n\n', re.sub(r'[ \t]+', ' ', text)).strip()


def fetch(paper):
    """下载 arXiv 的 HTML 版全文并转成纯文本，存到 forge/data/staging/papers/<编号>.txt。没有 HTML 版的返回 None。"""
    import urllib.request
    if not re.fullmatch(r'\d{4}\.\d{4,5}(v\d+)?', paper):
        raise ValueError(f'不是 arXiv 编号：{paper}')
    out = TEXTS / f'{paper}.txt'
    if out.exists():
        return out
    request = urllib.request.Request(f'https://arxiv.org/html/{paper}', headers={'User-Agent': 'forge-paper-audit/0.1'})
    try:
        with urllib.request.urlopen(request, timeout=60) as response:
            html = response.read(20_000_000).decode('utf-8', errors='replace')
    except Exception:  # noqa: BLE001 - 没有 HTML 版或网络错误：跳过这篇
        return None
    text = html_to_text(html)
    if len(text) < 2000:
        return None
    TEXTS.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding='utf-8')
    return out


def summary(paper):
    """一篇论文的体检结果：每条命题的忠实度判定和队列状态。"""
    data = json.loads((PAPERS / f'{paper}.json').read_text(encoding='utf-8'))
    rows = []
    for s in data.get('statements', []):
        state, task = tasks.load(s['name']) if s.get('name') else (None, {})
        rows.append(dict(name=s.get('name'), label=s.get('label'), fidelity=s.get('fidelity', {}).get('verdict', 'not_checked'),
                         status=(task or {}).get('status') or state))
    tally = {}
    for r in rows:
        tally[r['fidelity']] = tally.get(r['fidelity'], 0) + 1
    return dict(paper=paper, title=data.get('title'), statements=len(rows), fidelity=tally, rows=rows)
