"""A clean, task-specific copy of the Goldbach desk for agent tool calls."""
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Optional

from .leanrun import PROJECT, find_lake, run_source
from . import verify

REFERENCE_PROOFS = Path('research/reference-proofs')
TRIVIA = re.compile(r'\s+|--[^\n]*|/-')
HEADER_WORD = re.compile(r'(module|prelude|public|meta|import|all)\b')
COMMENT_MARKER = re.compile(r'/-|-/')
IDENT = r"(?:[^\W\d][\w']*|«[^»]+»)"
MODULE_NAME = re.compile(rf'{IDENT}(?:\.{IDENT})*')
COMMENT = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"')
DECLARATION = re.compile(r'^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+(\S+?)(?=\s|:|\()', re.M)
PROOF_START = re.compile(r':=\s*by\b')
LEAK_THRESHOLD = 0.30


def _without_comments(source):
    parts, end = [], 0
    while marker := COMMENT.search(source, end):
        parts.append(source[end:marker.start()])
        end = marker.end()
        if marker[0] == '/-':
            depth = 1
            while depth and (closing := COMMENT_MARKER.search(source, end)):
                end = closing.end()
                depth += 1 if closing[0] == '/-' else -1
            if depth:
                end = len(source)
            parts.append(' ' + '\n' * source.count('\n', marker.start(), end))
        elif marker[0].startswith('"'):
            parts.append(marker[0])
    parts.append(source[end:])
    return ''.join(parts)


def significant_lines(source):
    """Significant lines after comments, spacing and short standalone tactics are removed."""
    return (line for raw in source.splitlines() if len(line := ' '.join(raw.split())) > 8)


def proof_texts(source, name):
    """The named proof and the proof-bearing portion of a file with supporting declarations."""
    declarations = list(DECLARATION.finditer(source))
    for index, decl in enumerate(declarations):
        end = declarations[index + 1].start() if index + 1 < len(declarations) else len(source)
        proof = PROOF_START.search(source, decl.end(), end)
        if not proof:
            continue
        yield source[proof.end():]
        break
    for index, decl in enumerate(declarations):
        if decl[1] not in (name, name.rsplit('.', 1)[-1]):
            continue
        end = declarations[index + 1].start() if index + 1 < len(declarations) else len(source)
        proof = PROOF_START.search(source, decl.end(), end)
        if not proof:
            proof = re.compile(':=').search(source, decl.end(), end)
        if proof:
            yield source[proof.end():end]
        break


def _skip_trivia(source, start):
    while match := TRIVIA.match(source, start):
        start = match.end()
        if match[0] == '/-':
            depth = 1
            while depth:
                marker = COMMENT_MARKER.search(source, start)
                if not marker:
                    return len(source)
                start = marker.end()
                depth += 1 if marker[0] == '/-' else -1
    return start


def _imports(source):
    start = _skip_trivia(source, 0)
    while word := HEADER_WORD.match(source, start):
        start = _skip_trivia(source, word.end())
        if word[0] == 'import':
            modifier = HEADER_WORD.match(source, start)
            if modifier and modifier[0] == 'all':
                start = _skip_trivia(source, modifier.end())
            name = MODULE_NAME.match(source, start)
            if not name:
                break
            yield name[0]
            start = _skip_trivia(source, name.end())


@lru_cache(maxsize=4)
def _tracked_sources(project):
    root = project.parent
    tracked = subprocess.check_output(['git', 'ls-files', '-z'], cwd=root).decode('utf-8')
    files, importers = [], defaultdict(set)
    for entry in filter(None, tracked.split('\0')):
        path = Path(entry)
        source = root / path
        if REFERENCE_PROOFS in path.parents or not source.is_file() or source.is_symlink():
            continue
        files.append(path)
        if path.suffix == '.lean':
            for module in _imports(source.read_text(encoding='utf-8')):
                importers[module].add(path)
    return files, importers


def _module(project, relative):
    if relative.parts[0] == project.name:
        relative = Path(*relative.parts[1:])
    return '.'.join(relative.with_suffix('').parts)


def _importers_of(project, seeds, importers, modules=()):
    removed = set(seeds)
    pending = [*modules, *(_module(project, path) for path in seeds)]
    while pending:
        for dependent in importers.get(pending.pop(), ()):
            if dependent not in removed:
                removed.add(dependent)
                pending.append(_module(project, dependent))
    return removed


@lru_cache(maxsize=4)
def _local_imports(project):
    _, importers = _tracked_sources(project)
    imports = defaultdict(set)
    for module, files in importers.items():
        for path in files:
            imports[path].add(module)
    return imports


def _import_closure(project, required):
    dependencies = _local_imports(project)
    seen, pending = set(), list(required)
    while pending:
        module = pending.pop()
        path = Path(project.name, *module.split('.')).with_suffix('.lean')
        if path not in seen:
            seen.add(path)
            pending.extend(dependencies.get(path, ()))
    return seen


@lru_cache(maxsize=2)
def _line_index(project):
    files, _ = _tracked_sources(project)
    index = defaultdict(set)
    for path in files:
        raw = (project.parent / path).read_bytes()
        if b'\0' in raw:
            continue
        text = _without_comments(raw.decode('utf-8', errors='replace'))
        for line in set(significant_lines(text)):
            index[line].add(path)
    return index


@dataclass(frozen=True)
class TaskFilter:
    removed: frozenset
    leak_removed: frozenset
    leaks: tuple
    blocked: tuple
    with_reference: bool
    proof_lines: int
    max_overlap: float


@lru_cache(maxsize=4096)
def _task_filter(project, target, module, imports):
    _, importers = _tracked_sources(project)
    removed = _importers_of(project, (target,), importers, (module,))
    required = _import_closure(project, imports)
    source = project.parent / target
    overlaps, max_lines = {}, 0
    if source.is_file():
        for text in proof_texts(_without_comments(source.read_text(encoding='utf-8')), module):
            lines = set(significant_lines(text))
            if not lines:
                continue
            max_lines = max(max_lines, len(lines))
            index = _line_index(project)
            counts = Counter(path for line in lines for path in index.get(line, ()) if path not in removed)
            for path, shared in counts.items():
                overlap = shared / len(lines)
                if overlap > overlaps.get(path, (0, 0, 0))[0]:
                    overlaps[path] = (overlap, shared, len(lines))
    leaks = tuple((path, *numbers) for path, numbers in sorted(overlaps.items())
                  if numbers[0] >= LEAK_THRESHOLD)
    leak_removed = _importers_of(project, [path for path, *_ in leaks], importers) - removed
    removed.update(leak_removed)
    blocked = tuple(sorted(removed & required))
    return TaskFilter(frozenset(removed), frozenset(leak_removed), leaks, blocked, source.is_file(), max_lines,
                      max((numbers[0] for numbers in overlaps.values()), default=0))


def _task_paths(item):
    project, target = Path(item['lean_project']), Path(item['task_file'])
    if not target.parts or target.parts[0] != project.name or '..' in target.parts:
        raise ValueError(f'Invalid Goldbach proof path: {target}')
    return project, target


def task_filter(item):
    project, target = _task_paths(item)
    return _task_filter(project, target, item['task_module'], tuple(item.get('imports', ())))


def reference_file(item):
    project, target = _task_paths(item)
    return project.parent / target


def check_reference(item, expected_hash):
    project, target = _task_paths(item)
    origin = item['task_module']
    if not (project.parent / target).is_file() or _module(project, target) != origin:
        raise ValueError(f'Missing or mismatched frozen proof path for {item["name"]}')
    build_imports(project, [origin], capture=True)
    return verify.check_reference(item, origin, expected_hash)


def eligibility(items):
    rows = []
    for item in items:
        report = task_filter(item)
        rows.append(dict(task=item.get('task_id', item['name']), name=item['name'], eligible=not report.blocked,
                         with_reference=report.with_reference, proof_lines=report.proof_lines,
                         max_overlap=report.max_overlap, blocked_imports=list(map(str, report.blocked)),
                         removed_files=len(report.removed),
                         leaks=[dict(file=str(path), overlap=overlap, shared=shared, proof_lines=total)
                                for path, overlap, shared, total in report.leaks]))
    return dict(tasks=len(rows), with_reference=sum(r['with_reference'] for r in rows),
                scanned=sum(bool(r['proof_lines']) for r in rows), eligible=sum(r['eligible'] for r in rows),
                ineligible=sum(not r['eligible'] for r in rows),
                eligible_with_reference=sum(r['eligible'] and r['with_reference'] for r in rows),
                overlap_ge_30=sum(r['max_overlap'] >= LEAK_THRESHOLD for r in rows),
                overlap_ge_80=sum(r['max_overlap'] >= .8 for r in rows), rows=rows)


@dataclass(frozen=True)
class Workspace:
    project: Path
    packages: Optional[Path] = None
    sysroot: Optional[Path] = None
    developer: Optional[Path] = None

    def sandbox_options(self, writable):
        paths = {
            ':minimal': 'read',
            str(self.project.parent.resolve()): 'read',
            str(self.packages): 'read',
            str(self.sysroot): 'read',
            str(writable.resolve()): 'write',
        }
        if self.developer:
            paths[str(self.developer)] = 'read'
        table = ','.join(f'{json.dumps(path)}={json.dumps(mode)}' for path, mode in paths.items())
        return ['-c', f'permissions.forge-bench.filesystem={{{table}}}',
                '-c', 'permissions.forge-bench.network.enabled=false']

    def tool_environment(self):
        paths = [str(self.sysroot / 'bin')]
        if self.developer:
            paths.append(str(self.developer / 'usr/bin'))
        return dict(PATH=os.pathsep.join([*paths, os.defpath, '/usr/sbin', '/sbin']),
                    GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM='1')


def prepare(item, destination):
    project = Path(item['lean_project'])
    report = task_filter(item)
    if report.blocked:
        raise ValueError(f'Goldbach task {item["name"]} is ineligible: allowed imports include removed files '
                         + ', '.join(map(str, report.blocked)))
    files, _ = _tracked_sources(project)
    copy_project = destination / project.name
    imports = ['Mathlib', *item.get('imports', [])]
    if any(not verify.MODULE.fullmatch(module) for module in imports):
        raise ValueError('Invalid Goldbach import')
    packages = (project / '.lake/packages').resolve(strict=True)
    for relative in files:
        if relative in report.removed:
            continue
        path = destination / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(project.parent / relative, path)
    # Use the pinned dependency cache read-only in the sandbox. Project oleans are built from the filtered sources.
    (copy_project / '.lake').mkdir()
    (copy_project / '.lake/packages').symlink_to(packages, target_is_directory=True)
    build_imports(copy_project, imports)
    lake = find_lake()
    sysroot = subprocess.check_output([lake, 'env', 'lean', '--print-prefix'], cwd=copy_project,
                                      timeout=60, text=True).strip()
    check = run_source(''.join(f'import {module}\n' for module in imports), project=copy_project)
    if check.returncode != 0 or check.errors():
        raise RuntimeError(f'Goldbach imports failed for {item["name"]}: {check.raw[-1200:]}')
    developer = None
    if sys.platform == 'darwin':
        developer = Path(subprocess.check_output(['/usr/bin/xcode-select', '-p'],
                                                 timeout=10, text=True).strip()).resolve(strict=True)
    return Workspace(copy_project, packages, Path(sysroot).resolve(strict=True), developer)


def build_imports(project, imports, capture=False):
    """Build local modules against the project's already populated package cache."""
    for module in imports:
        if not verify.MODULE.fullmatch(module):
            raise ValueError(f'Invalid Goldbach import: {module!r}')
        if (project / Path(*module.split('.')).with_suffix('.lean')).is_file():
            cmd = [find_lake(), 'build', module]
            try:
                subprocess.run(cmd, cwd=project, check=True, timeout=900, capture_output=capture, text=capture)
            except subprocess.CalledProcessError as error:
                detail = (error.stderr or error.stdout or '')[-1600:]
                raise RuntimeError(f'Could not build Goldbach import {module}: {detail}') from error


def local_check(item, file, *, blind):
    modules = ' '.join(f'`import {module}`' for module in ['Mathlib', *item.get('imports', [])])
    opens = f' and `open {item["opens"]}`' if item.get('opens') else ''
    defs = ', then the fixed definitions shown above,' if item.get('preamble') else ''
    check = (f'To test, prepend {modules}, `set_option autoImplicit false`, '
             f'`set_option relaxedAutoImplicit false`{opens}{defs} on separate lines to a temporary copy of {file} in its folder, '
             'then run `lake env lean <temporary file>` from the current Lean project. '
             'Submit only the original theorem and helper declarations.')
    check += '\n' + DESK_RULES
    if not blind:
        check += f'\nYou can consult the full Goldbach checkout, the Mathlib2 sources at {PROJECT / "Mathlib2"}, and the web.'
    return check


# The desk's submission guard (tools/goldbach.py local_check_proof), in words. It scans code AND comments, and `lake env lean`
# does not run it, so agents of both arms get the same list up front instead of learning it from rejected files.
DESK_RULES = '''The desk's submission guard then rejects the file (it scans code and comments alike) if it:
- is over 2 MiB, or has imports other than the leading `import` lines above, or the word `import` later on;
- contains sorry, admit, axiom, opaque, unsafe, partial, native_decide or any `native`, bv_decide, polyrith, set_option
  (except `set_option maxHeartbeats N in` and the other limit options), any attribute (`@[...]`, `attribute`), notation,
  infix/prefix/postfix, macro, syntax, elab, any `#command`, string literals (the `"` character), `«»`, `_root_`, or the
  words Lean, Meta, Elab, IO, System, Lake, FS, Process as whole words (also in comments);
- has any line whose first token starts with `add_` (write `(add_le_add h1 h2)` inside a term, or `exact add_le_add ...`).
Helper lemmas, `private` lemmas, helper `def`s and instances may precede the main theorem.'''


# Used only when a desk checkout has no tools/goldbach.py (synthetic test desks): forge's words minus the declaration
# forms the desk allows. Anything that would smuggle in sorry or an axiom is caught by the kernel axiom check anyway.
DESK_ALLOWED_WORDS = {'def', 'abbrev', 'instance', 'private', 'protected', 'noncomputable', 'namespace', 'section', 'end',
                      'structure', 'inductive', 'class', 'local', 'variable', 'universe', 'mutual', 'deriving', 'import',
                      'set_option', 'attribute', 'include', 'omit', 'export'}


def _fallback_guard(lean_bytes, gap, repo_root):
    from .statement import FORBIDDEN, strip_comments
    clean = strip_comments(lean_bytes.decode('utf-8'))
    for word in FORBIDDEN:
        if word not in DESK_ALLOWED_WORDS and re.search(r"(?<![\w.'])" + re.escape(word) + r"(?![\w'])", clean):
            raise SystemExit(f'REFUSED: "{word}" is not allowed in a proof file.')
    if len(lean_bytes) > 2 * 1024 * 1024:
        raise SystemExit('REFUSED: the proof file exceeds 2 MiB.')


@lru_cache(maxsize=4)
def _desk_guard(repo):
    """The desk's own submission guard (tools/goldbach.py local_check_proof), loaded from the desk checkout.
    FORGE_DESK_GUARD may name a newer tools/goldbach.py (the desk tightens its guard more often than the Lean pin moves)."""
    import importlib.util
    path = Path(os.environ.get('FORGE_DESK_GUARD') or Path(repo) / 'tools' / 'goldbach.py')
    if not path.is_file():
        return _fallback_guard
    spec = importlib.util.spec_from_file_location('_goldbach_desk_tools', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.local_check_proof


DESK_IMPORT = re.compile(r'\s*import\s+(\S+)[ \t]*(?:\n|$)')


def desk_submission(task, body, disproof=False):
    """Check a desk-task submission by the desk's rules instead of forge's library format.

    The desk accepts helper `def`s, `private` lemmas, instances and files up to 2 MiB; forge's library format does not,
    and holding agents to it measured formatting rather than mathematics. Leading import lines may name Mathlib or the
    task's own imports (the checker imports those anyway) and are dropped. Returns (body without imports, [main])."""
    from .statement import StatementError, strip_comments
    repo = Path(task['lean_project']).parent
    gap = dict(imports=list(task.get('imports') or ()), module=task.get('task_module'))
    try:
        _desk_guard(str(repo))(body.encode('utf-8'), gap, repo)
    except SystemExit as exc:
        raise StatementError(str(exc).removeprefix('REFUSED: ')) from None
    allowed = set(gap['imports'])
    while match := DESK_IMPORT.match(body):
        module = match[1]
        if not (module == 'Mathlib' or module.startswith('Mathlib.') or module in allowed):
            raise StatementError(f'import {module}: only Mathlib and the task imports {sorted(allowed)} are available')
        body = body[match.end():]
    main = task['name'] + ('_disproof' if disproof else '')
    if main not in DECLARATION.findall(strip_comments(body)):
        raise StatementError(f'no top-level `theorem {main}` (keep the main theorem outside any namespace)')
    return body, [main]
