"""A clean, task-specific copy of the Goldbach desk for agent tool calls."""
import json
import os
import re
import shutil
import subprocess
import sys
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Optional

from .leanrun import find_lake, run_source
from .verify import MODULE

REFERENCE_PROOFS = Path('research/reference-proofs')
TRIVIA = re.compile(r'\s+|--[^\n]*|/-')
HEADER_WORD = re.compile(r'(module|prelude|public|meta|import|all)\b')
COMMENT_MARKER = re.compile(r'/-|-/')
IDENT = r"(?:[^\W\d][\w']*|«[^»]+»)"
MODULE_NAME = re.compile(rf'{IDENT}(?:\.{IDENT})*')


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


def _filtered_files(item):
    project = Path(item['lean_project'])
    target = Path(item['task_file'])
    files, importers = _tracked_sources(project)
    removed, pending = {target}, [item['task_module'], _module(project, target)]
    while pending:
        for dependent in importers.get(pending.pop(), ()):
            if dependent not in removed:
                removed.add(dependent)
                pending.append(_module(project, dependent))
    return project, [path for path in files if path not in removed], removed


@dataclass(frozen=True)
class Workspace:
    project: Path
    packages: Path
    sysroot: Path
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
    project, files, removed = _filtered_files(item)
    copy_project = destination / project.name
    imports = ['Mathlib', *item.get('imports', [])]
    forbidden = {_module(project, path) for path in removed} | {item['task_module']}
    if forbidden.intersection(imports):
        raise ValueError(f'Goldbach task {item["name"]} imports its removed proof or an importer')
    if any(not MODULE.fullmatch(module) for module in imports):
        raise ValueError('Invalid Goldbach import')
    packages = (project / '.lake/packages').resolve(strict=True)
    for relative in files:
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
        if not MODULE.fullmatch(module):
            raise ValueError(f'Invalid Goldbach import: {module!r}')
        if (project / Path(*module.split('.')).with_suffix('.lean')).is_file():
            cmd = [find_lake(), 'build', module]
            try:
                subprocess.run(cmd, cwd=project, check=True, timeout=900, capture_output=capture, text=capture)
            except subprocess.CalledProcessError as error:
                detail = (error.stderr or error.stdout or '')[-1600:]
                raise RuntimeError(f'Could not build Goldbach import {module}: {detail}') from error


def local_check(item, file):
    modules = ' '.join(f'`import {module}`' for module in ['Mathlib', *item.get('imports', [])])
    opens = f' and `open {item["opens"]}`' if item.get('opens') else ''
    return (f'To test, prepend {modules}, `set_option autoImplicit false`, '
            f'`set_option relaxedAutoImplicit false`{opens} on separate lines to a temporary copy of {file} in its folder, '
            'then run `lake env lean <temporary file>` from the current Lean project. '
            'Submit only the original theorem and helper declarations.')
