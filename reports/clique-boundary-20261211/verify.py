"""Rebuild version-specific evidence with the repository's unchanged Forge checker."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import uuid

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from forge.leanrun import ALLOWED_AXIOMS, PROJECT, find_lake, run_source

OUT = Path(__file__).resolve().parent
MODULES = [f'Research.Counterexamples20261211.{m}' for m in
           ['FormulationA', 'FormulationB', 'Equivalence']]


def save(path, value):
    path.write_bytes((json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode('utf8'))


def command(args):
    env = dict(os.environ, PYTHONUTF8='1')
    env['PATH'] = str(Path.home() / '.elan/bin') + os.pathsep + env.get('PATH', '')
    result = subprocess.run(args, cwd=PROJECT, env=env, capture_output=True,
                            text=True, encoding='utf8', timeout=1200)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout + result.stderr


def main():
    result_path = OUT / 'kernel-verification.json'
    save(result_path, {'ok': False, 'status': 'verification in progress'})
    report = {'scope': 'arXiv:2601.01869v1 Lemma 1 literal boundary only',
              'publisher_version_checked': False,
              'lean': command([find_lake(), 'env', 'lean', '--version']).strip(),
              'builds': [], 'axiom_allowlist': sorted(ALLOWED_AXIOMS)}
    report['mathlib_commit'] = subprocess.check_output(
        ['git', '-C', str(PROJECT / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'],
        text=True).strip()
    command([find_lake(), 'build', 'Forge'])
    names = []
    for module, namespace in zip(MODULES, ['AuditA', 'IndependentB', 'AuditEquivalence']):
        source = PROJECT / (module.replace('.', '/') + '.lean')
        target = PROJECT / '.lake/build/lib/lean' / (module.replace('.', '/') + '.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        log = command([find_lake(), 'env', 'lean', '--json', '-o', str(target), str(source)])
        messages = [json.loads(line) for line in log.splitlines() if line.startswith('{')]
        if any(m.get('severity') in ('warning', 'error') for m in messages):
            raise RuntimeError(log)
        report['builds'].append({'module': module, 'exit': 0,
                                'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest()})
        names += [namespace + '.' + n for n in
                  re.findall(r'^theorem\s+(\w+)', source.read_text(encoding='utf8'), re.M)]
        print('Compiled', module, flush=True)
    nonce = uuid.uuid4().hex
    source = '\n'.join(['import Forge', *('import ' + m for m in MODULES),
                        *(f'#forge_info "{nonce}" {name}' for name in names)]) + '\n'
    result = run_source(source, timeout=600, nonce=nonce)
    if result.returncode or result.timed_out or result.errors() or any(
            m.get('severity') == 'warning' for m in result.messages):
        raise RuntimeError(result.raw)
    infos = result.tagged('FORGE_INFO')
    by_name = {info['name']: info for info in infos}
    for name in names:
        info = by_name.get(name)
        if not info or info['kind'] != 'theorem' or set(info['axioms']) - ALLOWED_AXIOMS:
            raise RuntimeError(f'Invalid theorem or disallowed axioms: {name}: {info}')
    report.update(theorems=infos, ok=True)
    save(result_path, report)
    print(f'PASS: {len(infos)} declarations checked; only allowed axioms.')


if __name__ == '__main__':
    main()
