"""Rebuild this bounded audit and query theorem types/axioms with the existing Forge checker.

Run from any directory: python reports/local-audits-20261210/verify.py
Requires the repository's pinned Lean/Mathlib dependencies and downloaded cache.
This does not admit claims to Mathlib2 or declare a whole paper verified.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import uuid

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from forge.leanrun import ALLOWED_AXIOMS, PROJECT, find_lake, run_source

OUT = Path(__file__).resolve().parent
MODULES = [
    'Research.LocalAudits20261210.BinaryQuadratic',
    'Research.LocalAudits20261210.Gamma',
    'Research.LocalAudits20261210.ZeroForcing',
    'Research.LocalAudits20261210.TwinStatements',
]
PREFIX = 'LocalAudits20261210.'
DECLARATIONS = [
    'BinaryQuadratic.coordinateMatrix_entry',
    'BinaryQuadratic.lemma2',
    'BinaryQuadratic.lemma2_coordinates',
    'BinaryQuadratic.theorem1',
    'BinaryQuadratic.theorem2',
    'DegenerateGamma.weighted_reflection',
    'DegenerateGamma.recurrence',
    'ZeroForcing.forcing_add',
    'ZeroForcing.forcing_smul',
    'ZeroForcing.residual_add',
    'ZeroForcing.residual_smul',
    'ZeroForcing.forceStep_enforces_row',
]


def command(args):
    env = os.environ.copy()
    env['PATH'] = str(Path(find_lake()).parent) + os.pathsep + env.get('PATH', '')
    result = subprocess.run(args, cwd=PROJECT, env=env, capture_output=True,
                            text=True, encoding='utf-8', timeout=1200)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout + result.stderr


def main():
    result_path = OUT / 'kernel-verification.json'
    result_path.write_text(json.dumps({'ok': False, 'status': 'verification in progress'}) + '\n',
                           encoding='utf-8')
    report = {'scope': 'incremental bounded claims; not a whole-paper audit',
              'lean': command([find_lake(), 'env', 'lean', '--version']).strip(),
              'toolchain': (PROJECT / 'lean-toolchain').read_text().strip(),
              'builds': [], 'axiom_allowlist': sorted(ALLOWED_AXIOMS)}
    report['mathlib_commit'] = subprocess.check_output(
        ['git', '-C', str(PROJECT / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'],
        text=True).strip()
    command([find_lake(), 'build', 'Forge'])
    for module in MODULES:
        source = PROJECT / (module.replace('.', '/') + '.lean')
        target = PROJECT / '.lake/build/lib/lean' / (module.replace('.', '/') + '.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        log = command([find_lake(), 'env', 'lean', '--json', '-o', str(target), str(source)])
        messages = [json.loads(line) for line in log.splitlines() if line.startswith('{')]
        if any(m.get('severity') in ('warning', 'error') for m in messages):
            raise RuntimeError(log)
        report['builds'].append({'module': module, 'exit': 0,
                                'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest()})
        print('Compiled', module, flush=True)
    nonce = uuid.uuid4().hex
    # Twin declaration names are listed explicitly by the corresponding Lean file.
    names = [PREFIX + name for name in DECLARATIONS]
    twin_file = PROJECT / 'Research/LocalAudits20261210/TwinStatements.lean'
    import re
    names += [PREFIX + 'TwinStatements.' + name for name in
              re.findall(r'^theorem\s+(\w+)', twin_file.read_text(encoding='utf-8'), re.M)]
    source = '\n'.join(['import Forge', *('import ' + m for m in MODULES),
                        *(f'#forge_info "{nonce}" {name}' for name in names)]) + '\n'
    result = run_source(source, timeout=600, nonce=nonce)
    if result.returncode or result.timed_out or result.errors() or any(
            message.get('severity') == 'warning' for message in result.messages):
        raise RuntimeError(result.raw)
    infos = result.tagged('FORGE_INFO')
    by_name = {info['name']: info for info in infos}
    for name in names:
        info = by_name.get(name)
        if not info or info['kind'] != 'theorem' or set(info['axioms']) - ALLOWED_AXIOMS:
            raise RuntimeError(f'Invalid theorem or disallowed axioms: {name}: {info}')
    report['theorems'] = infos
    report['ok'] = True
    result_path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(f'PASS: {len(infos)} declarations checked; only standard allowed axioms.')


if __name__ == '__main__':
    main()
