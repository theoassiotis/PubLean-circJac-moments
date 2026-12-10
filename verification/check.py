"""Validate the circular Jacobi source distribution without running Lean."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import tomllib
from lean_lex import spans, token_hash, self_test

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
EXCLUDED_DIRECTORIES = {'.lake', '.git', '__pycache__'}


def payload_paths():
    """Enumerate distribution paths without entering dependency/build caches."""
    for directory, directories, files in os.walk(ROOT, followlinks=False):
        directories[:] = [name for name in directories if name not in EXCLUDED_DIRECTORIES]
        for name in directories + files:
            yield Path(directory) / name


def load(path):
    return json.loads((ROOT / path).read_text())


def validate():
    self_test()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT / name
        assert path.resolve().is_relative_to(ROOT), name
        assert path.is_file() and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    payload = tuple(payload_paths())
    actual = {p.relative_to(ROOT).as_posix() for p in payload if p.is_file()}
    assert actual == set(expected) | {'verification/files.sha256'}, sorted(actual ^ (set(expected) | {'verification/files.sha256'}))
    assert not (ROOT / '.github').exists()
    assert not any(p.is_symlink() for p in payload)
    contracts = load('verification/lean-sources.json')
    assert set(contracts) == {p for p in actual if p.endswith('.lean')}
    holes = []
    modules = {}
    imports = []
    for rel, info in contracts.items():
        text = (ROOT / rel).read_text()
        assert token_hash(text) == info['executable_token_sha256'], rel
        for kind, word in spans(text):
            if kind == 'identifier' and word in {'sorry', 'admit', 'axiom', 'sorryAx'}:
                holes.append((rel, word))
        executable = ''.join(' ' if k == 'comment' else v for k, v in spans(text))
        imports.extend((rel, n) for n in re.findall(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)', executable))
        if rel.startswith('vendor/orbitalBetaRandomEntireCompat/compat/random-entire/upstream/'):
            key = rel.split('/upstream/', 1)[1]
        elif rel.startswith('vendor/orbitalBetaRandomEntireCompat/compat/random-entire/'):
            key = rel.split('/compat/random-entire/', 1)[1]
        elif rel.startswith('vendor/'):
            key = rel.split('/', 2)[2]
        elif rel.startswith('comparators/'):
            key = rel.split('/', 1)[1]
        else:
            key = rel
        modules[key[:-5].replace('/', '.')] = rel
    assert len(holes) == 7 and all(p == 'comparators/Challenge.lean' and w == 'sorry' for p, w in holes), holes
    public_prefixes = {'Init', 'Lean', 'Std', 'Lake', 'Mathlib', 'Batteries', 'Qq', 'Aesop', 'Plausible', 'ProofWidgets', 'ImportGraph', 'LeanSearchClient', 'Cli'}
    missing = [(p, m) for p, m in imports if m not in modules and m.split('.')[0] not in public_prefixes]
    assert not missing, missing
    root_public = {e['name']: (e['url'], e['rev']) for e in load('lake-manifest.json')['packages'] if e['type'] == 'git'}
    for path in (p for p in payload if p.name == 'lake-manifest.json' and p.is_file()):
        for entry in json.loads(path.read_text())['packages']:
            if entry['type'] == 'git':
                assert (entry['url'], entry['rev']) == root_public[entry['name']], (path, entry)
                assert re.fullmatch('[0-9a-f]{40}', entry['rev'])
                assert entry['url'].split('/')[3] in {'leanprover', 'leanprover-community'}, entry
            else:
                assert entry['type'] == 'path'
                folder = (path.parent / entry['dir']).resolve()
                assert folder.is_relative_to(ROOT / 'vendor') and (folder / 'lakefile.toml').is_file(), (path, entry)
    for path in (p for p in payload if p.name == 'lakefile.toml' and p.is_file()):
        config = tomllib.loads(path.read_text())
        for dep in config.get('require', []):
            if 'path' in dep:
                folder = (path.parent / dep['path']).resolve()
                assert folder.is_relative_to(ROOT / 'vendor') and (folder / 'lakefile.toml').exists(), (path, dep)
            else:
                assert (dep['git'], dep['rev']) == root_public[dep['name']], (path, dep)
    names = {s['declaration'] for s in load('verification/statements.json')['statements']}
    primary = []
    for group in ['cayley', 'normalization', 'circular', 'laguerre']:
        config = load('comparators/' + group + '.json')
        assert config['challenge_module'] == 'Challenge' and config['solution_module'] == 'Solution'
        assert set(config['permitted_axioms']) == AXIOMS and not config.get('definition_names')
        primary.extend(config['theorem_names'])
    assert len(primary) == len(names) == 7 and set(primary) == names
    challenge = (ROOT / 'comparators/Challenge.lean').read_text()
    solution = (ROOT / 'comparators/Solution.lean').read_text()
    for statement in load('verification/statements.json')['statements']:
        name = statement['declaration'].split('.')[-1]
        start = re.search(r'(?m)^theorem ' + name + r'\b', challenge).start()
        end = challenge.index(':= by', start)
        signature = challenge[start:end].rstrip()
        assert token_hash(signature) == statement['signature_token_sha256']
        start = re.search(r'(?m)^theorem ' + name + r'\b', solution).start()
        end = start + re.search(r':= CircJacMoments\.', solution[start:]).start()
        assert token_hash(solution[start:end].rstrip()) == token_hash(signature), name
    for entry in load('verification/evidence/copies.json'):
        data = (ROOT / entry['copy']).read_bytes()
        assert hashlib.sha256(data).hexdigest() == entry['copy_sha256'], entry['copy']
    for path in (p for p in payload if p.suffix == '.md' and p.is_file()):
        for link in re.findall(r'\]\(([^)]+)\)', path.read_text()):
            if '://' in link or link.startswith('#'):
                continue
            target = (path.parent / link.split('#')[0]).resolve()
            assert target.is_relative_to(ROOT) and target.exists(), (path, link)
    print(f'PASS: {len(actual)} files, {len(contracts)} Lean token contracts, complete local imports, fixed public pins, seven exact challenges, and documentation links.')


def axiom_log(path):
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", Path(path).read_text(), re.S)
    needed = {s['declaration'] for s in load('verification/statements.json')['statements']}
    found = set()
    for name, values in entries:
        assert {x.strip() for x in values.split(',') if x.strip()} <= AXIOMS, name
        found.add(name)
    assert needed <= found, needed - found
    print('PASS: all seven solution axiom reports use only the permitted axioms.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python without optimization.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    args = parser.parse_args()
    validate()
    if args.axiom_log:
        axiom_log(args.axiom_log)
