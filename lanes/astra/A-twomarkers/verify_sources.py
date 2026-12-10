"""Re-elaborate the lane from source. Run under lake env from lean/."""
import re
import subprocess
from pathlib import Path


lane = Path('LogicUnity/Lanes/AstraA3')
module_prefix = 'LogicUnity.Lanes.AstraA3.'
allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
sources = {p.stem: p.read_text() for p in lane.glob('*.lean')}
checked = set()
printed = {}


def check(name):
    if name in checked:
        return
    source = sources[name]
    for dep in re.findall(r'^import LogicUnity\.Lanes\.AstraA3\.(\w+)$', source, re.M):
        check(dep)
    code = re.sub(r'/-.*?-/|--[^\n]*', '', source, flags=re.S)
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s+', code, re.M), name
    assert source.rstrip().splitlines()[-1].startswith('#print axioms ' + module_prefix)
    expected = re.findall(r'^#print axioms (\S+)$', source, re.M)
    result = subprocess.run(['lean', str(lane / (name + '.lean'))], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    print(name, flush=True)
    print(result.stdout.rstrip(), flush=True)
    result.check_returncode()
    assert 'warning:' not in result.stdout
    found = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout))
    for decl in re.findall(r"'([^']+)' does not depend on any axioms", result.stdout):
        found[decl] = ''
    assert set(found) == set(expected), (name, expected, found)
    assert not (set(found) & set(printed))
    for decl, axioms in found.items():
        names = set(axioms.split(', ')) if axioms else set()
        assert names <= allowed_axioms, (decl, names)
        printed[decl] = names
    checked.add(name)


if __name__ == '__main__':
    check('Sites')
    check('BO')
    assert checked == set(sources)
    axioms = sorted(set().union(*printed.values()))
    print(f'PASS: {len(checked)} source modules, {len(printed)} printed declarations.')
    print('Axioms across all printed declarations: ' + ', '.join(axioms))
