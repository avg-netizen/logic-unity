"""Check the selected Alexander313 import closure against its recorded Git tree."""
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[2]
REV = 'b691bdd6d9198216f557ff0f2db351cef1cb0951'
CONFIG = tomllib.loads((ROOT / 'lakefile.toml').read_text())
LIB = next(lib for lib in CONFIG['lean_lib'] if lib['name'] == 'Alexander313')
SRC = (ROOT / LIB['srcDir']).resolve()
IMPORT = re.compile(r'^import (Alexander313[.][.\w]+)', re.M)


def imports(path):
    return IMPORT.findall(path.read_text())


def closure():
    pending = []
    for path in (ROOT / 'LogicUnity/CrossRepo').glob('Rn*313.lean'):
        pending.extend(imports(path))
    seen = set()
    while pending:
        mod = pending.pop()
        if mod in seen:
            continue
        if not mod.startswith(('Alexander313.Carlson.', 'Alexander313.Wilken.PureRelations')):
            raise ValueError(f'Unexpected dependency {mod}')
        seen.add(mod)
        pending.extend(imports(SRC / (mod.replace('.', '/') + '.lean')))
    return sorted(seen)


if __name__ == '__main__':
    modules = closure()
    if not modules or modules != LIB['roots']:
        raise SystemExit('Alexander313 roots must match the selected transitive imports')
    files = [mod.replace('.', '/') + '.lean' for mod in modules]
    subprocess.run(['git', '-c', 'core.filemode=false', 'diff', '--exit-code', '--stat',
                    REV, '--', *files], cwd=SRC, check=True)
    subprocess.run(['git', 'ls-files', '--error-unmatch', '--', *files],
                   cwd=SRC, stdout=subprocess.DEVNULL, check=True)
    print(f'Checked {len(files)} Alexander313 sources against {REV}')
