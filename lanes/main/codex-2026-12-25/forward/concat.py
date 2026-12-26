"""Write a single Lean check of this lane without using any of its .oleans."""

from pathlib import Path

here = Path(__file__).resolve().parent
sources = here.parents[3] / 'lean/LogicUnity/CrossRepo'
prefix = 'LogicUnity.CrossRepo.CodexForward'
imports = set()
seen = set()
ordered = []


def visit(path):
    if path in seen:
        return
    seen.add(path)
    body = []
    for line in path.read_text().splitlines():
        if line.startswith('import '):
            name = line.split()[1]
            if name.startswith(prefix):
                visit(sources / (name.split('.')[-1] + '.lean'))
            else:
                imports.add(name)
        elif path.parent != sources or not line.startswith('#print axioms '):
            body.append(line)
    ordered.append((path.name, body))


visit(here / 'Check.lean')
missing = set(sources.glob('CodexForward*.lean')) - seen
if missing:
    raise ValueError(f'Unreferenced sources: {missing}')
for name in sorted(imports):
    print('import', name)
for name, lines in ordered:
    print(f'\n-- {name}')
    print('\n'.join(lines))
