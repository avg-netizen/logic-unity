"""Writes lakefile, toolchain and manifest of the project: mathlib and what it needs pinned as in the library. base.py <library lean dir> <project>"""
import json, sys, pathlib, shutil
L, P = map(pathlib.Path, sys.argv[1:]); P.mkdir(parents=True, exist_ok=True)
m = json.load(open(L/'lake-manifest.json')); m['name'] = 'patternsPlain'
m['packages'] = [p for p in m['packages'] if p['type'] == 'git']
(P/'lake-manifest.json').write_text(json.dumps(m, indent=1)+'\n'); shutil.copyfile(L/'lean-toolchain', P/'lean-toolchain')
rev = next(p['rev'] for p in m['packages'] if p['name'] == 'mathlib')
libs = sorted({x.split('.')[0] for x in (P.parent/'files.txt').read_text().split()}|{q.stem if q.is_file() else q.name for q in (P.parent/'new').glob('*') if q.is_dir() or q.suffix == '.lean'})
mods = (P.parent/'files.txt').read_text().split()+['.'.join(q.relative_to(P.parent/'new').with_suffix('').parts) for q in (P.parent/'new').rglob('*.lean')]
t = f'name = "patternsPlain"\nversion = "0.1.0"\ndefaultTargets = {json.dumps(libs)}\n\n[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "{rev}"\n'
for l in libs: t += f'\n[[lean_lib]]\nname = "{l}"\nroots = [\n' + ''.join(f'  "{x}",\n' for x in sorted(mods) if x.split('.')[0] == l) + ']\n'
(P/'lakefile.toml').write_text(t)
