#!/usr/bin/env python3
"""Source-level (NOT Lean-checked) estimate of the declaration cone of the two
IV-6 closure theorems. Over-approximates: a declaration is reached when its
last name component occurs as a component of an identifier in a reached
declaration's text, and its module is in the import closure of the user."""
import re, sys, pathlib, json

ROOT = pathlib.Path('/home/other/storage/projects/palace2/projects/logic-unity/lean')
TOP = 'LogicUnity.CrossRepo.CapClosure'
ROOTS = ['iv6_level_limit_closed', 'iv6_all_levels_eq_unbounded']

def path(m): return ROOT / (m.replace('.', '/') + '.lean')

imports = {}
stack = [TOP]
while stack:
    m = stack.pop()
    if m in imports: continue
    txt = path(m).read_text()
    imports[m] = re.findall(r'^import\s+(\S+)', txt, re.M)
    stack += [i for i in imports[m] if i.startswith('LogicUnity')]

closure = {}
def clo(m):
    if m in closure: return closure[m]
    s = {m}
    for i in imports[m]:
        if i.startswith('LogicUnity'): s |= clo(i)
    closure[m] = s
    return s
for m in imports: clo(m)

DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*'
    r'(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque|axiom)\s+([^\s:({\[]+)?')
IDENT = re.compile(r"[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'!?α-ωΑ-Ω₀-₉]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")

decls = []          # (module, lastname, text, kind, fullname-ish)
bylast = {}
for m in imports:
    lines = path(m).read_text().split('\n')
    cur = None
    anon = 0
    for ln in lines:
        mt = DECL.match(ln)
        if mt:
            name = mt.group(2) or ''
            if mt.group(1) == 'instance' and (not name or name.startswith(':')):
                anon += 1; name = f'_inst_{anon}'
            cur = [m, name.split('.')[-1], [ln], mt.group(1), name]
            decls.append(cur)
        elif cur is not None:
            if re.match(r'^(namespace|end|section|open|variable|#|/-|set_option|attribute|local|universe)\b', ln):
                cur = None
            else:
                cur[2].append(ln)
for i, d in enumerate(decls):
    d[2] = '\n'.join(d[2])
    bylast.setdefault(d[1], []).append(i)

# instances are always pulled in when their module is otherwise reached? No:
# treat instances as reached when their class/type words are — too loose.
# Instead: an instance is reached when its module is reached (over-approx).
inst_by_mod = {}
for i, d in enumerate(decls):
    if d[3] == 'instance': inst_by_mod.setdefault(d[0], []).append(i)

reached = set()
work = [i for i, d in enumerate(decls) if d[0] == TOP and d[1] in ROOTS]
assert len(work) == 2, work
edges = {}
while work:
    i = work.pop()
    if i in reached: continue
    reached.add(i)
    m, _, text, _, _ = decls[i]
    comps = set()
    for tok in IDENT.findall(text):
        comps.update(tok.split('.'))
    for c in comps:
        for j in bylast.get(c, ()):
            if j == i or j in reached: continue
            if decls[j][0] in closure[m]:
                # field/structure-local names: same-module earlier or imported
                work.append(j)
    for j in inst_by_mod.get(m, ()):
        if j not in reached: work.append(j)

mods = {}
for i in reached:
    mods.setdefault(decls[i][0], []).append(decls[i][4])
print('closure modules', len(imports), 'decls', len(decls), 'reached decls', len(reached))
print('TEXT_CONE_MODULES', len(mods))
for m in sorted(mods):
    ext = sorted(i for i in imports[m] if not i.startswith('LogicUnity') and not i.startswith('Mathlib'))
    print(m, len(mods[m]), len(path(m).read_text().split('\n')), 'ext=' + ','.join(ext))
if len(sys.argv) > 1:
    json.dump({m: sorted(v) for m, v in mods.items()}, open(sys.argv[1], 'w'), indent=1)
