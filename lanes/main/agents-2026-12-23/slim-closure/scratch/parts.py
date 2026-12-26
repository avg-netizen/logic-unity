"""The parts of the five theorems one by one, and the set without the two expensive parts. parts.py <out dir>"""
import sys, pathlib, collections
sys.path.insert(0, str(pathlib.Path(__file__).parent)); sys.dont_write_bytecode = True
from load import *
d = load(sys.argv[1])
def grp(m):
    if d.repo[m] != 'unity': return d.repo[m]
    s = m.split('.')[-1]
    return next((p for p in ('Road','Rn','Wilken','Dot','Gemini','Walls','Lineages') if s.startswith(p)), 'other unity')
def show(t, ids):
    cs = reach(ids, lambda i: d.use[i]); iv = collections.defaultdict(set)
    for i in cs:
        a, b = d.rng[i]; iv[d.mod[i]].update(range(a, b+1) if a else [])
    c, l = collections.Counter(map(grp, iv)), collections.Counter()
    for m in iv: l[grp(m)] += len(iv[m])
    print(f"{t}: {len(cs)} constants, {len(iv)} modules, {sum(map(len, iv.values()))} lines of declarations: " + ', '.join(f'{g} {c[g]}/{l[g]}' for g in sorted(c, key=lambda g: -l[g]))); return cs
allp = {}
for t, r in ROOTS.items():
    i = d.id[r[0]]; ns = r[0].rsplit('.', 1)[0]+'.'
    ps = [j for j in d.use[i] if d.name[j].startswith(ns) and d.kind[j] == 'thm']; allp[t] = ps
    print('##', t)
    for j in ps: show('  '+d.name[j].split('.')[-1], [j])
no = {'twoRows', 'wallLaw'}
rest = {t: [j for j in ps if d.name[j].split('.')[-1] not in no] for t, ps in allp.items()}
print('## without', no)
show('strength without twoRows', rest['strength']); show('orderThree without wallLaw', rest['orderThree'])
show('coreTwo, romega, strength without twoRows', rest['coreTwo']+rest['romega']+rest['strength'])
show('… and orderThree without wallLaw', rest['coreTwo']+rest['romega']+rest['strength']+rest['orderThree'])
show('… and points_wf', rest['coreTwo']+rest['romega']+rest['strength']+rest['orderThree']+[d.id['LogicUnity.CoreTwo.points_wf']])
show('all five without wallLaw', sum((allp[t] for t in allp if t != 'orderThree'), [])+rest['orderThree'])

no = {'twoRows', 'wallLaw', 'wallsEnumerated'}; cheap = [d.id['LogicUnity.CoreTwo.points_wf']] + [j for t, ps in allp.items() if t != 'compensOne' for j in ps if d.name[j].split('.')[-1] not in no]
print('## the cheap part:', len(cheap)-1, 'parts and points_wf')
cs = show('without wallLaw, wallsEnumerated, twoRows, compensOne', cheap); ms = {d.mod[i] for i in cs}
iv = collections.defaultdict(set)
for i in cs:
    a, b = d.rng[i]; iv[d.mod[i]].update(range(a, b+1) if a else [])
print('   source lines of these files', sum(d.lines[m] for m in ms))
print('   not Road:', ', '.join(f"{m.split('.')[-1]} {len(iv[m])}/{d.lines[m]}" for m in sorted(ms, key=lambda m: -len(iv[m])) if grp(m) != 'Road'))
pathlib.Path(sys.argv[1], 'cheap.txt').write_text('\n'.join(sorted(ms)))
import subprocess
pat = {'notation': r'^\s*(local|scoped) notation', 'open private': r'open private', 'run_cmd': r'^\s*run_cmd', 'attribute or instance': r'^\s*(attribute \[|local instance|instance )'}
import re
for k, p in pat.items(): print('  ', k, sum(bool(re.search(p, open(d.file[m]).read(), re.M)) for m in ms))
