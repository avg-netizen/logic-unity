"""Used constants by sets of theorems, lines by group, overhead, times. stats.py <out dir> <build logs…>"""
import sys, pathlib, re, collections
sys.path.insert(0, str(pathlib.Path(__file__).parent)); sys.dont_write_bytecode = True
from load import *
d = load(sys.argv[1]); T = collections.defaultdict(list); tot = 0
for f in sys.argv[2:]:
    for l in open(f, errors='ignore'):
        m = re.search(r'Built ([\w.]+) \((?:([\d.]+)m )?([\d.]+)(ms|s|m)\b', l)
        if m: T[m[1]].append(float(m[3])*{'ms': .001, 's': 1, 'm': 60}[m[4]] + 60*float(m[2] or 0))
def grp(m):
    if d.repo[m] != 'unity': return d.repo[m]
    s = m.split('.')[-1]
    return next((p for p in ('Road','Rn','Wilken','Dot','Gemini','Walls','Lineages') if s.startswith(p)), 'other unity')
def dl(cs):
    iv = collections.defaultdict(set)
    for i in cs:
        a, b = d.rng[i]
        if a: iv[d.mod[i]].update(range(a, b+1))
    return iv
alld = dl(d.mod)
ROOTS['points_wf (Count)'] = ['LogicUnity.CoreTwo.points_wf']
def line(t, names):
    cs = reach([d.id[x] for n in names for x in ROOTS[n]], lambda i: d.use[i]); iv = dl(cs); ms = set(iv) | {d.mod[i] for i in cs}
    src = sum(d.lines[m] for m in ms); rest = sum(d.lines[m]-len(alld[m]) for m in ms); u = sum(map(len, iv.values()))
    h = [min(T[m]) for m in ms if m in T]
    c, l = collections.Counter(grp(m) for m in ms), collections.Counter()
    for m in iv: l[grp(m)] += len(iv[m])
    full = sum(len(iv[m]) >= .9*len(alld[m]) for m in ms)
    print(f"{t}: {len(cs)} constants, {len(ms)} modules ({full} used to 90% or more), {src} lines, of them used declarations {u}, outside declarations {rest}; whole modules compile {sum(h)/60:.0f} min process time ({len(h)} known)")
    print('    ' + ', '.join(f'{g} {c[g]}/{l[g]}' for g in sorted(c, key=lambda g: -l[g])))
    return cs, ms, iv
for n in ROOTS: line(n, [n])
line('coreTwo+romega', ['coreTwo','romega']); cs, ms, iv = line('coreTwo+romega+points_wf', ['coreTwo','romega','points_wf (Count)'])
print('   modules:', ', '.join(f"{m.split('.')[-1]} {len(iv[m])}/{d.lines[m]}" for m in sorted(ms, key=lambda m: -len(iv[m])) if grp(m) != 'Road'))
line('strength+coreTwo+romega', ['strength','coreTwo','romega']); line('strength+coreTwo+romega+compensOne', ['strength','coreTwo','romega','compensOne'])
cs, ms, iv = line('all five', [n for n in ROOTS if '(' not in n])
line('all five and points_wf', list(ROOTS))
print('largest:', ', '.join(f"{m.split('.')[-1]} {len(iv[m])}/{d.lines[m]}" for m in sorted(ms, key=lambda m: -len(iv[m]))[:15]))
W = open(sys.argv[1]+'/whole.txt').read().split()
for t, s in (('import closure', d.mods), ('whole modules, imports cut', W)):
    h = [min(T[m]) for m in s if m in T]; print(t, len(s), f'{sum(h)/60:.0f} min process time ({len(h)} known)')
pat = {'local or scoped notation': r'^\s*(local|scoped) notation', 'open private': r'open private', 'run_cmd': r'^\s*run_cmd', 'local instance or attribute': r'^\s*(attribute \[|local instance|instance )', 'variable': r'^\s*variable'}
for k, p in pat.items(): print(k, sum(bool(re.search(p, open(d.file[m]).read(), re.M)) for m in ms))
print('axioms', {d.name[i] for i in cs if d.kind[i] == 'axiom'})
print('foreign notices', [m for m in d.mods if re.search(r'Copyright|Apache|licen[cs]e|adapted from|copied from', open(d.file[m]).read(), re.I)][:12])
