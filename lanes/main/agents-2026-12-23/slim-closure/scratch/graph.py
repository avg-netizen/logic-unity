"""Import graph from the sources. Usage: graph.py <out dir>. Writes mods.tsv (module, repository, lines, file), imports.tsv, oleans.txt."""
import pathlib, re, sys
R = pathlib.Path(__file__).resolve().parents[5]; P = R.parent; out = pathlib.Path(sys.argv[1])
SRC = [('unity', R/'lean', R/'lean/.lake/build/lib/lean'),
       ('alexander', P/'inverse/alexander-open-problems-results/alexander-dissertation-lean', R/'lean/.lake/build/lib/lean'),
       ('papers', P/'inverse/logic-lineages-papers/04-pure-r1-calculator/lean', P/'inverse/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean'),
       ('lineages', P/'inverse/logic-lineages/lean', P/'inverse/logic-lineages/lean/.lake/build/lib/lean')]
ROOT = ['LogicUnity.CrossRepo.'+x for x in ('RoadOrderThreePlainProof','RoadStrengthPlainProof','RoadCoreTwoPlainProof','RoadCoreTwoPlainCount','RoadCompensOnePlainProof','RoadRomegaPlainProof')]
def find(m):
    p = m.replace('.', '/')
    for n, s, b in SRC:
        if (s/(p+'.lean')).exists(): return n, s/(p+'.lean'), b/(p+'.olean')
def imports(f):
    t = re.sub(r'/-.*?-/', '', f.read_text(), flags=re.S); r = []
    for l in t.splitlines():
        l = l.split('--')[0].strip()
        if not l: continue
        if not re.match(r'(public |meta |private )*import |module$|prelude$', l): break
        if 'import ' in l: r += [w for w in l.split('import ', 1)[1].split() if w != 'all']
    return r
info, imp, st = {}, {}, list(ROOT)
while st:
    m = st.pop()
    if m in info: continue
    x = find(m)
    if not x: continue
    info[m] = x; imp[m] = imports(x[1]); st += imp[m]
with open(out/'mods.tsv','w') as f:
    for m,(n,s,b) in sorted(info.items()): print(m, n, sum(1 for _ in open(s)), s, sep='\t', file=f)
with open(out/'imports.tsv','w') as f:
    for m in sorted(imp): print(m, ' '.join(imp[m]), sep='\t', file=f)
(out/'oleans.txt').write_text('\n'.join(str(info[m][2]) for m in sorted(info))+'\n')
miss = [str(info[m][2]) for m in info if not info[m][2].exists()]
print(len(info), 'modules', sum(int(l.split('\t')[2]) for l in open(out/'mods.tsv')), 'lines; olean missing', len(miss), miss[:5])
