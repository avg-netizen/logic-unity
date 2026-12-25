"""Hypotheses of theorems named on the pages for which the library has no proof or instance.
usage: hyp.py heads.tsv uses.tsv > out     (from heads.lean and uses.lean)"""
import sys, re, pathlib, collections
R = pathlib.Path(__file__).resolve().parents[5]
PAGES = ['ROADMAP.md','ROADMAP-DETAILS.md','I1-FRONTIER.md','lanes/main/OPEN-TARGETS.md'] + \
  [str(p.relative_to(R)) for d in ('cross-root','stage-3','track-a','mixed','weak-base') for p in (R/'lanes/main'/d).glob('*.md') if p.name in ('EXPOSITION.md','MODULES.md','STATE.md')] + \
  [str(p.relative_to(R)) for p in (R/'lanes/main/agents-2026-12-23').glob('*/TEXT*.md')]
C = {}
for l in open(sys.argv[1]):
    k,n,m,h,c = l.rstrip('\n').split('\t')
    C.setdefault(n,(k,m,[x for x in h.split(',') if x],[x for x in c.split(',') if x]))
pred = {n for n,(k,*_) in C.items() if k in('propdef','indP','indP1','indT1') }
own = lambda n: n in pred
# least fixed point: a predicate is "met" if some theorem or definition concludes it from met hypotheses; inductive propositions with several constructors count as met
met = {n for n in pred if C[n][0]=='indP'}
by = collections.defaultdict(list)
for n,(k,m,h,c) in C.items():
    if k in('propdef','indP','indP1','indT','indT1','ax','ctor'): continue
    for x in c:
        if own(x): by[x].append((n,[y for y in h if own(y) and y!=x]))
ch = True
while ch:
    ch = False
    for p,l in by.items():
        if p not in met and any(all(y in met for y in h) for _,h in l): met.add(p); ch = True
# second step: "used" = some constant without the hypothesis P constructs P or passes a P to a theorem that asks for it, from met hypotheses
use = collections.defaultdict(list)
for l in open(sys.argv[2]):
    n,u = l.rstrip('\n').split('\t')
    if n not in C or C[n][0]=='propdef': continue
    h = C[n][2]
    for t in u.split(','):
        ps = [t[:-3]] if t.endswith('.mk') and t[:-3] in pred else []
        if t in C: ps += [y for y in C[t][2] if own(y)]
        for y in ps:
            if y not in met and y not in h and not n.startswith(y+'.'): use[y].append((n,[z for z in h if own(z)]))
used = {}
ch = True
while ch:
    ch = False
    for p,l in list(by.items())+list(use.items()):
        if p in met or p in used: continue
        for a,h in l:
            if all(y in met or y in used for y in h): used[p]=a; ch=True; break
suf = collections.defaultdict(list)
for n,(k,*_) in C.items():
    if k in('thm','def'):
        q = n.split('.')
        for i in range(len(q)): suf['.'.join(q[i:])].append(n)
where = collections.defaultdict(set); thms = {}
for p in PAGES:
    t = (R/p).read_text(); toks = {x.strip('.…,;()') for x in re.findall(r'`([^`\s]+)`',t)}; parts = {q for x in toks for q in x.split('.')}
    for tok in toks:
        l = suf.get(tok,())
        for n in l:   # a short name counts if it is unique, or if its module or namespace is named on the page
            if len(l)==1 or '.' in tok or C[n][1] in parts or (n.split('.')[-2:-1] or [''])[0] in parts: where[n].add(p)
res = collections.defaultdict(list)
for n in where:
    for y in C[n][2]:
        if own(y) and y not in met and not n.startswith(y+'.'): res[y].append(n)
print('pages',len(PAGES),'named constants',len(where),'predicates',len(pred),'met',len(met),'unmet used on pages',len(res))
for y,l in sorted(res.items(), key=lambda t:-len(t[1])):
    k,m,h,c = C[y]
    pg = sorted({p.replace('lanes/main/','') for n in l for p in where[n]})
    print(f"{'used by '+used[y].split('.')[-1] if y in used else 'NONE'}\t{y}\t{k}\t{m}\tthms {len(l)}: {', '.join(sorted(set(x.split('.')[-1] for x in l))[:6])}\tconcluded by {len(by[y])}: {'; '.join(a.split('.')[-1]+' <- '+','.join(b2.split('.')[-1] for b2 in b if b2 not in met) for a,b in by[y][:3])}\t{', '.join(pg)[:160]}")
