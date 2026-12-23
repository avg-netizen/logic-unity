"""Imports that are not needed. An import of a family module is counted as
 (a) repeated: another import of the same module already brings it;
 (b) unused: without it all modules whose constants occur in the module, and all that the compiler recorded for tactics and notations, are still imported, and it is not (a).
For (b): how many modules (project only / all) are no longer loaded without it. Both are read from the compiled files; whether the source still compiles is another question
(`open` of a name space, local use of simp sets): that is tested for the worst ten by compiling (`try.sh`). Writes imports.json."""
import json,sys
from maplib import *
IM={};FL={}
for l in open('graph.txt'):
    a=[x.strip() for x in l.split(' | ')];IM[a[0]]=[x for x in dict.fromkeys(a[2].split())];FL[a[0]]=a[1]
proj={m for m,f in FL.items() if '/toolchains/' not in f and '/.lake/packages/' not in f}
ids={m:i for i,m in enumerate(IM)};nm=list(IM);memo={}
sys.setrecursionlimit(100000)
def clo(m):
    if m not in memo:
        b=1<<ids[m]
        for x in IM[m]: b|=clo(x)
        memo[m]=b
    return memo[m]
PB=sum(1<<ids[m] for m in proj)
rep=[];unu=[];tot=0
for l in open('uses.txt'):
    m,c,x=[y.strip() for y in l.rstrip('\n').split(' | ')] if l.count(' | ')==2 else (l.rstrip('\n').split(' | ')+[''])[:3]
    need=[n.split('/') if not n.startswith('?') else n[1:].split('/') for n in c.split()]+[[n] for n in x.split()]
    need=[[n for n in a if n in ids and n!=m] for a in need if m not in a];need=[a for a in need if a]
    im=[y for y in IM[m] if y!='Init'];tot+=len(im)
    for y in im:
        o=0
        for z in im+['Init']:
            if z!=y and z in ids: o|=clo(z)
        if o>>ids[y]&1: rep.append((m,y));continue
        if all(any(o>>ids[n]&1 for n in a) for a in need):
            lost=clo(y)&~o;unu.append((bin(lost).count('1'),bin(lost&PB).count('1'),m,y))
unu.sort(reverse=True)
print(tot,'imports;',len(rep),'repeated;',len(unu),'unused in',len({u[2] for u in unu}),'modules')
for u in unu[:25]: print(u[0],u[1],u[2].split('.')[-1],u[3])
json.dump({'tot':tot,'rep':rep,'unu':unu},open('imports.json','w'))
