"""axioms.py LOG...: for our modules, number of theorems whose axioms were printed, and every axiom that is not one of the three."""
import re,sys,collections
W={'propext','Classical.choice','Quot.sound'}; n=collections.Counter(); bad=[]; err=[]
MODS=open('mods.txt').read().split()
for f in sys.argv[1:]:
    t=open(f,errors='replace').read()
    for m in re.finditer(r"info: LogicUnity/CrossRepo/(\w+)\.lean:\d+:\d+: '([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",t):
        if m[1] not in MODS: continue
        n[m[1]]+=1
        x={a.strip() for a in (m[4] or '').split(',')}-W-{''}
        if x: bad.append((m[2],x))
    for l in t.split('\n'):
        if re.match(r'error|warning: .*sorry',l) or 'error:' in l: err.append(l[:200])
for m in MODS: print(n[m],m)
print('sum',sum(n.values()),'bad',bad,'errors',err[:20])
