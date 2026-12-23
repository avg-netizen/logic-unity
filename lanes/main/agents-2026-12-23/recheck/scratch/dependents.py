"""Modules whose compiled file did not change since they were replayed, but that rest on a module of the family whose code changed after an earlier round: against the new
imports the replay has to be made again. Rounds: the commits below; writes round-six/dependents.txt."""
import subprocess
from corrections import code,R
N='5792576';B=['5d254f7','180db11','b5a2e49','20e685c','3abdefe']
def sh(*a): return subprocess.run(['git','-C',R,*a],capture_output=True,text=True).stdout
U={}
for l in open('round-six/graph.txt'):
    a=[x.strip() for x in l.split(' | ')]
    for x in a[2].split(): U.setdefault(x,set()).add(a[0])
done=set(open('round-six/changed.txt').read().split());out=set()
for b in B:
    ch=[l[5:-5].replace('/','.') for l in sh('diff','--name-only','--diff-filter=M',b,N,'--','lean/LogicUnity').split()]
    c2=[m for m in ch if code(sh('show',b+':lean/'+m.replace('.','/')+'.lean'))!=code(sh('show',N+':lean/'+m.replace('.','/')+'.lean'))]
    seen=set(c2);t=list(c2)
    while t:
        for y in U.get(t.pop(),()):
            if y not in seen: seen.add(y);t.append(y)
    r=seen-done-{'x'};out|=r
    print(b,'code changed since:',[c.split('RoadCrossRoot')[-1] for c in c2],'; dependents',len(seen),', not in round six',[x.split('RoadCrossRoot')[-1] for x in sorted(r)])
open('round-six/dependents.txt','w').write(''.join(r+'\n' for r in sorted(out)))
