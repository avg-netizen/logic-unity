"""under.py: the modules LogicUnity.* on which the modules of ../../last-build/scratch/own.txt rest and which are not among these (under.txt), and those of them that have to be replayed (todo.txt, with the reason in todo.tsv).
Since 25 December, afternoon, the modules of own.txt (without the root files) are looked at too, and a replay by worker.sh counts (a line OK in done.tsv with the present size and time of the compiled file, if the modules under it are also as they were at a replay or in a snapshot).
Replayed on 23 December counts only if in one of the snapshots recheck-two … recheck-six the module was replayed, and its compiled file and those of ALL project modules under it (neighbouring projects included) are, byte for byte, the present ones."""
import os,re,sys,functools
sys.setrecursionlimit(100000)
os.chdir(os.path.dirname(os.path.abspath(__file__)))
R='/home/other/storage/projects/palace2/projects/logic-unity/lean/'; B=R+'.lake/build/lib/lean/'; C='/home/other/.cache/logic-unity-olean-mirror/agents/recheck-'; Q='../../recheck/scratch/'
rd=lambda p:open(p).read().split()
graph={};fil={}
for g in (Q+'graph2.txt',Q+'round-six/graph.txt'):
    for l in open(g):
        m,f,i,_=[x.strip() for x in l.split(' | ')]; graph[m]=i.split(); fil[m]=f
ext=lambda m:m.split('.')[0] in ('Alexander313','R1Calculator','Proofs','OriginalProblems')
def imps(m):
    if m.startswith('LogicUnity.'):
        t=re.sub(r'/-.*?-/','',open(R+m.replace('.','/')+'.lean').read(),flags=re.S)
        return re.findall(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»]+)',t,re.M)
    return graph[m]
P=sys.argv[2] if sys.argv[2:] else ''   # under.py [list prefix]: another list of modules in place of own.txt; results in <prefix>under.txt, <prefix>todo.tsv, <prefix>todo.txt
own=rd(sys.argv[1] if sys.argv[1:] else '../../last-build/scratch/own.txt'); own=['LogicUnity.CrossRepo.'+m if '.' not in m else m for m in own]
imp={}; st=list(own)
while st:
    m=st.pop()
    if m in imp: continue
    imp[m]=[i for i in imps(m) if i.startswith('LogicUnity.') or ext(i)]; st+=imp[m]
below={}
def cl(m):
    if m not in below:
        s={m}
        for i in imp[m]: s|=cl(i)
        below[m]=s
    return below[m]
O=set(own); under=sorted(m for m in imp if m not in O and m.startswith('LogicUnity.')); neigh=[m for m in imp if ext(m)]
def fam(m): return 'RealizeCompletion' in m or 'RealizeTapePointwise' in m
skip2=set(rd(Q+'skip2.txt')); lst=set(rd(Q+'round-six/dependents.txt'))
def snap(t): return {os.path.relpath(os.path.join(d,f),C+t)[:-6].replace('/','.') for d,_,F in os.walk(C+t) for f in F if f.endswith('.olean')}
SN={t:snap(t) for t in ('two','three','four','five','six')}
rep={'two':(SN['two']-skip2)|set(rd(Q+'mods2.txt'))}
for t in ('three','four','five','six'): rep[t]=set(rd(Q+f'round-{t}/changed.txt'))
rep['six']|=lst
data=functools.lru_cache(None)(lambda p:open(p,'rb').read() if os.path.exists(p) else None)
import hashlib
@functools.lru_cache(None)
def hsh(p):
    if not os.path.exists(p): return None
    with open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
now=lambda m:(B+m.replace('.','/')+'.olean') if m.startswith('LogicUnity.') else fil[m]
import glob
st=lambda p:(lambda s:f"{s.st_size}:{int(s.st_mtime)}")(os.stat(p))
DONE={}
for p in ["done.tsv"]+glob.glob("w?/done.tsv"):
    if os.path.exists(p):
        for l in open(p):
            f=l.rstrip("\n").split("\t")
            if f[1]=="OK": DONE.setdefault(f[0],set()).add(f[6])
same={t:{m for m in imp if m in SN[t] and hsh(C+t+'/'+m.replace('.','/')+'.olean')==hsh(now(m))} for t in SN}
known=lambda x: st(now(x)) in DONE.get(x,()) or any(x in same[t] for t in SN)
todo=[]
for m in [o for o in own if '.RoadRoot' not in o]+under:
    if st(now(m)) in DONE.get(m,()) and all(known(x) for x in cl(m)): continue
    if any(m in rep[t] and cl(m)<=same[t] for t in SN): continue
    r='compiled again since the replay of 25 December' if m in DONE and st(now(m)) not in DONE[m] else 'a module under it changed' if m in DONE else 'not in any snapshot' if not any(m in SN[t] for t in SN) else 'left out on 23 December' if not any(m in rep[t] for t in SN) else 'compiled file changed' if not any(m in rep[t] and m in same[t] for t in SN) else 'a module under it changed'
    todo.append((m,r))
print('own',len(own),'under',len(under),'neighbouring projects',len(neigh),'of them not as in a snapshot',sum(not any(m in same[t] for t in SN) for m in neigh),'no olean',[m for m in imp if not os.path.exists(now(m))])
from collections import Counter
print('to be replayed',len(todo),'own',sum(m in O for m,_ in todo),Counter(r for _,r in todo)); print(Counter(re.match(r'LogicUnity\.\w+\.[A-Z][a-z0-9]*[A-Z]?[a-z]*|.*',m).group().split('.')[-1] for m,_ in todo).most_common(25))
open(P+'under.txt','w').write(''.join(m+'\n' for m in under)); open(P+'todo.tsv','w').write(''.join(m+'\t'+r+'\n' for m,r in todo)); open(P+'todo.txt','w').write(''.join(m+'\n' for m,_ in todo))
