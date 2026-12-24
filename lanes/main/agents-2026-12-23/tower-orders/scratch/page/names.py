#!/usr/bin/env python3
"""names.py: writes Names.lean, the check file for lanes/main/track-a/EXPOSITION.md (after stage-3-names/scratch/names.py). It takes every name in brackets on the page,
finds its declaration in the modules or in Extra.lean, and prints its type and axioms. A name is starred on the page iff it comes from Extra.lean.
Then: ./ck.sh Extra; ./ck.sh Names 1000000"""
import re,glob,os,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/';C=R+'lean/LogicUnity/CrossRepo/';P='LogicUnity.CrossRepo.';S=os.path.dirname(os.path.abspath(__file__))+'/'
page=open(R+'lanes/main/track-a/EXPOSITION.md').read()
found=[(n,bool(st)) for b in re.findall(r'\[([^\]]*`[^\]]*)\]',page) for n,st in re.findall(r'`([^`]+)`(\\\*)?',b)]
star=dict(found)
if any(star[n]!=t for n,t in found): sys.exit('a name occurs with and without star')
# short names with several declarations: the one the page means
PICK={'value_map':'MainTrack.value_map'}
idx={}
fs=glob.glob(C+'RoadCrossRootMainTrack*.lean')+[C+x+'.lean' for x in ('AppDyadicCritical','RoadCrossRootMainStage0','JointPinsFullLimitErase','RealizeQiComparison')]
fs+=[C+x+'.lean' for x in os.environ.get('MORE','').split()]+[S+'Extra.lean']
for f in fs:
    m0=os.path.basename(f)[:-5];ns=[]
    for l in open(f):
        m=re.match(r'(?:noncomputable )?(namespace|section|end)\b\s*(\S*)',l)
        if m:
            if m[1]=='end':
                if ns: ns.pop()
            else: ns.append(m[2] if m[1]=='namespace' else '')
        m=re.match(r'(?:@\[[^\]]*\] ?)?(?:noncomputable )?(?:theorem|lemma|def|structure|abbrev|inductive|instance) ([^\s:({\[]+)',l)
        if m: q='.'.join([x for x in ns if x]+[m[1]]);idx.setdefault(q.split('.')[-1],set()).add((q,m0))
out=[];mods=set();bad=0
for n,st in star.items():
    c=sorted(x for x in idx.get(n.split('.')[-1],()) if x[0].endswith('.'+PICK.get(n,n)) and (x[1]=='Extra')==st)
    if len(c)!=1: print(f'{n}: {len(c)} declarations {c}');bad=1
    else: out.append(c[0][0]);mods.add(c[0][1])
if bad: sys.exit(1)
t=''.join(f'import {"" if m=="Extra" else P}{m}\n' for m in sorted(mods))
t+='\n/-! Written by `names.py`: type and axioms of every name in brackets in `lanes/main/track-a/EXPOSITION.md`, in the order of the page. -/\n\n'
t+=''.join(f'#check @{q}\n#print axioms {q}\n' for q in out)
open(S+'Names.lean','w').write(t)
print(len(out),'names,',len(mods),'modules')
