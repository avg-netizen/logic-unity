#!/usr/bin/env python3
"""names.py (copy of stage-3-final/scratch/names.py; least_om from its module, WeakBase names in NamesW.lean, and src.txt with the source of each statement): writes Names.lean, the check file for lanes/main/stage-3/EXPOSITION.md (after track-a-page/scratch/names.py). It takes every name in brackets on the page,
finds its declaration in the modules or in Extra.lean, and prints its type and axioms. A name is starred on the page iff it comes from Extra.lean.
Then: ./chk.sh Extra; ./chk.sh Names 3000 1000000"""
import re,glob,os,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/';C=R+'lean/LogicUnity/CrossRepo/';P='LogicUnity.CrossRepo.';S=os.path.dirname(os.path.abspath(__file__))+'/'
page=open(R+'lanes/main/stage-3/EXPOSITION.md').read()
found=[(n,bool(st)) for b in re.findall(r'\[([^\]]*`[^\]]*)\]',page) for n,st in re.findall(r'`([^`]+)`(\\\*)?',b)]
star=dict(found)
if any(star[n]!=t for n,t in found): sys.exit('a name occurs with and without star')
# short names with several declarations: the one the page means
PICK={n:'PlainMeas.'+n for n in ('all_levels','ultrapower_level','ultrapower_theta','compare_theta')}
PICK['map_sigma']='Dir.Ale.map_sigma' # for all limits; since closed-delta there is also Dir.Cld.map_sigma
PICK['move_iff']='MainMeasFrl.move_iff' # since mover-rep there is also MainBenchMrp.move_iff
PICK['least_om']='MainBenchCont.least_om'
PICK['lift']='MainBenchElf.lift'
idx={}
fs=[f for p in ('Coit','Meas','Bench','Plain','StageThree') for f in glob.glob(C+'RoadCrossRootMain'+p+'*.lean')]
fs+=[C+x+'.lean' for x in os.environ.get('MORE','').split()]
for f in fs:
    m0=os.path.basename(f)[:-5];ns=[]
    for l in open(f):
        m=re.match(r'(?:noncomputable )?(namespace|section|end)\b\s*(\S*)',l)
        if m:
            if m[1]=='end':
                t=ns.pop() if ns else ''
                if m[2] and t.endswith('.'+m[2]): ns.append(t[:-len(m[2])-1])  # `end Jh` inside `namespace PlainMeas.Jh`
            else: ns.append(m[2] if m[1]=='namespace' else '')
        m=re.match(r'(?:@\[[^\]]*\] ?)?(?:noncomputable )?(?:theorem|lemma|def|structure|abbrev|inductive|instance) ([^\s:({\[]+)',l)
        if m: q='.'.join([x for x in ns if x]+[m[1]]);idx.setdefault(q.split('.')[-1],set()).add((q,m0))
# two files, since `CoitWeak` and `CoitCtbCol` both declare `MainCoitPart.exists_level` and cannot be imported together; `BenchMove` and `BenchPclSub` both declare `MainBench.om`, and `BenchFrlDef` imports the second
SEP={'RoadCrossRootMainCoitWeak','RoadCrossRootMainCoitGameIdeal','RoadCrossRootMainBenchPclSub','RoadCrossRootMainBenchFrlDef'}
got=[];bad=0
WB=[n for n in star if n.startswith('WeakBase.')]
for n,st in star.items():
    if n in WB: continue
    c=sorted(x for x in idx.get(n.split('.')[-1],()) if x[0].endswith('.'+PICK.get(n,n)) and x[1]!='Extra')
    if len(c)!=1: print(f'{n}: {len(c)} declarations {c}');bad=1
    else: got.append(c[0])

for file,part in (('Names',[x for x in got if x[1] not in SEP]),('Names2',[x for x in got if x[1] in SEP])):
    t=''.join(f'import {"" if m=="Extra" else P}{m}\n' for m in sorted({m for _,m in part}))
    t+='\n/-! Written by `names.py`: type and axioms of the names in brackets in `lanes/main/stage-3/EXPOSITION.md`, in the order of the page. -/\n\n'
    t+=''.join(f'#check @{q}\n#print axioms {q}\n' for q,_ in part)
    open(S+file+'.lean','w').write(t);print(file,len(part),'names')

if bad: print('SOME NAMES MISSING')
IMP=['SenClo','SenNam','NamStd','ClrSen','MifSen','DrvRca','HndSen','HndNam','HndPla','HndAca','OmcSen','OmcRec','OmcMin','OmrSen','OmrRep','LstStd','OccSen','ReaSen','RebSen','RefSen']
open(S+'NamesW.lean','w').write(''.join(f'import {P}RoadWeakBase{m}\n' for m in IMP)+'/-! Written by `names.py`: the names in `WeakBase` on the page. -/\nopen LogicUnity.CrossRepo\n'+''.join(f'#check @{n}\n#print axioms {n}\n' for n in WB))
print('NamesW',len(WB))
# source of the statements
o=''
for q,m0 in got:
    L=open(C+m0+'.lean').read().split('\n');n=q.split('.')[-1]
    for i,l in enumerate(L):
        if re.match(r'(?:@\[[^\]]*\] ?)?(?:noncomputable )?(?:theorem|lemma|def|structure|abbrev) '+re.escape(n)+r'(?![\w\'])',l) or re.match(r'(?:theorem|lemma|def|structure) [\w.]*\.'+re.escape(n)+r'(?![\w\'])',l): break
    j=i
    while j>0 and L[j-1].strip() and not L[j-1].startswith(('theorem','lemma','end','variable','  ','include')): j-=1
    k=i
    while k<i+25 and not re.search(r':=( by)?\s*$|:= |^\s*\|',L[k]): k+=1
    o+=f'### {q}  ({m0}:{i+1})\n'+'\n'.join(L[j:k+1])+'\n\n'
open(S+'src.txt','w').write(o)
