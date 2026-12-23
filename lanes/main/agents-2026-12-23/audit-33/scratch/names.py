#!/usr/bin/env python3
"""names.py: writes Names.lean, the check file for lanes/main/stage-3/EXPOSITION.md. It takes every name in brackets on the page, finds its declaration in the modules,
and prints its type and axioms. Then: cd lean; lake env lean <this folder>/Names.lean"""
import re,glob,os,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/';A=R+'lanes/main/agents-2026-12-23/';P='LogicUnity.CrossRepo.'
page=open(R+'lanes/main/stage-3/EXPOSITION.md').read()
names=[n for b in re.findall(r'\[([^\]]*`[^\]]*)\]',page) for n in re.findall(r'`([^`]+)`',b)]
names=[n for n in dict.fromkeys(names) if not os.path.exists(R+f'lean/LogicUnity/CrossRepo/{n}.lean')] # without names of modules
# short names with several declarations: the one the page means
PICK={'least_copy':'MainMeasCalc.least_copy','IsMeasure':'MainCoitPart.IsMeasure','same_iff':'MainMeas.same_iff','below_iff':'MainMeas.below_iff','rank_lt':'MainMeas.rank_lt','iter_ample':'MainCoitPart.iter_ample','Pos':'MainCoitPart.Pos','Full':'MainMeasExp.Full'}
idx={}
fs=glob.glob(R+'lean/LogicUnity/CrossRepo/RoadCrossRootMain*.lean')+[R+f'lean/LogicUnity/CrossRepo/{x}.lean' for x in ('DotMeasureGuardedComparison','MeasureDependentMitchell')]
for f in fs:
    m0=os.path.basename(f)[:-5]
    if not re.search('MainCoit|MainMeas|MainBench(Def|Move|Exp)|MainStageThree(Lev|Ex|Calc|Iter|Game)|Measure',m0): continue
    ns=[]
    for l in open(f):
        m=re.match(r'(namespace|section|end)\b\s*(\S*)',l)
        if m:
            if m[1]=='end':
                if ns: ns.pop()
            else: ns.append(m[2] if m[1]=='namespace' else '')
        m=re.match(r'(?:@\[[^\]]*\] ?)?(?:noncomputable )?(?:theorem|lemma|def|structure|abbrev|inductive|instance) ([^\s:({\[]+)',l)
        if m: q='.'.join([x for x in ns if x]+[m[1]]);idx.setdefault(q.split('.')[-1],set()).add((q,m0))
out=[];mods=set()
for n in names:
    c=sorted(x for x in idx.get(n.split('.')[-1],()) if x[0].endswith('.'+PICK.get(n,n)))
    if len(c)!=1: sys.exit(f'{n}: {len(c)} declarations {c}')
    out.append(c[0][0]);mods.add(c[0][1])
t=''.join(f'import {P}{m}\n' for m in sorted(mods))
t+='\n/-! Written by `names.py`: type and axioms of every name in brackets in `lanes/main/stage-3/EXPOSITION.md`, in the order of the page. -/\n'
t+='\n'
t+=''.join(f'#check @{q}\n#print axioms {q}\n' for q in out)
open(os.path.dirname(os.path.abspath(__file__))+'/Names.lean','w').write(t)
print(len(out),'names,',len(mods),'modules')
