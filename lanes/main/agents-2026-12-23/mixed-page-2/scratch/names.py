#!/usr/bin/env python3
"""names.py: writes Names.lean, the check file for lanes/main/mixed/EXPOSITION.md (after track-a-page/scratch/names.py). It takes every name in brackets on the page,
finds its declaration in the modules, and prints its type and axioms. Copy of mixed-page/scratch/names.py; all names now come from the library.
Then: ./chk.sh Names 3000 1000000"""
import re,glob,os,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/';C=R+'lean/LogicUnity/CrossRepo/';P='LogicUnity.CrossRepo.';S=os.path.dirname(os.path.abspath(__file__))+'/'
page=open(R+'lanes/main/mixed/EXPOSITION.md').read()
found=[(n,bool(st)) for b in re.findall(r'\[([^\]]*`[^\]]*)\]',page) for n,st in re.findall(r'`([^`]+)`(†)?',b)]
star=dict(found)
if any(star[n]!=t for n,t in found): sys.exit('a name occurs with and without star')
PICK={'canonical_unique':'MainStage2b.canonical_unique','attained':'RoadRankA.attained','cofinal':'Mixed.cofinal','move_eq':'Stack.Mixed.move_eq','rank_raise':'Stack.Mixed.rank_raise','named':'RealizeTapeRecognition.named','spectrum':'RoadCrossRoot.spectrum','no_least':'Counter.no_least','large_range':'large_range','rank_total':'rank_total'}
idx={}
MODS='''RoadCrossRootMainStage0 RoadCrossRootMainStage2b RoadCrossRootMainStage2c RoadCrossRootPlainRank RealizeTapeRecognition PointerCoverMixed PointerCoverTower PointerCoverSharp
PointerCoverTypeSegment PointerCoverFour BOPathPositionLV RoadRankADiagonal RoadCrossRootMainBenchMixed RoadCrossRootMainBenchOcc RoadCrossRootMainBenchOccFront RoadStem256 RealizeTapePointwiseCounter
JointPinsRankQi JointPinsRankProducts RoadFiniteProofAudNota RoadFiniteProofUpChain RoadFiniteProofAudScope RoadFiniteProofAudOrder RoadWeakBaseChain
RoadMixedPage BOPathPositionLarge RoadCrossRootLiteral RoadMixedCostTree RoadMixedRowsMain RoadMixedRowsProg RoadWeakBaseMain RoadWeakBaseKruKt RoadWeakBaseBasOrd RoadWeakBaseRcoCov RoadWeakBaseRcoTree'''.split()
import glob as g_
MODS+=[os.path.basename(x)[:-5] for p in ('RoadMixedCost*','RoadMixedFast*','RoadWeakBaseFin*','RoadWeakBaseTap*','RoadWeakBaseKru*','RoadWeakBaseSoc*','RoadWeakBaseLin*','RoadWeakBaseRst*') for x in g_.glob(C+p+'.lean')]
MODS=sorted(set(MODS))
fs=[C+m+'.lean' for m in MODS if os.path.exists(C+m+'.lean')]+[R+'lean/LogicUnity/TrackA/RawBLP.lean']
for f in fs:
    m0=os.path.basename(f)[:-5];ns=[]
    for l in open(f):
        m=re.match(r'(?:noncomputable )?(namespace|section|end)\b\s*(\S*)',l)
        if m:
            if m[1]=='end':
                if not m[2] and ns and ns[-1]: continue  # `end` of a `mutual` block
                t=ns.pop() if ns else ''
                if m[2] and t.endswith('.'+m[2]): ns.append(t[:-len(m[2])-1])  # `end Jh` inside `namespace PlainMeas.Jh`
            else: ns.append(m[2] if m[1]=='namespace' else '')
        m=re.match(r'(?:@\[[^\]]*\] ?)?(?:noncomputable )?(?:theorem|lemma|def|structure|abbrev|inductive|instance) ([^\s:({\[]+)',l)
        if m: q='.'.join([x for x in ns if x]+[m[1]]);idx.setdefault(q.split('.')[-1],set()).add((q,m0))
got=[];bad=0
for n,st in star.items():
    c=sorted(x for x in idx.get(n.split('.')[-1],()) if x[0].endswith('.'+PICK.get(n,n)))
    if len(c)!=1: print(f'{n}: {len(c)} declarations {c}');bad=1
    else: got.append(c[0])
if bad: sys.exit(1)
for file,part in (('PageM',got),):
    t=''.join(f'import {"LogicUnity.TrackA." if m=="RawBLP" else P}{m}\n' for m in sorted({m for _,m in part}))
    t+='\n/-! Written by `names.py`: type and axioms of the names in brackets in `lanes/main/mixed/EXPOSITION.md`, in the order of the page. -/\n\n'
    t+=''.join(f'#check @{q}\n#print axioms {q}\n' for q,_ in part)
    open(S+file+'.lean','w').write(t);print(file,len(part),'names')
