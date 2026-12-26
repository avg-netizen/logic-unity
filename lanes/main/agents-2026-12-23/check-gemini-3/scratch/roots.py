# roots.py [write]: the five root files lean/LogicUnity/CrossRepo/RoadRoot*.lean. End modules: modules of the track that no other module of the same track imports, so the root reaches the whole track.
# Head: what comes in through others by Gemini (prefix, or author line of a note A-R*, from explore-1/scratch-B/gemini.py) and by Dot (prefix). Without "write" it only checks whether the files are up to date.
import json,re,sys,os,collections,subprocess
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity')
D='lean/LogicUnity/CrossRepo/'
BASE=os.environ.get('BASE','HEAD'); SKIP=re.compile(os.environ.get('SKIP','$^'))   # set by last-build/scratch/prep.sh: the commit that is built, and modules of running lanes that stay out
mods={}   # committed modules only: files that another lane is still writing stay out
for p in subprocess.run(['git','ls-tree','-r','--name-only',BASE,'lean/LogicUnity'],capture_output=True,text=True,check=True).stdout.split('\n'):
    if p.endswith('.lean') and not p.startswith(D+'RoadRoot') and not SKIP.search(p):
        m=p[5:-5].replace('/','.'); mods[m]=re.findall(r'^(?:public )?import (LogicUnity\.\S+)',open(p,errors='replace').read(),re.M)
prod=json.load(open('lanes/main/agents-2026-12-23/check-gemini-3/scratch/gemini-list.json'))   # module -> notes; from gemini.py, 24 December
tr=[('WeakBase','RoadWeakBase','RCA₀ (`lanes/main/weak-base/EXPOSITION.md`)'),('Mixed','RoadMixed','Mixed (`lanes/main/mixed/EXPOSITION.md`)'),('TrackA','RoadCrossRootMainTrack','Track A (`lanes/main/track-a/EXPOSITION.md`)'),('OneMeasure','RoadCrossRootMain(Coit|Meas|Bench|Plain)','stage 3, one measure (`lanes/main/stage-3/EXPOSITION.md`)'),('CrossRoot','RoadCrossRoot','CROSS-ROOT (`lanes/main/cross-root/EXPOSITION.md`), without the modules of Track A and of one measure')]
# Filed results by Gemini, statements checked by one of ours, that no module of ours imports (added 24 December, integrate-gemini-2, -4, -5 and -7; 25 December, -9 and -12)
X={'WeakBase':['GeminiWeakBaseAnyStepCover'],'CrossRoot':['GeminiCrossRootOmegaNonIsolated','GeminiCrossRootRestDecided','GeminiCrossRootRowOrderMonotone','GeminiCrossRootThirdCallSevenLean','GeminiCrossRootEpsTransfinite','GeminiCrossRootEpsPhiOmegaPlusOne','GeminiCrossRootOmegaNonIsolatedGeneral','GeminiCrossRootThirdCallExact','GeminiCrossRootThirdTwoCalls','GeminiCrossRootCmpCTabU','GeminiCrossRootCovECovADisagree','GeminiCrossRootD3ExactRank','GeminiCrossRootOneCopyTriple','GeminiCrossRootThirdCallFifteen'],'Mixed':['GeminiMixedSeedPlaces','GeminiSeedTransport','GeminiMixedDescentThreshold','GeminiMixedPairWordFourMinima','GeminiMixedReturns256Lt16','GeminiMixedReturns65536','GeminiMixedReturnsBarrier','GeminiMixedReturnsFiveToFifteen','GeminiMixedReturnsFourFar','GeminiMixedReturnsFourLtTower','GeminiMixedReturnsFullBandFar','GeminiMixedReturnsThreeLtTower','GeminiMixedReturnsTwoBarrier','GeminiMixedSeedUpperJ13J14','GeminiMixedTripleCompose','GeminiMixedTripleNonMono','GeminiSeedJ11J13Order'],'TrackA':['GeminiTrackAExactTransfer','GeminiTrackAInvAndI2','GeminiTrackAInvObstructions','GeminiTrackAInvSeparation','GeminiTrackAInvBandExclusion'],
   'OneMeasure':['GeminiMeasLongOrders','GeminiMeasSmallClassAudit','GeminiMeasSmallClassLean','GeminiMeasThreeMovers','GeminiMeasTermCalculus']}
T={}
for m in mods:
    if m.startswith('LogicUnity.CrossRepo.'):
        for n,p,_ in tr:
            if re.match(p,m.split('.')[-1]): T[m]=n; break
def wrap(ws,w=150):
    out=[];l=''
    for x in ws:
        if len(l)+len(x)+2>w: out.append(l.rstrip()); l=''
        l+=x+' '
    return '\n'.join(out+[l.rstrip()])
full=[]
for n,_,title in tr:
    ms={m for m in T if T[m]==n}; used={i for m in ms for i in mods[m]}; ends=sorted(ms-used)
    xs=['LogicUnity.CrossRepo.'+x for x in X.get(n,[]) if not any('LogicUnity.CrossRepo.'+x in mods['LogicUnity.CrossRepo.'+y] for y in X[n])]
    assert all(x in mods for x in xs),xs
    seen=set(ends+xs); st=list(ends+xs)
    while st:
        for i in mods.get(st.pop(),[]):
            if i not in seen: seen.add(i); st.append(i)
    assert ms<=seen
    short=sorted(m.split('.')[-1] for m in seen if '.CrossRepo.' in m)
    gp=[s for s in short if s.startswith('Gemini')]; gn=[s for s in short if s in prod and not s.startswith('Gemini')]; dt=[s for s in short if s.startswith('Dot')]
    fam=collections.Counter(re.match(r'Dot[A-Z][a-z]*',s)[0] for s in dt)
    assert not any(e.split('.')[-1].startswith(('Gemini','Dot')) or e.split('.')[-1] in prod for e in ends)
    other={t:len([m for m in seen if T.get(m)==t]) for t,_,_ in tr if t!=n and any(T.get(m)==t for m in seen)}
    full.append(f'## {n}\nGemini, prefix ({len(gp)}): '+' '.join(gp)+f'\nGemini, by note ({len(gn)}): '+' '.join(gn)+f'\nDot ({len(dt)}): '+' '.join(dt)+'\n')
    head=f'''/-!
# Root file: {title}

Imports the {len(ends)} end modules of the track and proves nothing: whoever builds this file builds all {len(ms)} modules of the track, {len(seen)} modules of the project in all{' ('+', '.join(f"{v} of {k}" for k,v in other.items())+' among them)' if other else ''}.
Written by `lanes/main/agents-2026-12-23/check-gemini-3/scratch/roots.py`; run it again when a module is added. An end module is one that no other module of the track imports.

**By other agents.** {'Imported by name, as results of their own: '+', '.join('`'+x.split('.')[-1]+'`' for x in xs)+' (by Gemini, statements checked by us; no module of ours uses them). All others by Gemini or Dot come in through modules of ours.' if xs else 'No module by Gemini or Dot is named here; these come in through others.'} To come in means that a module is imported, not that a result of the track rests on it, and building it is no reading of its statements.
* Gemini, by the name of the module: {', '.join('`'+s+'`' for s in gp) or 'none'}.
* Gemini, by the author line of a note (`tracks/A-reflection-algebra/notes`), {len(gn)}; a lower bound:
{wrap(gn)}
* Dot, {len(dt)}, by the first word: {', '.join(f"{k}* {v}" for k,v in fam.most_common())}.
Full lists: `through.txt` beside the program.
-/
'''
    text=''.join(f'import {e}\n' for e in ends+xs)+head; p=D+f'RoadRoot{n}.lean'
    print(n,'end',len(ends),'track',len(ms),'all',len(seen),'Gemini',len(gp),'+',len(gn),'Dot',len(dt),other,'same' if os.path.exists(p) and open(p).read()==text else 'differs')
    if 'write' in sys.argv: open(p,'w').write(text)
if 'write' in sys.argv: open('lanes/main/agents-2026-12-23/check-gemini-3/scratch/through.txt','w').write('\n'.join(full))
