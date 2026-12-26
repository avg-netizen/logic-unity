# rest.py [write] (changed by integrate-gemini-2 and clean-up-4): the sixth root file RoadRootRest.lean: end modules among the committed modules Road*.lean outside the five tracks of check-gemini-3/scratch/roots.py.
import re,sys,os,subprocess,json,collections
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity'); D='lean/LogicUnity/CrossRepo/'
BASE=os.environ.get('BASE','HEAD'); SKIP=re.compile(os.environ.get('SKIP','$^'))   # set by last-build/scratch/prep.sh: the commit that is built, and modules of running lanes that stay out
OUT={'RoadFiniteProofOrder':'does not compile'}
X=['GeminiClosureEFirstLimit','GeminiClosureELimitWalls','GeminiClosureEWallTower','GeminiClosureILastCutHeads','GeminiRecoverTwoPoints','GeminiWitnessForwardFirstCase','GeminiWitnessForwardSplitBoundComplete','GeminiClosureEOmegaPowOmega','GeminiClosureEOmegaAddKTower','GeminiClosureIBrokenSuitable','GeminiRankWideSideFiveRows','GeminiRecoverMultiPoints','GeminiWitnessForwardFiveD','GeminiPatOrdFourPairs','GeminiPatOrdHigherLSR','GeminiPatOrdLimitClosureThreshold','GeminiPatOrdPairPA','GeminiPatOrdRefuteAllCN','GeminiWitnessForwardD4ThirtyTwo','GeminiWitnessForwardD4Tower2059','GeminiRecoverAppCoinc','GeminiRecoverAppCompTowerCoinc','GeminiRecoverAppPrefixCancel','GeminiRecoverAtlasSix','GeminiRecoverBandSeparatedPowers','GeminiRecoverBandThreeSeven','GeminiRecoverBarrierBand','GeminiRecoverCompCoinc','GeminiRecoverFifthBandNine','GeminiRecoverLowerBand','GeminiRecoverMuBandEight','GeminiRecoverMuBandSeven','GeminiRecoverR5BandEight','GeminiRecoverR5BandSeven','GeminiRecoverR6BandSeven','GeminiRecoverScalingEmbedLift','GeminiRecoverScalingEmbedTwo','GeminiRecoverSelfAppSemigroup','GeminiRecoverThirdBand','GeminiRecoverThirdBandEven','GeminiRecoverTowerMonoid','GeminiRecoverTwoCodeSingleEdge','GeminiRecoverUpperBandParity','GeminiPatOrdLSRIncomplete','GeminiRecoverActiveLowerLift','GeminiRecoverAppCompDominance','GeminiRecoverAppCompFullDichotomy','GeminiRecoverCommutatorSep','GeminiRecoverLeftCompDichotomy','GeminiRecoverLeftPowCompBounds','GeminiRecoverPrefixListAdjunction','GeminiRecoverPureAppPair','GeminiRecoverRightAppSep','GeminiRecoverRightCompCoinc','GeminiRecoverRightCompCoincPairs','GeminiRecoverRightCompSep','GeminiRecoverStabCommutator','GeminiRecoverZeroBitCoinc','GeminiWallsCrossingGeTwo']   # filed results by Gemini, statements checked by one of ours, that no module of ours imports (added 24 December, integrate-gemini-2 to -4 and -7; 25 December, -8 to -12)
XD=['DotIClosurePositiveRepairFiniteTargetLower']+['DotRankWidthFiveReplay'+x for x in 'Over PlainFrame SeamCopy SeamRanked'.split()]+['DotRankMovingHeader'+x for x in 'Double NativePair RouteReturn AliasClass LooseAliasClass PairAlias D2Reduction'.split()]+['DotWitnessRaisedBandFork','DotWitnessRaisedBandSourceClass']+['DotIClosureCorePredecessorDisplacedRoot','DotIClosureCorePredecessorFiniteMinimum','DotRankD2OuterFourthRoute','DotRankRelativeMacroD2Rich','DotWitnessForkRecordLadder','DotWitnessGeneralRecordEscape']   # end modules of Dot's 119 of 24 December (integrate-dot-1) and of 25 December (integrate-dot-2, integrate-gemini-9); DotWalls3* come in through RoadWalls3SecondLimit
XO=['TransfiniteVeblenFundSys','Wilken2026FundSeq','HardyVisibilitySVO']   # by Gemini, December 16, provisional (integrate-old)
XU=['JointPinsClosureOmegaSqCompression']   # end of four modules on CLOSURE on E, author unknown, provisional (check-e-wall-limit)
XM=['MatrixTapeCore','QiForm']   # ends of our own modules MatrixTape*, ParentMatrix, MatrixValue, QiControl, QiUnprovable, BoundedForm, QiForm, whose names do not begin with Road
mods={}
for p in subprocess.run(['git','ls-tree','-r','--name-only',BASE,'lean/LogicUnity'],capture_output=True,text=True,check=True).stdout.split('\n'):
    if p.endswith('.lean') and not SKIP.search(p): mods[p[5:-5].replace('/','.')]=re.findall(r'^(?:public )?import (LogicUnity\.\S+)',open(p,errors='replace').read(),re.M)
sh=lambda m:m.split('.')[-1]
ms={m for m in mods if m.startswith('LogicUnity.CrossRepo.Road') and not re.match(r'Road(Root|CrossRoot|WeakBase|Mixed)',sh(m)) and sh(m) not in OUT}
ends=sorted(ms-{i for m in ms for i in mods[m]}); xs=['LogicUnity.CrossRepo.'+x for x in X+XD+XO+XU+XM]; assert all(x in mods for x in xs); seen=set(ends+xs); st=list(ends+xs)
while st:
    for i in mods.get(st.pop(),[]):
        if i not in seen: seen.add(i); st.append(i)
assert ms<=seen and not any(sh(m) in OUT for m in seen)
g=sorted(sh(m) for m in seen if sh(m).startswith('Gemini')); d=collections.Counter(re.match(r'Dot[A-Z][a-z]*',sh(m))[0] for m in seen if sh(m).startswith('Dot'))
def wrap(ws,w=150):
    out=[];l=''
    for x in ws:
        if len(l)+len(x)+2>w: out.append(l.rstrip()); l=''
        l+=x+' '
    return '\n'.join(out+[l.rstrip()])
t=''.join(f'import {e}\n' for e in ends+xs)+f'''/-!
# Root file: the modules `Road*` outside the five tracks

Imports the {len(ends)} end modules of this group and proves nothing: whoever builds this file builds all {len(ms)} modules of the group, {len(seen)} modules of the project in all.
Written by `lanes/main/agents-2026-12-23/clean-up-3/scratch/rest.py`; run it again when a module is added. An end module is one that no other module of the group imports.

**Left out:** {'; '.join(f'`{k}`, {v}' for k,v in OUT.items())}.

**Our own, with other names:** `MatrixTapeCore` and `QiForm` bring in all `MatrixTape*`, `ParentMatrix`, `MatrixValue`, `QiControl`, `QiUnprovable` and `BoundedForm` (N:zfc-lower-lean, N:zfc-matrix-bridge, N:zfc-total-f).

**By other agents.** Some modules of the group from before 22 December may be by other agents; the authors are not recorded. Imported by name, as results of their own: {', '.join('`'+x+'`' for x in X)} (by Gemini, statements checked by us; no module of ours uses them); {', '.join('`'+x+'`' for x in XD)} (by Dot, statements checked by us, N:integrate-dot-1, -2, N:integrate-gemini-9); {', '.join('`'+x+'`' for x in XO)} (by Gemini, **provisional**: only the lists of theorems were compared, N:integrate-old; their heads say what is missing); {', '.join('`'+x+'`' for x in XU)} (author unknown, **provisional**: statements compared, N:check-e-wall-limit). The others below come in through others. To come in means that a module is imported, not that a result rests on it, and building it is no reading of its statements.
* Gemini, by the name of the module, {len(g)}; modules by Gemini with other names are not counted here:
{wrap(g)}
* Dot, {sum(d.values())}, by the first word: {', '.join(f"{k}* {v}" for k,v in d.most_common())}.
-/
'''
print('end',len(ends),'group',len(ms),'all',len(seen),'Gemini',len(g),'Dot',sum(d.values()))
if 'write' in sys.argv: open(D+'RoadRootRest.lean','w').write(t)
