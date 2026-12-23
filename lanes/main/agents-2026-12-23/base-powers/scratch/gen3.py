import re
s=open('/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRootBasesExt.lean').read()
i=s.index('/-- The name of `stem ++ U` for a block'); j=s.index('/-- **The block rule.**')
s=s[i:j]
s=s.replace('compB T Ss f','compQ T Ss Rs f').replace('compB_sound g hs f','compQ_sound g hs hr f').replace('compB_ev g hs _ _','compQ_ev g hs hr _ _')
s=s.replace('DoneB T Ss P','DoneQ T Ss Rs P').replace('CompositeAt T Ss P','CompositeQ T Ss Rs P').replace('c.done g hs)','c.done g hs hr)')
s=s.replace('stepNameB','stepNameP')
for a,b in [('compN','compP'),('nameN','nameP'),('DoneN','DoneP'),('CompositeN','CompositeP'),('blkN','blkP'),('BlkN','BlkP')]:
    s=s.replace(a,b)
s=s.replace('compQ','compN').replace('DoneQ','DoneN').replace('CompositeQ','CompositeN')
for n in ['stepNameP','compP','nameP','DoneP','CompositeP','blkP','BlkP']:
    s=re.sub(r'\b'+n+r" T Ss (Rs'?)",n+r' T Ss \1 A',s)
s=s.replace('(Rs : List Rule)','(Rs : List Rule) (A : ℕ → Pat)')
s=s.replace('BlkP T Ss Rs A b U x','BlkP T Ss Rs A U x').replace("(hr' : RulesOk T Rs')","(hr' : RulesOk T Rs') (ok : AtomsOk T A)")
s=re.sub(r'\(hr : RulesOk T Rs\)(?! \(hr\')','(hr : RulesOk T Rs) (ok : AtomsOk T A)',s)
s=re.sub(r'\bg hs hr\b(?! f \(k\+1\) h\)\.2)',r'g hs hr ok',s)
s=s.replace("g hs hr' h'","g hs hr' ok h'")
s=s.replace('.map (·.2)','')
open('ext.lean','w').write(s)
