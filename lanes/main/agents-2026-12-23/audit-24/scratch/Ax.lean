import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitNormal
open LogicUnity.CrossRepo.MainCoitPart
#print axioms normalAt_iff
#print axioms numF_lev
#print axioms numR_lev
#print axioms numb_lev
#print axioms numF_gr
#print axioms tuples
#print axioms dt_dl
#print axioms Rel.lev_low
-- the header of `CoitLitNormal` names a theorem that does not exist
#check_failure @NormalAt.complete
-- coding: pairs and triples
example (a b : ZFSet) : ztup ![a, b] = ZFSet.pair a b := rfl
example (a b c : ZFSet) : ztup ![a, b, c] = ZFSet.pair (ZFSet.pair a b) c := rfl
example (a : ZFSet) : ztup ![a] = a := rfl
