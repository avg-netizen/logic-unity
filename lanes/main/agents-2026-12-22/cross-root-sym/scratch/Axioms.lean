import LogicUnity.CrossRepo.RoadCrossRootSymJoint
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Joint
#print axioms idx_fine
#print axioms tailName_hits
#print axioms Reads.close
#print axioms Reads.inner
#print axioms Reads.eps
#print axioms Reads.epsInner
#print axioms symD_sound
#print axioms SymBase.found
#print axioms Desc.unique
#print axioms cmpD_spec
#print axioms cmpT_sound
#print axioms cmpT_total
#print axioms symC_sound
#print axioms symC_settles
#print axioms code_extends
#print axioms covered13_extends
#print axioms nameS_sound
#print axioms nameS_total
#print axioms iterated_larger
#print axioms overZero_new
#print axioms EpsG.sym
#print axioms InnerG.sym
#print axioms InnerW.sym
#print axioms AllW.sym
open LogicUnity.CrossRepo.RoadCrossRoot.Walk in
#eval (do let i ← symC 40 M0; let j ← symC 40 twice; pure (cmpE LogicUnity.CrossRepo.BOPath.Above.Product.epsStep i j) : Option Ordering)
