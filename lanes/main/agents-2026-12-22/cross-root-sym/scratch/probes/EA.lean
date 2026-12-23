import SymJoint
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Joint
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above
open LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath
open LogicUnity.TrackA LogicUnity.TrackA.Raw
def szs : Option LogicUnity.CrossRepo.RoadCrossRoot.Walk.CutAddr → String
  | none => "none" | some i => s!"root {i.1}, {i.2.length} steps"
def T1 : Pat := stem ++ oneMore (oneMore rootZero)
def T2 : Pat := stem ++ innRows (oneMore (mRows epsStep))
def T3 : Pat := stem ++ closeAt (oneMore rootZero) (epsStep (slot (oneMore rootZero)))
def T4 : Pat := stem ++ oneMore (closeAt rootZero (epsStep (slot rootZero)))
def T5 : Pat := stem ++ innRows rootZero
def T6 : Pat := stem ++ closeAt (innRows rootZero) (epsStep (slot (innRows rootZero)))
#eval (cmpT 30 M0 twice, cmpT 30 twice M0, cmpT 30 twice twice, cmpT 30 overZero T1, cmpT 30 overZero T4)
#eval (cmpT 30 T5 T6, cmpT 30 T6 overZero, cmpT 30 T4 overZero, cmpT 30 T2 M0, cmpT 30 T3 T1)
#eval (cmpT 30 overZero (stem ++ oneMore factorRows))
