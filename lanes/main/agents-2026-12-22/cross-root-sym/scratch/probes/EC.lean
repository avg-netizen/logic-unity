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
#eval (szs (symC 40 overZero), szs (symC 40 T1), szs (symC 40 T4))
#eval (szs (symC 60 T5), szs (symC 60 T6))
