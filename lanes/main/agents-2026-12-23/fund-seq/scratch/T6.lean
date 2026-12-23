import F3
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.RawCallOrder
def isPu (P : Pat) : Bool := decide (RawNodeProjection.skeleton P = P)
def tw : Pat := stem ++ [nodeRow 3 4,([3,4,5,6],1)]
#eval (List.range 6).map fun k => (Raw.case (tie k tw),tie k tw,isPu (tie k tw))
#eval (List.range 6).map fun k => (List.range 3).map fun n => (rawStep (tie k tw) n)
def show3 (P : Pat) (f : ℕ) : ℕ × Pat := match (List.range f).find? fun k => Raw.case (tie k P) = .limit with | some k => (k,tie k P) | none => (f,[])
#eval show3 (stem++factorRows.take 3) 40
#eval show3 (stem++factorRows.take 4) 40
