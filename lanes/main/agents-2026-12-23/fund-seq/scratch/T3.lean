import F3
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.RawCallOrder
partial def dn (P : Pat) (k : ℕ) (f : ℕ) : List (ℕ × Case × Bool) := if f = 0 then [] else
  (P.length,Raw.case P,decide (RawNodeProjection.skeleton P = P)) :: match rawStep P (if Raw.case P = .limit then k else 0) with | some Q => dn Q k (f-1) | none => []
#eval dn (stem++factorRows) 0 60
