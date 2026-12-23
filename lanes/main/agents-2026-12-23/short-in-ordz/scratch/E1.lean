import LogicUnity.CrossRepo.RoadCrossRootUniqBack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.RoadCrossRoot
open BOPath.Above.Product
#eval (List.range 6).map fun k => tapeS (.low (NONote.ofNat k)) = nodeRow 3 4 :: RawTransientClosure.copies 5 (epsStep 5) (k+1)
#eval tapeS (.low (NONote.ofNat 1))
