import LeafJoin
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above
def t (f : ℕ) (U : LogicUnity.TrackA.Raw.Pat) := ((stem ++ U).length,(endpointQ f (stem ++ U)).isSome)
def s := Src.seed
def B (m k : ℕ) := gBase s m k
def cl (U : LogicUnity.TrackA.Raw.Pat) (S : ℕ → LogicUnity.TrackA.Raw.Pat) := closeAt U (S (slot U))
#eval t 40 (innRows (B 0 0))
#eval t 40 (cl (B 0 0) (two epsStep epsStep))
#eval t 40 (cl (B 0 0) (capStep epsStep))
#eval t 60 (B 0 1)
#eval t 60 (cl (B 0 0) (gStep s s))
#eval t 60 (cl (B 0 1) epsStep)
#eval t 60 (cl (B 1 0) epsStep)
#eval t 60 (innGRows (B 0 0) s s)
#eval t 60 (cl (B 0 0) (two (gStep s s) (gStep s s)))
#eval t 60 (cl (B 0 0) (movePosition epsStep))
#eval t 60 (cl (B 0 0) (withReader (atBlock (Src.im4 epsStep s)) epsStep))
#eval t 60 (cl factorRows (withReader (atBlock (Src.im4 epsStep s)) epsStep))
