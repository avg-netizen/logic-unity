import LeafJoin
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.DotCrossRootGapTermAssembly (redundant)
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above
def t (f : ℕ) (U : LogicUnity.TrackA.Raw.Pat) := ((stem ++ U).length,(endpointQ f (stem ++ U)).isSome)
def s := Src.seed
def B (m k : ℕ) := gBase s m k
def cl (U : LogicUnity.TrackA.Raw.Pat) (S : ℕ → LogicUnity.TrackA.Raw.Pat) := closeAt U (S (slot U))
def u (U : LogicUnity.TrackA.Raw.Pat) := ((stem ++ U).length,(endpointQ (tapeFuel (stem++U).length) (stem ++ U)).isSome)
#eval (tapeFuel 18).log2
#eval u (innRows (B 0 0))
#eval u (cl (B 0 0) (two epsStep epsStep))
#eval u (cl (B 0 0) (two (gStep s s) (gStep s s)))
#eval u (cl (B 0 0) (movePosition epsStep))
#eval u (cl factorRows (withReader (atBlock (Src.im4 epsStep s)) epsStep))
#eval u (redundant)
