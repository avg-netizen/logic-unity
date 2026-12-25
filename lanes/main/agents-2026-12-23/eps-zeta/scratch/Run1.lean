import LogicUnity.CrossRepo.RoadCrossRootEpsLowNames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary LogicUnity.CrossRepo.DotCrossRootIterEpsDigits LogicUnity.CrossRepo.DotCrossRootIterEpsCompile LogicUnity.CrossRepo.DotCrossRootGapEmit
def nm (U : Pat) : Option CutAddr := endpointQ (tapeFuel (stem++U).length) (stem++U)
def dec (U : Pat) : Bool := (nm U).isSome
def cmpU (U V : Pat) : Option Ordering := do cmpE epsStep (← nm U) (← nm V)
def lt (U V : Pat) : Bool := cmpU U V == some Ordering.lt
def Z : Pat := rootZero ++ [back 5 7]
def zc (U : Pat) : Pat := U ++ feed2 (slot U) ++ [nodeRow (slot U) (slot U+2)]
def zi : ℕ → Pat → Pat | 0,U => U | n+1,U => zi n (zc U)
def P2 (X : Pat) (U : Pat) : Pat := U ++ Product.placed feed2 X (slot U)
def jp (U : Pat) := (dec U, dec (Product.advance U))
def Z1 := Z ++ feed2 (slot Z) ++ [back (slot Z) (slot Z+2)]
def fp := finitePowerBlocks
#eval (Z == rootZero ++ [([3,4,5,7,8],2)], P2 (fp 1) Z == zc Z)
#eval (List.range 5).map fun n => jp (zi n Z)
#eval (List.range 4).map fun n => (lt (zi n Z) (zi (n+1) Z), lt (zi n Z) Z1, lt (zi n Z) (P2 (fp 2) Z))
#eval [fp 1, fp 2, fp 3, rootZero, lib 1, Z].map fun X => (jp (P2 X Z), cmpU (P2 X Z) Z1)
#eval (jp Z1)
-- between zeta_n and zeta_(n+1): iteration of feed2
#eval (List.range 4).map fun n => (jp (zi 1 Z ++ (List.range n).foldl (fun V _ => V ++ feed2 (slot (zi 1 Z ++ V))) []))
#eval (lt (Z ++ feed2 (slot Z)) (zc Z), lt (Z ++ feed2 (slot Z) ++ feed2 (slot Z+2)) (zc Z))
