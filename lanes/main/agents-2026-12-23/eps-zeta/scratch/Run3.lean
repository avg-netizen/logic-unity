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
def closing : Pat := closeAt Z (feed2 (slot Z) ++ [nodeRow (slot Z) (slot Z+2)])
/-- level m: atomRows, stub 5, back 5 6, ..., back 5 (5+m) -/
def levl (m : ℕ) : Pat := atomRows ++ [([3,4,5,6],1)] ++ (List.range m).map fun k => back 5 (6+k)
#eval (levl 1 == rootZero, levl 2 == Z)
#eval (List.range 7).map fun m => (jp (levl (m+1)), lt (levl m) (levl (m+1)))
def Lw : Pat := rootZero ++ [([3,4,5,6,7,8],3)]
def Lw' : Pat := rootZero ++ [nodeRow 6 7]
#eval (jp Lw, jp Lw', cmpU Lw Lw', (List.range 6).map fun m => lt (levl m) Lw)
#eval (jp closing, jp (zc closing), jp Z1, cmpU (P2 Z Z) Z1)
#eval (List.range 4).map fun n => (lt (zi n Z) closing, lt closing (P2 rootZero Z))
#eval ([rootZero, lib 1, lib 2, Z].map fun X => (jp (P2 X Z), lt (P2 X Z) Z1))
-- with the index over Z1
#eval ([fp 1, fp 2, rootZero, Z, Z1].map fun X => (jp (P2 X Z1), lt Z1 (P2 X Z1), lt (P2 X Z1) (levl 3)))
