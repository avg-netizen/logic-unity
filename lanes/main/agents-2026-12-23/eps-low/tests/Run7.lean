import RoadCrossRootEpsLowNames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary LogicUnity.CrossRepo.DotCrossRootIterEpsDigits LogicUnity.CrossRepo.DotCrossRootIterEpsCompile LogicUnity.CrossRepo.DotCrossRootGapEmit
def nm (U : Pat) : Option CutAddr := endpointQ (tapeFuel (stem++U).length) (stem++U)
def dec (U : Pat) : Bool := (nm U).isSome
def z2 : Pat := rootZero ++ [([3,4,5,7,8],2)]
def adv (U : Pat) := U ++ epsStep (slot U)
def cmpU (U V : Pat) : Option Ordering := do cmpE epsStep (← nm U) (← nm V)
def T2 (j : ℕ) : Pat := [([3,4,j,j+1],1),([3,4,j,j+1,j+2],2),([3,4,j,j+2,j+3],2)]
def zs : ℕ → Pat | 0 => z2 | n+1 => zs n ++ T2 (slot (zs n))
def lz (n : ℕ) : Pat := Product.sequence z2 (feed2 (slot z2)) n
def call (U : Pat) (n : ℕ) : Option Pat := (RawCallOrder.rawStep (stem++U) n).map (·.drop 3)
def z3 : Pat := z2 ++ [([3,4,5,8,9],2)]
def lt (U V : Pat) : Bool := cmpU U V == some Ordering.lt
#eval (List.range 4).map fun n => lt (emit z2 (weightDigits [(lib n,1)])) (lz 1)
#eval (List.range 4).map fun n => (lt (lz n) (lz (n+1)), lt (lz n) (zs 1))
#eval (List.range 4).map fun n => (dec (emit z2 (weightDigits [(lib n,1)])), dec (Product.advance (emit z2 (weightDigits [(lib n,1)]))))
#eval (List.range 5).map fun n => (dec (Product.advance (zs n)), lt (zs n) (zs (n+1)), lt (zs n) z3)
#eval (dec (Product.advance z3), lt z3 factorRows)
#eval [rootZero, finitePowerBlocks 1, finitePowerBlocks 2, finitePowerBlocks 3].map fun X => (dec (z2 ++ Product.placed T2 X (slot z2)), dec (z2 ++ Product.placed (upgrade epsStep) X (slot z2)), dec (zetaTape ++ Product.placed T2 X (slot zetaTape)))
