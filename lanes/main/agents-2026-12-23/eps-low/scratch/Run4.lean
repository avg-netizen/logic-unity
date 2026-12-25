import RoadCrossRootEpsLowNames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary LogicUnity.CrossRepo.DotCrossRootIterEpsDigits LogicUnity.CrossRepo.DotCrossRootIterEpsCompile LogicUnity.CrossRepo.DotCrossRootGapEmit
def nm (U : Pat) : Option CutAddr := endpointQ (tapeFuel (stem++U).length) (stem++U)
def dec (U : Pat) : Bool := (nm U).isSome
def cmpU (U V : Pat) : Option Ordering := do cmpE epsStep (← nm U) (← nm V)
def z2 : Pat := rootZero ++ [([3,4,5,7,8],2)]
def adv (U : Pat) := U ++ epsStep (slot U)
/-- the closing row with a jump in the cone -/
def T2 (j : ℕ) : Pat := [([3,4,j,j+1],1),([3,4,j,j+1,j+2],2),([3,4,j,j+2,j+3],2)]
def zs : ℕ → Pat | 0 => z2 | n+1 => zs n ++ T2 (slot (zs n))
def show1 (s : String) (U : Pat) : IO Unit := IO.println s!"{s}: in cone {dec U}, jump {dec (Product.advance U)}, vs C {repr (cmpU U factorRows)}"
def fp := finitePowerBlocks
#eval (fp 0, fp 1, fp 2)
#eval show1 "eps(z+omega^1..)" (emit z2 (weightDigits [(fp 1,1)]))
#eval show1 "eps(z+omega^2)" (emit z2 (weightDigits [(fp 2,1)]))
#eval show1 "eps(z+eps0)" (emit z2 (weightDigits [(rootZero,1)]))
#eval show1 "eps(z+1+z)" (emit (adv z2) (weightDigits [(z2,1)]))
#eval (List.range 5).map fun n => (dec (zs n), dec (Product.advance (zs n)))
#eval (List.range 4).map fun n => cmpU (zs n) (zs (n+1))
#eval (cmpU (adv (adv z2)) (zs 1), cmpU (emit (adv z2) (weightDigits [(z2,1)])) (zs 1), cmpU (emit z2 (weightDigits [(rootZero,1)])) (emit (adv z2) (weightDigits [(z2,1)])))
#eval (dec (z2 ++ (upgrade epsStep) (slot z2)), cmpU (z2 ++ (upgrade epsStep) (slot z2)) (zs 1))
#eval show1 "T2 placed omega" (z2 ++ Product.placed T2 (fp 1) (slot z2))
#eval show1 "T2 placed eps0" (z2 ++ Product.placed T2 rootZero (slot z2))
#eval (List.range 5).map fun n => cmpU (zs n) (z2 ++ Product.placed T2 (fp 1) (slot z2))
-- next closing
#eval show1 "z2+[3,4,5,8,9]" (z2 ++ [([3,4,5,8,9],2)])
#eval (List.range 5).map fun n => cmpU (zs n) (z2 ++ [([3,4,5,8,9],2)])
