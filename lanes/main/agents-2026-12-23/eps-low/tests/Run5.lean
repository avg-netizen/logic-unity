import RoadCrossRootEpsLowNames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary LogicUnity.CrossRepo.DotCrossRootIterEpsDigits LogicUnity.CrossRepo.DotCrossRootIterEpsCompile LogicUnity.CrossRepo.DotCrossRootGapEmit
def nm (U : Pat) : Option CutAddr := endpointQ (tapeFuel (stem++U).length) (stem++U)
def dec (U : Pat) : Bool := (nm U).isSome
def z2 : Pat := rootZero ++ [([3,4,5,7,8],2)]
def adv (U : Pat) := U ++ epsStep (slot U)
#eval (dec (initial z2), dec (Calc.ready z2), dec (initial (adv z2)))
#eval emit (adv z2) (weightDigits [(z2,1)])
#eval (List.range 12).map fun k => dec ((emit (adv z2) (weightDigits [(z2,1)])).take k)
#eval (dec (emit (adv z2) (weightDigits [(rootZero,1)])), dec (emit (adv z2) (weightDigits [(zetaTape,1)])))
#eval (dec (emit (adv (adv z2)) (weightDigits [(z2,1)])), dec (emit (adv z2 ++ feed2 (slot (adv z2))) (weightDigits [(z2,1)])))
/-- library over z2: one segment feed2 more -/
def lz (n : ℕ) : Pat := Product.sequence z2 (feed2 (slot z2)) n
#eval (List.range 5).map fun n => (dec (lz n), dec (Product.advance (lz n)))
#eval (List.range 4).map fun n => (dec (emit (lz (n+1)) (weightDigits [(z2,1)])), dec (Product.advance (emit (lz (n+1)) (weightDigits [(z2,1)]))))
#eval emit (lz 1) (weightDigits [(z2,1)])
