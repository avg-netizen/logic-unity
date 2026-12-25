import RoadCrossRootEpsLowNames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary
def nm (U : Pat) : Option CutAddr := endpointQ (tapeFuel (stem++U).length) (stem++U)
def dec (U : Pat) : Bool := (nm U).isSome
def cmpU (U V : Pat) : Option Ordering := do cmpE epsStep (← nm U) (← nm V)
#eval epsStep 5
#eval (Product.advance rootZero).drop rootZero.length
def zeta2 : Pat := rootZero ++ [([3,4,5,7,8],2)]
#eval (Product.advance zeta2).drop zeta2.length
def up (U : Pat) : Pat := U ++ epsStep (slot U)
def ups : ℕ → Pat → Pat | 0,U => U | n+1,U => ups n (up U)
#eval (List.range 6).map fun n => (dec (ups n zeta2), dec (Product.advance (ups n zeta2)))
#eval (List.range 6).map fun n => (dec (ups n rootZero), dec (Product.advance (ups n rootZero)))
#eval ups 1 zeta2
