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
def Zw : Pat := closeAt Z (feed2 (slot Z) ++ [nodeRow (slot Z) (slot Z+2)])
#eval (Zw == P2 (fp 2) Z, Zw)
#eval (nm Z, nm Zw, nm (Product.advance Zw))
#eval (jp (Zw), jp (zc Zw), jp (Zw ++ Product.placed feed2 (fp 2) (slot Zw)))
