import RoadCrossRootEpsLowNames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary
#eval factorRows
#eval zetaTape
#eval (List.range 5).map fun k => clips (stem++factorRows) (List.replicate k 7)
#eval (List.range 6).map fun k => (rawStep (stem++factorRows) k).map (·.drop 3)
def inC (f : ℕ) (U : Pat) : Bool := (endpointE epsStep f (stem++U)).isSome
#eval (inC 200 zetaTape, inC 200 (Calc.ready zetaTape), inC 200 (Product.advance zetaTape), inC 2000 (Product.advance zetaTape), inC 2000 (initial zetaTape))
