import LogicUnity.CrossRepo.RoadCrossRootEpsTabNames
import LogicUnity.CrossRepo.RoadCrossRootEpsNext
import LogicUnity.CrossRepo.RoadCrossRootEpsLowNames
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab LogicUnity.CrossRepo.BOPath.Above
open LogicUnity.CrossRepo.BOPath.Above.Product (epsStep factorRows)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (tabS nameCl)
def tb := aboveCoreTab epsStep
def nextU := LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext.nextU
def st : Pat := LogicUnity.CrossRepo.BOPath.Above.Product.stem
def nm1 (U : Pat) := (List.range 25).firstM fun f => endpointE epsStep f (st++U)
-- the first different entries of the table below ζ₀
-- entries of the table below ζ₀ at the names of 1 (stem), of ε₀ (rootZero), of ε_(ε₀)
def low (i : CutAddr) : Option Pat := (List.range 25).firstM fun f => let U := EpsLow.zetaTab (Nat.pair f (Encodable.encode i)); if U == rootZero then none else some U
def cm (U V : Pat) : String := match nm1 U,nm1 V with | some i,some j => s!"{repr (cmpE epsStep i j)}" | _,_ => "none"
def e1 := (nm1 []).bind low
def e2 := (nm1 rootZero).bind low
#eval nm1 []
#eval e1
#eval e2
#eval (e1.map (cm rootZero),e1.bind fun U => e2.map (cm U),e2.map fun U => cm U factorRows)
-- the entry at the name of 1 is the ε-jump of the block of ε₀ in rank
#eval e1.map (cm (Product.advance rootZero))
