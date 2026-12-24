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
-- Z of the note eps-low: same rank as zetaTape, ε-jump in the cone
def Z : Pat := rootZero ++ [([3,4,5,7,8],2)]
#eval (match nm1 Z,nm1 DotCrossRootIterEpsLibrary.zetaTape with | some i,some j => repr (cmpE epsStep i j) | a,b => s!"{a.isSome} {b.isSome}")
#eval ((nm1 (Product.advance Z)).isSome)
-- first the short ones
#eval (((List.range 1200).foldl (fun (l : List (ℕ × Pat)) k => let U := EpsLow.zetaTab k; if l.any (·.2 == U) then l else (k,U)::l) []).reverse)
