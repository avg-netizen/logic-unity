import LogicUnity.CrossRepo.RoadCrossRootEpsTabNames
import LogicUnity.CrossRepo.RoadCrossRootEpsNext
import LogicUnity.CrossRepo.RoadCrossRootEpsZetaNames
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab LogicUnity.CrossRepo.BOPath.Above
open LogicUnity.CrossRepo.BOPath.Above.Product (epsStep factorRows)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (tabS nameCl)
def tb := aboveCoreTab epsStep
def nextU := LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext.nextU
def st : Pat := LogicUnity.CrossRepo.BOPath.Above.Product.stem
def nm1 (U : Pat) := (List.range 25).firstM fun f => endpointE epsStep f (st++U)
-- the first different entries of the table below ζ₀
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta
def cm (U V : Pat) : String := match nm1 U,nm1 V with | some i,some j => s!"{repr (cmpE epsStep i j)}" | _,_ => "none"
-- entries at (n,j) and the name of 1 (the stem)
def one : CutAddr := (0,[Walk.Step.cut 3])
def at1 (n j : ℕ) : Option Pat := (List.range 25).firstM fun f => let U := zetaOmTab (Nat.pair n (Nat.pair j (Nat.pair f (Encodable.encode one)))); if U == rootZero then none else some U
#eval (List.range 16).map fun f => (nm1 (zblk 0)).isSome && (endpointE epsStep f (st++zblk 0)).isSome
#eval (at1 0 0)
#eval (at1 0 0).map (cm (Product.advance (zblk 0)))
#eval (cm (zblk 0) DotCrossRootIterEpsLibrary.zetaTape,cm (zblk 0) factorRows)
