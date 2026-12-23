import F3
import LogicUnity.CrossRepo.RoadCrossRootOpsQuot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.PointerCover.Stack
def kinds (P : Pat) := (P.map fun r => r.1.drop 3)
def firstLim (P : Pat) : Option (ℕ × Pat) := (List.range 30).findSome? fun k => if Raw.case (tie k P) = .limit then some (k,tie k P) else none
def callsAt (P : Pat) (n : ℕ) := (firstLim P).bind fun q => LogicUnity.CrossRepo.RawCallOrder.rawStep q.2 n
def showP (P : Pat) := (firstLim P).map fun q => (q.1,q.2.length,(List.range 3).map fun n => ((callsAt P n).map List.length))
#eval factorRows
#eval showP (stem++factorRows)
#eval firstLim (stem++factorRows)
#eval callsAt (stem++factorRows) 0
#eval ((family epsStep 0).length,(family epsStep 1).length)
#eval showP (family epsStep 0)
