import LogicUnity.CrossRepo.RoadCrossRootLimitEntriesNames
/-! The call of a wide block of 24 rows. Evaluations. -/
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.TrackA.Raw LogicUnity.TrackA LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
set_option linter.all false
def Bi : Bl := .row seedB (.st (.ins 0 seedB seedB))
def main (_ : List String) : IO Unit := do
  let o ← IO.getStdout
  let P := (base ++ [([0,1,2,3,4],2)]) ++ Bi.rows
  match LogicUnity.CrossRepo.RawCallOrder.rawStep P 0 with
  | none => IO.println "none"
  | some Q =>
    IO.println s!"{Q.length} {repr Q}"; o.flush
    let t0 ← IO.monoMsNow
    IO.println s!"wide {Count.wideKB (Q.drop 3)} {(← IO.monoMsNow) - t0}"; o.flush
    IO.println s!"leafBF {Wide.leafBF (Q.drop 3)} {(← IO.monoMsNow) - t0}"; o.flush
    for k in [10,12,14,17,20,24,30,40] do
      IO.println s!"inJ {k}: {repr (Entry.inJ k Q)} {(← IO.monoMsNow) - t0}"; o.flush
