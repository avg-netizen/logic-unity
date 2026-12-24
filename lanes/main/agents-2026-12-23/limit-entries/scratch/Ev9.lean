import LogicUnity.CrossRepo.RoadCrossRootOrdETest
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.TrackA.Raw LogicUnity.TrackA
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
set_option linter.all false
def Bi : Bl := .row seedB (.st (.ins 0 seedB seedB))
/-- The test of `OrdE` (C) on call 0 of the 24-row wide tape. -/
def main (_ : List String) : IO Unit := do
  let o ← IO.getStdout
  let P := (base ++ [([0,1,2,3,4],2)]) ++ Bi.rows
  match LogicUnity.CrossRepo.RawCallOrder.rawStep P 0 with
  | none => IO.println "none"
  | some Q =>
    let t0 ← IO.monoMsNow
    for k in [4,6,8,9,10,11,12,13,14] do
      let r := OrdETest.inET k Q
      let w := match r with | some true => "in" | some false => "out" | none => "no answer"
      IO.println s!"budget {k}: {w} {(← IO.monoMsNow) - t0} ms"; o.flush
      if r.isSome then break
