import LogicUnity.CrossRepo.RoadCrossRootOpsCountStay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def parseRow (w : String) : List ℕ × ℕ := match w.splitOn "/" with
  | [a,b] => ((a.splitOn ",").map String.toNat!,b.toNat!)
  | _ => ([],0)
/-- stays; stable; stem with linked rows; the search for OrdA; isolated cuts -/
def main (_ : List String) : IO Unit := do
  for l in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if l.isEmpty then continue
    let w := l.splitOn " "
    let H := (w.drop 1).map parseRow
    let st := decide (H.take 3 = stem)
    IO.println s!"{w.headD ""} stays={Count.stays 12 4 H} stable={stableOK H} stem={st} linked={(H.drop 3).all formOK} search={repr (askB Count.leafAS 12 H)} cuts={(List.range H.length).filter (Count.cutAtB H)} {" ".intercalate (w.drop 3)}"
