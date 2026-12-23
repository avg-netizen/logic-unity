import LogicUnity.CrossRepo.RoadCrossRootOpsCountStay
import LogicUnity.CrossRepo.RoadCrossRootTool
/-! All covered tapes with five rows whose calls number at most LIMIT, with functions of the library: `Count.walk` to the base (`walk_in`), or `walk` to the end and
 `askB leafCS` there (`inC_yes`, `Cls.back`). Input: lines `end calls tape -> end tape`. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def parseRow (w : String) : List ℕ × ℕ := match w.splitOn "/" with
  | [a,b] => ((a.splitOn ",").map String.toNat!,b.toNat!)
  | _ => ([],0)
def main (_ : List String) : IO Unit := do
  let mut z := 0; let mut l := 0; let mut bad := 0
  for s in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if s.isEmpty then continue
    let [a,e] := s.splitOn " -> " | throw (IO.userError s)
    let w := a.splitOn " "
    let P := (w.drop 2).map parseRow
    let n := (w.getD 1 "").toNat!
    let E := if w.headD "" = "z" then base else (e.splitOn " ").map parseRow
    let ok := OmegaLinedSeeds.patternSyntax P && Count.walk E n P && (E = base || askB Count.leafCS 60 E = some true)
    if !ok then
      bad := bad+1; IO.println s!"not confirmed: {s}"
    else if E = base then z := z+1 else l := l+1
    if (z+l) % 200 = 0 then (← IO.getStdout).flush
  IO.println s!"confirmed: {z} to the base, {l} by the end of the calls; not confirmed {bad}"
