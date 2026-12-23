import LogicUnity.CrossRepo.RoadCrossRootOpsCountForm
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def parseRow (w : String) : List ℕ × ℕ := match w.splitOn "/" with
  | [a,b] => ((a.splitOn ",").map String.toNat!,b.toNat!)
  | _ => ([],0)
def sh (P : Pat) : String := " ".intercalate (P.map fun r => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
def an : Option Bool → String | none => "?" | some true => "in" | some false => "out"
/-- arguments: depth. First word of a line: 1 = has a covered longer tape in the census -/
def main (a : List String) : IO Unit := do
  let k := (a.headD "12").toNat!
  for l in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if l.isEmpty then continue
    let w := l.splitOn " "
    let H := (w.drop 1).map parseRow
    let F := Count.completed H
    let ln := fun P : Pat => decide (P.take 3 = stem) && (P.drop 3).all formOK
    IO.println s!"{w.headD ""} stable={stableOK H} stays={Count.stays k 5 H} holds={Count.holds k 5 H} H={an (askB Count.leafAS k H)} linked={ln H} F={an (askB Count.leafAS k F)} Flinked={ln F} Fstays={Count.stays k 5 F} | {sh (H.drop 2)} | {sh (F.drop 2)}"
    (← IO.getStdout).flush
