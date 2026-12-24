import LogicUnity.CrossRepo.RoadCrossRootTool
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def rd (s : String) : Pat := (s.splitOn " ").map fun r => match r.splitOn "/" with
  | [a,b] => ((a.splitOn ",").map String.toNat!,b.toNat!)
  | _ => ([],0)
/-- For every tape of the file: is it an assembled block (any rank)? -/
def main (a : List String) : IO Unit := do
  let ls := (← IO.FS.readFile a[0]!).splitOn "\n" |>.filter (· ≠ "")
  let mut n := 0; let mut y := 0
  for l in ls do
    let U := rd l
    n := n+1
    if (expoP (rowsFuel U.length) U).1.isSome then
      y := y+1; IO.println s!"assembled: {l}"
  IO.println s!"tapes {n} assembled {y}"
