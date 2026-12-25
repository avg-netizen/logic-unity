import LogicUnity.CrossRepo.RoadFiniteProofAudOrder
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
/-! Written by `text.py`: the library's parser on printed and on damaged tapes. -/
def rd (s : String) : Pat := (s.splitOn " ").filterMap fun r => match r.splitOn "/" with
  | [a, m] => some (((a.splitOn ".").filterMap String.toNat?), m.toNat!)
  | _ => none
def shw : Mixed → String
  | .seed => "s"
  | .raise t => "r" ++ shw t
  | .move p q d K w => "(" ++ shw p ++ shw q ++ "[" ++ String.join (List.ofFn fun i : Fin d => shw (K i)) ++ "]" ++ ".".intercalate (w.map toString) ++ ")"
#eval show IO Unit from do
  let s ← IO.FS.readFile "/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/finite-paper/scratch/tapes.txt"
  let mut i := 0
  for l in s.splitOn "\n" do
    if l ≠ "" then
      let V := rd l
      let c := if decide (Mixed.Normal.standard (epsStep 5) V) then "1" else "0"
      IO.println s!"parse {i} {match Mixed.Parse.decode (epsStep 5) V with | none => "-" | some p => shw p} {c}"
      i := i + 1
