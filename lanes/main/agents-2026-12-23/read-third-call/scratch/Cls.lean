import LogicUnity.CrossRepo.RoadCrossRootTool
/-! Which tapes in the output of `seven.cpp` are in the recursive class? The answer of the reader is proved (`Tool`); the list comes from the C++ program. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def row (s : String) : Row × Nat :=
  let p := s.splitOn ")"
  let r := ((p.getD 0 "").splitOn ",").map String.toNat!
  let e := p.getD 1 ""
  (r, if e.startsWith "/" then (e.drop 1).toString.toNat! else if r.length == 4 then 1 else (r.length-1)/2)
def tape (s : String) : Pat := ((s.trimAscii.toString.splitOn "(").drop 1).map row
def main (a : List String) : IO Unit := do
  let mut t : Array Nat := Array.replicate 40 0
  let mut bad := 0
  for l in ← IO.FS.lines a[0]! do
    let w := l.splitOn " | "
    let Q := tape (w.getD 0 "")
    let P := tape (w.getD 2 "")
    let q := match Raw.case P with | .M => M P | .del | .successor => some P.dropLast | _ => none
    if q != some Q then bad := bad+1
    match Tool.reader.run (Q.drop 3) with
    | none => pure ()
    | some D =>
      t := t.set! Q.length (t[Q.length]!+1)
      let k := match D with | .low f => s!"L {6+wN eC f.1}" | .idx _ => "from C on"
      let b := if Q.any (fun r => r.1.length ≥ 7) then "ROW OF 7" else ""
      IO.println s!"call {Q.length} rows (copy {w.getD 1 ""}), {k} {b}: {w.getD 2 ""}  =>  {w.getD 0 ""}"
  IO.println s!"in the class, by number of rows of the call: {(List.range 40).filterMap fun i => if t[i]! > 0 then some (i,t[i]!) else none}; lines where Lean finds another call: {bad}"
