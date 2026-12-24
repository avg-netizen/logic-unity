import LogicUnity.CrossRepo.RoadMixedRowsDef
open LogicUnity.CrossRepo.MixedRows LogicUnity.TrackA LogicUnity.TrackA.Raw
def pRow (s : String) : Row × ℕ := match s.splitOn ":" with
  | [a, m] => (((a.splitOn ",").map String.toNat!), m.toNat!)
  | _ => ([], 0)
def sLab : Lab → String | .n => "n" | .nc => "nc" | .nb => "nb" | .a => "a" | .k => "k" | .g => "g" | .b => "b" | .c => "c"
def main (as : List String) : IO Unit := do
  let ts ← IO.FS.lines (as[0]!)
  let ss ← IO.FS.lines (as[1]!)
  let mut bad := 0
  for (t, s) in ts.zip ss do
    let X := read (List.replicate 3 ([], 0) ++ (t.splitOn ";").map pRow)
    if " ".intercalate (X.map fun p => s!"{p.1},{sLab p.2}") ≠ s then bad := bad + 1
  IO.println s!"tapes {ts.size} lists {ss.size} differences {bad}"
