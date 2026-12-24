import RoadMixedRowsDef
open LogicUnity.CrossRepo.MixedRows LogicUnity.TrackA LogicUnity.TrackA.Raw

def pRow (s : String) : Row × ℕ :=
  match s.splitOn ":" with
  | [a, m] => (((a.splitOn ",").map String.toNat!), m.toNat!)
  | _ => ([], 0)
def pTape (s : String) : Pat := List.replicate 3 ([], 0) ++ (s.splitOn ";").map pRow
def sLab : Lab → String | .n => "n" | .nc => "nc" | .nb => "nb" | .a => "a" | .k => "k" | .g => "g" | .b => "b" | .c => "c"
def out (X : List (ℕ × Lab)) : String := " ".intercalate (X.map fun p => s!"{p.1},{sLab p.2}")
def mainT (as : List String) : IO Unit := do
  let ts ← IO.FS.lines (as[0]!)
  let ss ← IO.FS.lines (as[1]!)
  let mut bad := 0
  let mut n := 0
  for (t, s) in ts.zip ss do
    n := n + 1
    if out (read (pTape t)) ≠ s then
      bad := bad + 1
      if bad ≤ 3 then IO.println s!"tape {n}\n lean {(out (read (pTape t))).take 300}\n skel {s.take 300}"
  IO.println s!"tapes {n} differences {bad}"
