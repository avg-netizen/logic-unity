import LogicUnity.CrossRepo.RoadCrossRootTool
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def rowsAt (i : Nat) : List (Row × Nat) :=
  ((List.range (2^i)).drop 1).flatMap fun m =>
    let s : Row := (List.range i).filter (fun x => m.testBit x) ++ [i,i+1]
    let n := s.length
    if n % 2 == 1 then [(s,(n-1)/2)] else if n == 4 then [(s,1)] else [(s,n/2),(s,n/2-1)]
def fOK (r : Row × Nat) : Bool := (r.1.all (3 ≤ ·) && decide (r.2+2 ≤ r.1.length)) || (r.1.take 3 == [0,1,2] && r.1.length == 6 && (r.1.drop 3).all (3 ≤ ·) && r.2 == 3)
def sh (r : Row × Nat) : String := toString r.1 ++ "/" ++ toString r.2
partial def go (N : Nat) (U : Pat) (cnt : IO.Ref Nat) : IO Unit := do
  let n := U.length + 3
  if n > 3 then
    cnt.modify (·+1)
    match Tool.reader.run U with
    | some (.low f) => IO.println s!"{n} wN {wN eC f.1} | {String.intercalate " " (U.map sh)}"
    | some (.idx _) => IO.println s!"{n} IDX | {String.intercalate " " (U.map sh)}"
    | none => pure ()
  if n < N then
    for r in rowsAt (n+1) do
      if fOK r then go N (U++[r]) cnt
def main (a : List String) : IO Unit := do
  let c ← IO.mkRef 0
  go (a[0]!.toNat!) [] c
  IO.println s!"count {← c.get}"
