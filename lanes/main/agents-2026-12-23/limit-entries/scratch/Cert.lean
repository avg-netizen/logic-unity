import LogicUnity.CrossRepo.RoadCrossRootOrdETest
/-! Search for a finite list of blocks and words that refutes membership in `OrdE` (a program; its output is checked in Lean elsewhere). -/
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.TrackA.Raw LogicUnity.TrackA
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm LogicUnity.CrossRepo.BOPath.Above.Product
open OrdETest Back
set_option linter.all false
abbrev P' := LogicUnity.TrackA.Raw.Pat
structure CTab where
  b : Std.HashMap P' Bool := {}
  w : Std.HashMap (P' × P') Bool := {}
  nb : Array P' := #[]
  nw : Array (P' × P') := #[]
abbrev Me := StateM CTab
mutual
/-- `true`: refuted. -/
partial def refB (U : P') : Me Bool := do
  if let some r := (← get).b.get? U then return r
  let r ← go U
  modify fun s => {s with b := s.b.insert U r, nb := if r then s.nb.push U else s.nb}
  return r
partial def go (U : P') : Me Bool := do
  if !preB U then return true
  if OrdETest.lfT U then return false
  for i in List.range U.length do
    if 0 < i then
      let A := U.take i
      let V := U.drop i
      let s ← get
      if s.w.get? (A,V) == some true || s.b.get? A == some true then continue
      if ← refW A V then continue
      if ← refB A then continue
      return false
  match next5 U with
  | none => return true
  | some W => refB W
partial def refW (A V : P') : Me Bool := do
  if let some r := (← get).w.get? (A,V) then return r
  let r ← goW A V
  modify fun s => {s with w := s.w.insert (A,V) r, nw := if r then s.nw.push (A,V) else s.nw}
  return r
partial def goW (A V : P') : Me Bool := do
  if V = [BOGainMultiplication.stub (slot A)] then return false
  for p in [0,1] do
    let X := unlayer p A.length V
    if V ≠ [] ∧ V = relabel p A.length X then if !(← refB X) then return false
  if isCap (slot A) V then if !(← refW A V.dropLast) then return false
  if isLap (slot A) V then if !(← refW A V.dropLast.dropLast) then return false
  for i in List.range V.length do
    if 0 < i then
      let s ← get
      if s.w.get? (A,V.take i) == some true || s.w.get? (A++V.take i,V.drop i) == some true then continue
      if ← refW A (V.take i) then continue
      if ← refW (A++V.take i) (V.drop i) then continue
      return false
  return true
end
/-- Keep what is needed from the first block. -/
partial def main (_ : List String) : IO Unit := do
  let P := (base ++ [([0,1,2,3,4],2)]) ++ (Bl.row seedB (.st (.ins 0 seedB seedB))).rows
  match RawCallOrder.rawStep P 0 with
  | none => IO.println "none"
  | some Q =>
    let (r,t) := (refB (Q.drop 3)).run {}
    IO.println s!"refuted: {r}; blocks {t.nb.size} (all {t.b.size}), words {t.nw.size} (all {t.w.size}); longest block {(t.nb.map (·.length)).foldl max 0}, longest word tape {(t.nw.map fun x => x.1.length+x.2.length).foldl max 0}"
    let bs := t.nb.toList
    let ok := t.nw.toList.map fun (A,V) => bs.findIdx fun U => decide (U.take A.length = A ∧ (U.drop A.length).take V.length = V)
    IO.println s!"{ok.filter (· ≥ bs.length) |>.length} words are no slices; block of each: {ok.eraseDups}"
    let row (k i : ℕ) : List ℕ := (t.nw.toList.zip ok).filterMap fun ((A,V),k') => if k' = k ∧ A.length = i then some V.length else none
    let tab := (List.range bs.length).map fun k => (List.range 27).map fun i => row k i
    IO.FS.writeFile "cert.txt" s!"{bs}\n{tab}\n"
