import FastAll
import Std.Data.HashSet
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
/-- tapes of the cone of root 2 with at most `L` rows, breadth first by calls 0,1,2 and single cuts, at most `cap` of them -/
partial def bfs (L cap : ℕ) (seen : Std.HashSet String) (acc : Array Pat) (i : ℕ) : Array Pat :=
  if h : i < acc.size then
    if acc.size ≥ cap then acc else
    let P := acc[i]
    let cs := ((List.range 3).filterMap fun m => (rawStep P m).map (·.take L)) ++ (if 4 < P.length then [P.dropLast] else [])
    let (seen,acc) := cs.foldl (fun (x : Std.HashSet String × Array Pat) Q =>
      let k := toString Q
      if Q.length < 4 ∨ x.1.contains k then x else (x.1.insert k,x.2.push Q)) (seen,acc)
    bfs L cap seen acc (i+1)
  else acc
/-- for each number of rows: the prefix with the most different next rows -/
def one : IO Unit := do
  let i := ((← IO.getEnv "TAPE").bind String.toNat?).getD 0
  let xs := (bfs i 20000 {} #[(famF 2).take i] 0).toList
  IO.eprintln s!"{xs.length} tapes"
  let ys := xs.flatMap fun X => (List.range (X.length-3)).map fun k => X.take (k+4)
  let m : Std.HashMap String (Std.HashSet String) := ys.foldl (fun m Y =>
    let k := toString Y.dropLast
    m.insert k ((m.getD k {}).insert (toString (Y.getLast?)))) {}
  for n in List.range (i+1) do
    let zs := (ys.filter fun Y => Y.length = n+1).map fun Y => toString Y.dropLast
    let b := zs.foldl (fun (a : ℕ × String) k => let c := (m.getD k {}).size; if a.1 < c then (c,k) else a) (0,"")
    if 0 < b.1 then
      IO.eprintln s!"prefix {n} rows: most next rows {b.1} after {b.2}"
      if n ≥ i-2 then IO.eprintln s!"   {(m.getD b.2 {}).toList}"
#eval one
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
