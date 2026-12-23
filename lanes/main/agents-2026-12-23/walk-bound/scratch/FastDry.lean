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
/-- random walks: restart from the root, cut to L -/
partial def rnd (L : ℕ) : ℕ → ℕ → Pat → List Pat → List Pat
  | 0, _, _, acc => acc
  | f+1, s, P, acc =>
    let s := (s*1103515245+12345) % 2147483648
    let r := s / 65536
    let Q? := if r % 5 = 0 ∧ 6 < P.length then some (P.take (P.length-1-(r/5)%3)) else rawStep P ((r/5) % 2)
    match Q? with
    | none => acc
    | some Q => let Q := Q.take L; if Q.length < 6 then acc else rnd L f s Q (Q::acc)
def sample (root L steps seeds : ℕ) : List Pat := (List.range seeds).flatMap fun s =>
  let R := famF root
  (List.range R.length).flatMap fun k => if 6 ≤ k then rnd L steps (s*7919+k*31+17) (R.take (k+1)) [R.take (k+1)] else []
def one : IO Unit := do
  for i in [0,1,2,3,5,8] do
    let R := famF i
    let kinds := (R.map fun r => (r.1.length,r.2)).eraseDups
    IO.eprintln s!"root {i}: {R.length} rows, (length, step): {kinds}"
  for i in [1,2,3] do
    let xs := sample i 30 60 14
    let ms := xs.filter fun X => Raw.case X = .M
    let wet := ms.filter fun X => M X ≠ copied X
    IO.eprintln s!"root {i}: {xs.length} tapes, {ms.length} transient, {wet.length} with a completion that changes rows"
    for x in wet.take 2 do IO.eprintln s!"  {x}"; IO.eprintln s!"  copied {copied x}"; IO.eprintln s!"  M {M x}"
    IO.eprintln s!"  (length, step): {(xs.flatMap fun X => (X.map fun r => (r.1.length,r.2)).eraseDups).eraseDups}"
  let xs := (bfs 10 20000 {} #[(famF 2).take 10] 0).toList
  let ms := xs.filter fun X => Raw.case X = .M
  IO.eprintln s!"bfs: {xs.length} tapes, {ms.length} transient, {(ms.filter fun X => M X ≠ copied X).length} wet"
#eval one
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
