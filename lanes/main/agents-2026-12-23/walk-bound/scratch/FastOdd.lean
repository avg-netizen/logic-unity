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
def row (X : Pat) (n : ℕ) : Row × ℕ := X.getD (n-1) ([],0)
def pp (X : Pat) (n : ℕ) : ℕ := fromEnd (row X n).1 3
partial def anc (X : Pat) (n : ℕ) : List ℕ := if n = 0 then [0] else n :: anc X (pp X n)
def kind' (r : Row × ℕ) : String := if r.1.headD 0 = 0 then (if r.1.length = 6 then "node" else if r.1.length = 5 then "root" else "base")
  else match r.1.length, r.2 with | 4,1 => "K" | 5,2 => "F" | 6,3 => "S" | 7,3 => "V" | _,_ => "other"
def gap (X : Pat) (n : ℕ) : List ℕ := let r := row X n
  ((chainXs X (r.1.getD (r.2-1) 0) (r.1.getD r.2 0) (r.1.getD r.2 0)).drop 1).dropLast
def laws (X : Pat) : List String := ((List.range X.length).flatMap fun k =>
  let n := k+1; let r := row X n; let c := r.1.dropLast.dropLast; let a := c.getLastD 0; let κ := kind' r
  let I1 := n ≤ 2 || c.dropLast.all fun x => (anc X a).contains x
  let cut := c.map fun x => kind' (row X x)
  let adj := (c.zip (c.drop 1)).map fun x => decide (pp X x.2 = x.1)
  ((if I1 then [] else [s!"I1b fails"])) ++
  (if κ = "K" ∨ κ = "F" ∨ κ = "S" ∨ κ = "V" then [s!"{κ} core over rows {cut}, consecutive entries linked {adj}" ++ (if κ = "V" ∨ (κ = "K" ∧ (cut.getLastD "" = "F" ∨ cut.getLastD "" = "S")) then s!" distances {(c.map fun x => min 3 (n-x)).drop (c.length-2)}" else "")] else [])) ++
  (match X.getLast?, copied X with
   | some t, some C => if Raw.case X = .M then
        let gs := (List.range C.length).filterMap fun k => if k+1 ≥ X.length ∧ suitable (row C (k+1)).1 then some (kind' (row C (k+1)) ++ toString (gap C (k+1)).length) else none
        if (gs.any fun s => s ≠ "F0" ∧ s ≠ "V0" ∧ s ≠ "root0") then [s!"copy by {kind' t}: gaps {gs.eraseDups}"] else []
      else []
   | _, _ => [])
def one : IO Unit := do
  let xs := (sample 1 24 60 30) ++ (sample 2 34 60 10) ++ (bfs 11 9000 {} #[(famF 1).take 11] 0).toList
  for X in xs do for n in List.range (X.length+1) do
    let r := row X n; let c := r.1.dropLast.dropLast
    if kind' r = "K" ∧ (c.map fun x => kind' (row X x)) = ["F","S"] ∧ n - c.getLastD 0 ≥ 2 then
      let Y := X.take n
      IO.eprintln s!"{Y}"; IO.eprintln s!"kinds {Y.map kind'}"
      let mut Z := Y
      for _ in List.range 6 do
        match rawStep Z 0 with
        | some W => IO.eprintln s!" -> {W.length} rows, case {repr (Raw.case W)}, (length, step) from row {n}: {(W.drop (n-1)).map fun r => (r.1,r.2)}"; Z := W.take 40
        | none => pure ()
#eval one
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
