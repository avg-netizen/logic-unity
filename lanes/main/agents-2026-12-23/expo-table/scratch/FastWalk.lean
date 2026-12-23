import FastAll
import TreeEx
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
def tm (s : String) (f : Unit → String) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); IO.eprint s!"{s}: {b}"; let u ← IO.monoMsNow; IO.eprintln s!", {u-t} ms"
/-- steps of the digit descent -/
def dcount (lt : List Step → Bool) (b : ℕ) : ℕ → DState → ℕ
  | 0, _ => 0
  | f+1, s => match dstep lt b s with
    | none => 1
    | some (.inl t) => dcount lt b f t + 1
    | some (.inr _) => 1
def meas (X : Pat) : Option (ℕ × ℕ × ℕ × ℕ) := (endF 100000 X).map fun i =>
  let n := i.1+1; let A := famF i.1; let B := famF n
  (X.length,i.1,i.2.length,dcount (fun ss => cscanE (i.2.length+ss.length) A B i.2 ss) 100000 100000 ⟨[],[],ceilF n⟩)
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
def navC : ℕ → Pat → Pat → ℕ → ℕ
  | 0, _, _, k => k
  | f+1, P, X, k => if P = X then k else match navTStep 40 P X with
    | none => k
    | some s => match cstep P s with
      | none => k
      | some R => navC f R X (k+1)
/-- the most steps of the navigator (stopped at 3000) for each number of rows -/
def one : IO Unit := do
  let i := ((← IO.getEnv "TAPE").bind String.toNat?).getD 0
  let xs := (bfs i 6000 {} #[(famF 2).take i] 0).toList
  IO.eprintln s!"{xs.length} tapes"
  for n in List.range (i+1) do
    if 4 ≤ n then
      let ys := xs.filter fun X => X.length = n
      let b := ys.foldl (fun (a : ℕ × Pat) X => let k := navC 3000 (famF (rootG X X.length 0)) X 0; if a.1 < k then (k,X) else a) (0,[])
      IO.eprintln s!"rows {n}: {ys.length} tapes, most steps {b.1}, at skeleton {b.2.map Prod.snd}"
#eval one
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
