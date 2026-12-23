import UniqStay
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
def rowsE (i : ℕ) : List (List ℕ × ℕ) :=
  let k := i+4
  let ups := ((List.range (i+2)).map (·+3)).sublists.map fun s => s.filter (· < k) ++ [k,k+1]
  let ups := ups.dedup.flatMap fun s => ((List.range (s.length-2)).filter (0<·)).map fun l => (s,l)
  ups ++ ((List.range (i+1)).map fun a => nodeRow (a+3) k)
def words : ℕ → List Pat
  | 0 => [[]]
  | n+1 => (words n).flatMap fun U => (rowsE n).map fun r => U ++ [r]
def shD : Option Desc → String
  | none => "none"
  | some (.low f) => "low " ++ toString (repr f)
  | some (.idx c) => "idx"
def cd : Pat → String := fun U => toString (U.map fun r => (r.1.filter (2 < ·)).dropLast.dropLast.map (·) ++ [if r.1.head? = some 0 then 0 else r.2])

def lowLen (f : NONote) : ℕ := 3 + ((noteC f.1).map fun d => 2 + (cutW d.2.1).length).sum
#eval do
  let mut c := 0
  for U in words 5 do
    match leafG 8 U with
    | none => pure ()
    | some (.low f) => do
      c := c+1
      if 5 < lowLen f then IO.println s!"SHORT {cd U} {repr f} {lowLen f}"
    | some _ => IO.println s!"idx {cd U}"
  IO.println s!"{c}"
