import UniqForm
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

def isNode (r : List ℕ × ℕ) : Bool := r.1.head? = some 0
open Compose.Tm in
def firstR (n : ℕ) (U : Pat) : String :=
  let ex := expo (pathLeaf epsStep n) U.length
  if U = rootZero then "zero" else
  if (pureAlt U).isSome then "pure" else if (selfAlt ex U).isSome then "self" else if (nextAlt ex U).isSome then "next" else
  if (firstSome (cutAt ex U) U.length).isSome then "cut" else if (pathLeaf epsStep n U).isSome then "leaf" else "none"
open Compose.Tm in
#eval do
  for n in [1,2,3,4,5] do
    let mut h : List (String × ℕ) := []
    let mut ln := 0
    let mut lf := 0
    let mut eq := 0
    for U in words n do
      match smallG 8 U with
      | none => pure ()
      | some f =>
        let s : String := firstR 8 U
        let old := h.foldl (fun (a : ℕ) (x : String × ℕ) => if x.1 = s then x.2 else a) 0
        h := (s,old+1) :: h.filter (fun (x : String × ℕ) => x.1 ≠ s)
        if nN f.1 = n then eq := eq+1
        if s = "leaf" then
          lf := lf+1
          if lf < 14 then IO.println s!"LEAF {n} {cd U} {repr f} {nN f.1}"
        if (expo (fun _ => none) (n+1) U).isNone then ln := ln+1
    IO.println s!"{n} {h} nested-leaf {ln} equal {eq}"
