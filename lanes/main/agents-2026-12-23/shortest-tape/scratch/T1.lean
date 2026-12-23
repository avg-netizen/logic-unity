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
#eval (List.range 5).map fun i => (rowsE i).length
#eval do
  for n in [1,2,3] do
    for U in words n do
      match leafG 8 U with
      | none => pure ()
      | some D => IO.println s!"{n} {toString U} {shD (some D)}"
def L0 : Tr := .leaf (Product.advance atomRows) 0
def sD : Expr := .seed
def w1 : Expr := .move 0 .seed .seed [(none,NONote.ofNat 1)]
/-- the move over the small base -/
def t1 : Tr := .row .opn L0 (.ins 0 (.src .seed) (.src .seed)) (.sm (.ins 0 (.src .seed) (.src .seed)) (cutW 1) 0)
#eval (t1.rows.length,(blkW w1).length, (t1.desc.bind asExpr).map (eqE · w1))
#eval (List.range 1).map fun _ => (smallTower 1, rootZero, Src.im4 epsStep (.mv .seed .seed) |>.length, (blkW (.move 0 .seed .seed [])).length)
