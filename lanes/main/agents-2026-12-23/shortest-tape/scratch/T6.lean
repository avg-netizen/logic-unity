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
def L0 : Tr := .leaf (Product.advance atomRows) 0
def L1 : Tr := .leaf factorRows 8
def ss : Sp := .ins 0 (.src .seed) (.src .seed)
def ts : List (String × Expr) := [("[]",.move 0 .seed .seed []),("[0]",.move 0 .seed .seed [(none,0)]),("[0,0]",.move 0 .seed .seed [(none,0),(none,0)]),("[1]",.move 0 .seed .seed [(none,nOne)]),("[s]",.move 0 .seed .seed [(some .seed,0)])]
def nm (t : Tr) : String := match t.desc.bind asExpr with
  | none => "none"
  | some e => toString (ts.filterMap fun p => if eqE p.2 e then some p.1 else none)
#eval ts.map fun p => (p.1,(blkW p.2).length, nm (treeE p.2), (treeE p.2).rows.length)
#eval [L0,L1].map fun B => [Wd.one ss, .cat (.one ss) (.one ss), .sm ss (cutW 1) 0, .put ss (.src .seed)].map fun w => (nm (.row .opn B ss w),(Tr.row .opn B ss w).rows.length)
