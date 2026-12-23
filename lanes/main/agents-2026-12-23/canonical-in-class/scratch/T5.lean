import UniqMixed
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
def UO0 : Expr := .move 0 .seed .seed [(some .seed,omegaNote)]
def E2 : Expr := .move 0 .seed UO0 []
def X2 : Pat := tapeD (pureD E2)
def un0 (a b : ℕ) (X : Pat) : Pat := X.map (mapRow fun y => if y < 3 then y else if y = a then 3 else y-b)
def cand (X : Pat) (m l : ℕ) : Pat := match X[m]? with
  | none => []
  | some r => un0 (r.1.getD 3 0) (r.1.getD 4 0 - 4) ((X.drop m).take l)
def chkU (X : Pat) : ℕ × List ℕ × List (ℕ × List ℕ) :=
  let F := factorRows
  let B := epsStep 5
  let ms := (List.range (X.length+1)).filter fun m => (F.isPrefixOf (cand X m X.length))
  (X.length,ms,ms.map fun m => (m,(List.range (X.length+1-m)).filter fun l => (describe B (stem ++ cand X m l)).isSome))
#eval chkU (tapeD (pureD E2))
