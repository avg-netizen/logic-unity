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

def sO : Expr → Option Src
  | .seed => some .seed
  | .move 0 u v [] => (sO u).bind fun p => (sO v).bind fun q =>
      if (Src.mv p q).lv4.isSome && eqE (form (Src.mv p q).term) (.move 0 u v []) then some (.mv p q) else none
  | _ => none
#eval show IO Unit from do
  let ss : List Src := [.seed,.mv .seed .seed]
  let s2 := ss ++ ss.flatMap fun p => ss.map fun q => Src.mv p q
  let s3 := s2 ++ s2.flatMap fun p => s2.map fun q => Src.mv p q
  for p in s3 do
    if p.lv4.isSome then
      let w := form p.term
      let b := (Src.im4 epsStep p).length
      match sO w with
      | none => IO.println s!"none {b} {(blkW w).length}"
      | some q => IO.println s!"{decide (p = q)} {b} {(Src.im4 epsStep q).length} {(blkW w).length} "
