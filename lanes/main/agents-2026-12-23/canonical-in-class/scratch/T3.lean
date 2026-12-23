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
def n1 : NONote := NONote.ofNat 1
def mk0 (s : Cnf) : Expr := .move 0 .seed .seed s
def ds (P : Pat) := (describe (epsStep 5) (stem ++ P)).isSome
def U1 := mk0 [(some .seed,n1)]
def UO := mk0 [(some .seed,omegaNote)]
def E1 : Expr := .move 0 UO .seed []
#eval (blkE U1).length
#eval (ds (blkE U1),ds (blkE (.move 0 U1 .seed [])))
#eval (ds (blkE UO),ds (blkW UO), (blkE UO).length,(blkW UO).length)
#eval (ds (blkE E1),ds (blkW E1), (blkE E1).length,(blkW E1).length)
#eval (cutOf omegaNote.1, cutW omegaNote.1)
#eval (ds (blkE (.move 0 .seed UO [])),ds (blkW (.move 0 .seed UO [])), (blkE (.move 0 .seed UO [])).length)
