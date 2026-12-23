import WriteTape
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
def tst (w : Expr) := (guessT 3 40 (blkE w)).isSome
def tstL (w : Expr) := (leafG 3 (blkE w)).isSome
def U1 := mk0 [(some .seed,n1)]
#eval (blkE U1).length
#eval (tstL U1)
#eval (tstL (.move 0 U1 .seed []))
#eval (tstL (mk0 [(some .seed,omegaNote)]))
#eval (tstL (mk0 [(some .seed,omegaNote+n1),(some .seed,omegaNote),(some .seed, 0)]))
#eval (tstL (mk0 [(some .seed,powN omegaNote+n1),(some .seed,omegaNote),(some .seed, 0)]))
#eval (tstL (.move 0 U1 (.move 1 .seed .seed [(some .seed,omegaNote)]) [(some (mk0 []),n1),(some .seed,omegaNote)]))
#eval (tstL (mk0 [(none,n1)]))
#eval (tstL (.move 0 (mk0 [(none,n1)]) .seed []))
#eval (treeF 3 (blkE (.move 0 (mk0 [(none,n1)]) .seed []))).isSome
#eval (treeF 3 (blkE (mk0 [(none,n1)]))).isSome
#eval (List.range 6).map fun n => (leafG 3 (tapeD (.low (NONote.ofNat n)))).isSome
#eval (leafG 3 (tapeD (.low (powN omegaNote)))).isSome
#eval (leafG 3 (tapeD (.low (powN n1+n1)))).isSome
#eval (treeF 3 (tapeD (.low (powN omegaNote+n1)))).isSome
#eval (treeF 3 (tapeD (.low (powN omegaNote+powN n1)))).isSome
