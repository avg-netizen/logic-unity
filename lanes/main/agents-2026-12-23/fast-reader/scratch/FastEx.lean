import FastRead
import TreeEx

/-!
# CROSS-ROOT: tapes refuted by a kernel run of the reader with a memory

`clo6_out`: the first 6 rows of the closing over one step of stage 0. Kernel runs grow quickly in memory (7 GB at 8 rows), so longer tapes are
only run in the interpreter.
-/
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
/-- The closing over one step of stage 0: 22 rows. -/
def cloT : Tr := .row .cls sd ins0 (.one ins0)

theorem clo6_out : ¬ TreeBase (cloT.rows.take 6) := by rw [← readD_class]; decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
