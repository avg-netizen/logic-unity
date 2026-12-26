import LogicUnity.CrossRepo.CodexCrossRootHarness

/-!
# CROSS-ROOT. A prime removed by the new structural split
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

open OutsideFour (oneRow)

def idleStart := oneRow ++ [four 3 4 5] ++ [four 3 5 6]
def cutPrime := stem ++ substitute idleStart (Product.advance atomRows)

theorem idleStart_weak : Weak idleStart ((ω:O)^(ω:O)) := row_weak false
theorem idleStart_del : Raw.case (stem++idleStart) = .del := by decide

theorem cutPrime_rank :
    Weak (substitute idleStart (Product.advance atomRows)) (ε_ (ε_ (0:O))) := by
  have t := weak_substitute idleStart_weak (by decide) (of_block firstEpsilon_block)
  have h : (ω:O)^(ω:O) < ε_ (0:O) :=
    ((opow_lt_opow_iff_right one_lt_omega0).mpr (omega0_lt_epsilon _)).trans_eq
      (omega0_opow_epsilon _)
  have e : ix ((ω:O)^(ω:O)) = 0 :=
    le_antisymm (RoadCrossRoot.NOrdE.lt_iff.mp h) zero_le
  rwa [e,if_neg (by decide),zero_add] at t

theorem cutPrime_split : SplitTape cutPrime := by
  refine ⟨2,idleStart,Product.advance atomRows,?_⟩
  rw [SplitAt,assembly_eps]
  exact ⟨rfl,by decide,weak_pre cutPrime_rank,Back.Pre.of firstEpsilon_block⟩

set_option maxHeartbeats 4000000 in
theorem cutPrime_out : ¬ Tail.OrdG cutPrime :=
  Tail.noG (k:=12) (by decide +kernel)


end LogicUnity.CrossRepo.CodexCrossRoot
