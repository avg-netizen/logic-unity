import LogicUnity.CrossRepo.DotWilkenBridgeCappedSuccessorIteration

namespace LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryOmegaBlock
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenBridgeGenericSeededRank
open DotWilkenBridgeSeedFamilyExtension DotWilkenBridgePromotedTail DotWilkenBridgePromotedRank
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeFirstSuccessorCycleExact (G_zero_eq_tau tau_le_any_earlier_exact_cycle)
open DotWilkenBridgeFirstOffBranchIsolated (early_restart_has_isolated_native_cycle_gap)
open DotWilkenBridgeCycleSignedCell
open DotWilkenBridgePureLimitTail
open DotWilkenBridgeNativeCycleLimitRoom (idx_power)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence DotWilkenHeight
open RnKappaIndex (root root_mem root_le root_le_of laws)
open RnIndexOmegaOmega (idxBelow exists_lt_of_lt_idxBelow lt_root_of_canonical_lt
  succ_valueIndex_le_idxBelow idxBelow_lt_of_lt_root idxBelow_eq_root idxBelow_eq_valueIndex)
open RnCanonicalValueLimit (valueIndex)
open RnDepthTwo (opow_dvd_of_forall_lt opow_succ_dvd_of_cofinal Ex.reflect Ex.lift)
open RnSerialCalibration (rows2_rows1)
open RnTernaryVeblen (phiOmega00 sec)
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeDisjointRankReflection (Q)
open DotWilkenBridgeTailAtomLanguage (tail_head_dominates_old_terms)
open Wilken2021 (IsEps one_lt_of_eps)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point)
open DotWilkenBridgeFirstSuccessorCycleExact (G_one_lt_point)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le)

open DotWilkenBridgeCappedSeedRank DotWilkenBridgeCappedCycleNoGap
open DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open private omega_point from LogicUnity.CrossRepo.DotWilkenBridgeFiniteCycleIteration
open private native_exact_at_ordinary_before_restart from LogicUnity.CrossRepo.DotWilkenBridgeCycleSeedIteration
open DotWilkenBridgeCappedSuccessorIteration
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

theorem ordinary_block_finite_stages {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (P : i<point) (I : G i<FirstChartBeyondCycle R)
    (S0 : CappedCycleSeed R i) (C0 : OnlyOrdinaryBelow R (G i)) (n : Nat) :
    i+n<point ∧ G (i+n)<FirstChartBeyondCycle R ∧ Nonempty (CappedCycleSeed R (i+n)) ∧
      OnlyOrdinaryBelow R (G (i+n)) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,add_zero] using And.intro P (And.intro I (And.intro (show Nonempty (CappedCycleSeed R i) from ⟨S0⟩) C0))
  | succ n IH =>
    obtain ⟨OP,AB,⟨S⟩,Old⟩ := IH
    have OP' := (NativeMuFirstLevel.eps_limit point_eps (one_lt_of_eps point_eps).pos).add_one_lt OP
    have AP := (G_normal.strictMono OP').trans_eq nextCheck_fixed
    have Qual (a : O) (L : a<G ((i+(n:O))+1)) (C : ExactCycle R a) : a∈Set.range G := by
      rcases lt_trichotomy a (G (i+(n:O))) with LT|Eq|GT
      · exact Old a LT (C.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)) C.2.1 C.2.2
      · exact ⟨_,Eq.symm⟩
      · exact (L.not_ge (exact_cycle_after_capped_seed_bounds_next_ordinary hR S C GT)).elim
    have B : G ((i+(n:O))+1)<FirstChartBeyondCycle R := by
      by_contra! B
      obtain ⟨a,I,_,_,_⟩ := early_restart_has_isolated_native_cycle_gap hR (B.trans_lt AP)
      obtain ⟨BA,E,M,N⟩ := I.1
      exact N (Qual a (BA.trans_le B) ⟨BA,E,M⟩)
    have New : OnlyOrdinaryBelow R (G ((i+(n:O))+1)) :=
      fun a L _ E M=>Qual a L ⟨L.trans B,E,M⟩
    simpa only [Nat.cast_succ,add_assoc] using
      And.intro OP' (And.intro B (And.intro (promote_capped_seed_at_next_exact_cycle hR S B) New))

theorem ordinary_block_end_no_extras {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (P : i<point) (I : G i<FirstChartBeyondCycle R)
    (S : CappedCycleSeed R i) (C : OnlyOrdinaryBelow R (G i)) :
    OnlyOrdinaryBelow R (G (i+ω)) := by
  intro a L AH E M
  rw [G_normal.apply_of_isSuccLimit (Ordinal.isSuccLimit_add i isSuccLimit_omega0)] at L
  obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp L
  by_cases U : j.1 < i
  · exact C a (J.trans (G_normal.strictMono U)) AH E M
  · obtain ⟨k,K⟩ := exists_add_of_le (not_lt.1 U)
    have Lk : k<ω := (add_lt_add_iff_left _).1 (K.symm.trans_lt j.2)
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 Lk
    exact (ordinary_block_finite_stages hR P I S C n).2.2.2 a (J.trans_eq (congrArg G K)) AH E M

theorem ordinary_block_end_before_restart {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (P : i+ω<point) (I : G i<FirstChartBeyondCycle R)
    (S : CappedCycleSeed R i) (C : OnlyOrdinaryBelow R (G i)) :
    G (i+ω)<FirstChartBeyondCycle R := by
  exact ordinary_stage_bound_of_no_extras hR ((G_normal.strictMono P).trans_eq nextCheck_fixed)
    (ordinary_block_end_no_extras hR ((lt_add_of_pos_right _ omega0_pos).trans P) I S C)

theorem ordinary_exact_cycle_of_before_restart {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (B : G i<FirstChartBeyondCycle R) :
    ExactCycle R (G i) := ⟨B,G_eps _,native_exact_at_ordinary_before_restart hR B⟩

#print axioms ordinary_block_finite_stages
#print axioms ordinary_block_end_no_extras
#print axioms ordinary_block_end_before_restart
#print axioms ordinary_exact_cycle_of_before_restart
end
end LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryOmegaBlock
