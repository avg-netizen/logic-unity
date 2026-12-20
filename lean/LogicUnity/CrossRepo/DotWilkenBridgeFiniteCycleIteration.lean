import LogicUnity.CrossRepo.DotWilkenBridgeCycleNoGap

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteCycleIteration
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenBridgeCycleSeedIteration DotWilkenBridgeCycleNoGap
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeFirstSuccessorCycleExact (G_zero_eq_tau tau_le_any_earlier_exact_cycle
  first_successor_cycle_before_native_restart)
open DotWilkenBridgeFirstOffBranchIsolated (early_restart_has_isolated_native_cycle_gap)
open DotWilkenBridgeNativeCycleLimitRoom (idx_power)
open DotWilkenHeight RnCarlsonRow2Recurrence RnCarlsonRecurrence RnKappaRecursion
open AnswerCoreFirstChainThreshold
open Wilken2021 (IsEps one_lt_of_eps)
noncomputable section
set_option maxHeartbeats 3000000

private theorem omega_point : (ω:O)<point := by
  have H := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps point_eps)
  simpa only [opow_one, show (ω:O)^point=point from point_eps] using H

def OnlyOrdinaryBelow (R : Rows) (t : O) : Prop :=
  ∀ a<t, a<nativeChainIndex 1 → IsEps a → muVal R a=a^ω → a∈Set.range G

theorem ordinary_stage_bound_of_no_extras {R : Rows}
    (hR : presents (·≤2) false R) {t : O} (TP : t<point)
    (C : OnlyOrdinaryBelow R t) : t<FirstChartBeyondCycle R := by
  by_contra! B
  obtain ⟨a,I,_,_,_⟩ := early_restart_has_isolated_native_cycle_gap hR (B.trans_lt TP)
  obtain ⟨AB,E,M,N⟩ := I.1
  exact N (C a (AB.trans_le B) (AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)) E M)

theorem no_extra_cycle_through_seed_successor {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (S : CycleSeed R i)
    (C : OnlyOrdinaryBelow R (G i)) : OnlyOrdinaryBelow R (G (i+1)) := by
  intro a U AH E M
  rcases lt_trichotomy a (G i) with L|Eq|J
  · exact C a L AH E M
  · exact ⟨i,Eq.symm⟩
  · exact (U.not_ge (exact_cycle_after_seed_bounds_next_ordinary hR S AH E J M)).elim

theorem all_finite_ordinary_cycles {R : Rows}
    (hR : presents (·≤2) false R) (n : Nat) :
    G (n:O)<FirstChartBeyondCycle R ∧ Nonempty (CycleSeed R (n:O)) ∧
      OnlyOrdinaryBelow R (G (n:O)) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero] using (show G 0<FirstChartBeyondCycle R ∧ Nonempty (CycleSeed R 0) ∧
        OnlyOrdinaryBelow R (G 0) from
      ⟨(G_normal.strictMono zero_lt_one).trans (first_successor_cycle_before_native_restart hR),
        seed_at_initial_cycle hR,fun a L AH E M=>
          (L.not_ge ((G_zero_eq_tau).trans_le (tau_le_any_earlier_exact_cycle hR AH E M))).elim⟩)
  | succ n IH =>
    obtain ⟨_,⟨S⟩,C⟩ := IH
    have NC := no_extra_cycle_through_seed_successor hR S C
    have OP : (n:O)+1<point := by
      rw [←Nat.cast_succ]
      exact (natCast_lt_omega0 (n+1)).trans_le (omega_point.le)
    have GP := (G_normal.strictMono OP).trans_eq nextCheck_fixed
    have B := ordinary_stage_bound_of_no_extras hR GP NC
    simpa only [Nat.cast_succ] using And.intro B (And.intro (promote_seed_at_next_exact_cycle hR S B) NC)

theorem first_limit_ordinary_no_extras {R : Rows}
    (hR : presents (·≤2) false R) : OnlyOrdinaryBelow R (G ω) := by
  intro a L AH E M
  have Eω := G_normal.apply_of_isSuccLimit isSuccLimit_omega0
  rw [Eω] at L
  obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp L
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 j.2
  have C := (all_finite_ordinary_cycles hR n).2.2
  exact C a (J.trans_eq (congrArg G N)) AH E M

theorem first_limit_ordinary_before_restart {R : Rows}
    (hR : presents (·≤2) false R) : G ω<FirstChartBeyondCycle R := by
  apply ordinary_stage_bound_of_no_extras hR _ (first_limit_ordinary_no_extras hR)
  exact (G_normal.strictMono (omega_point)).trans_eq nextCheck_fixed

theorem first_limit_ordinary_exact_mu {R : Rows}
    (hR : presents (·≤2) false R) : muVal R (G ω)=(G ω)^ω := by
  have B := first_limit_ordinary_before_restart hR
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have E := G_eps ω
  have Lo := (idx_power E).symm.trans_le (G_admits_limit hR ω AH.le)
  refine Lo.antisymm' (le_of_not_gt fun H=>?_ )
  exact B.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨AH.trans (nativeChainIndex_lt_A 1),E,
    (idx_power E).trans_lt H⟩)

#print axioms all_finite_ordinary_cycles
#print axioms first_limit_ordinary_no_extras
#print axioms first_limit_ordinary_before_restart
#print axioms first_limit_ordinary_exact_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteCycleIteration
