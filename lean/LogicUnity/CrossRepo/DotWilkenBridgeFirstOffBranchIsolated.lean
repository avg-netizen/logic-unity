import LogicUnity.CrossRepo.DotWilkenBridgeAnchoredRoomReverse
import LogicUnity.CrossRepo.DotWilkenBridgeEarlyRestartHasExtraHosts
import LogicUnity.CrossRepo.DotWilkenBridgeRestartStrictArithWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstOffBranchIsolated
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point earlier_arithmetic_does_not_restart)
open DotWilkenBridgeAnchoredRoomReverse DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeResidualUsesEarlierWall DotWilkenBridgeEarlyRestartHasExtraHosts
open DotWilkenBridgeRestartStrictArithWall
open DotWilkenBridgeRestartCycleHostClassification
open DotWilkenBridgeBeforeFirstRestartBranch
open RnCanonicalValueLimit Proofs.N27 Proofs.N61
open Wilken2021W98RecursiveEmptyScopeKappa
open private normal_below_restart_exceeds_early_epsilon from LogicUnity.CrossRepo.DotWilkenBridgeEarlyRestartHasExtraHosts
noncomputable section
set_option maxHeartbeats 1850000

theorem ordinary_branch_closed_below_point {a : O} (E : IsEps a) (P : a<point)
    (C : ∀ z<a,∃ b,z<b ∧ b<a ∧ b∈Set.range G) : a∈Set.range G := by
  obtain ⟨j,_,J⟩ := normal_below_restart_exceeds_early_epsilon E P
  let i := sInf {j | a≤G j}
  have I : IsLeast {j | a≤G j} i := isLeast_csInf ⟨j,J.le⟩
  refine ⟨i,I.1.antisymm' ?_⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit i with Z|⟨v,S⟩|L
  · obtain ⟨b,_,B,k,rfl⟩ := C 0 (one_lt_of_eps E).pos
    exact (G_normal.monotone (Z.trans_le zero_le)).trans B.le
  · have vL : G v<a := lt_of_not_ge fun h=> (Order.lt_succ v).not_ge (S.symm ▸ I.2 h)
    obtain ⟨b,J',B,k,rfl⟩ := C (G v) vL
    have vk := G_normal.strictMono.lt_iff_lt.1 J'
    exact False.elim (B.not_ge ((show a≤G i from I.1).trans (G_normal.monotone (S.symm.trans_le (Order.succ_le_of_lt vk)))))
  · rw [G_normal.apply_of_isSuccLimit L]
    exact Ordinal.iSup_le fun v=>(lt_of_not_ge fun H=>v.2.not_ge (I.2 H)).le

def OffBranch (R : Rows) (a : O) : Prop :=
  a<FirstChartBeyondCycle R ∧ IsEps a ∧ muVal R a=a^ω ∧ a∉Set.range G

theorem least_off_branch_cycle_has_exact_residual_one {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (I : IsLeast {b | OffBranch R b} a) :
    lhVal a=a^ω+a*(a*ω+1)+1 ∧
    (∃ z<a,∀ b,z<b → b<a → IsEps b → muVal R b≠b^ω) ∧
    (trackingPair [] a).total<a^ω := by
  obtain ⟨B,E,M,Oa⟩ := I.1
  have P : a<point := B.trans_le (first_native_restart_le_point hR)
  have no : ¬ (∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ muVal R b=b^ω) := by
    intro C
    apply Oa
    refine ordinary_branch_closed_below_point E P fun z Z=>?_ 
    obtain ⟨b,Zb,Bb,Eb,Mb⟩ := C z Z
    refine ⟨b,Zb,Bb,?_⟩
    by_contra N
    exact Bb.not_ge (I.2 ⟨Bb.trans B,Eb,Mb,N⟩)
  have no2 : ¬Room R a 2 := by
    intro H
    have W : (1:O) ∈ canonicalRange 2 := by
      have n1 : (1:O)<A := (one_lt_of_eps E).trans (B.trans (firstChartBeyondCycle_spec hR).1.1)
      simpa only [lhVal_one] using (lhVal_mem n1)
    have T := canonical_room_successor_reflects_cofinally hR B E M one_pos W
      (by simpa only [one_add_one_eq_two] using H)
    exact no fun z Z=>by
      obtain ⟨b,Zb,Bb,Eb,Mb,_⟩ := T z Z
      exact ⟨b,Zb,Bb,Eb,Mb⟩
  obtain ⟨x,_,xp,Ew,S⟩ := ordinary_cycle_wall_residual_is_earlier_wall hR B E M
  have x1 : lhVal x=1 := ((Order.lt_add_one_iff).1 (by
    rw [one_add_one_eq_two]
    exact lt_of_not_ge fun H=>no2 ((S 2).2 H))).antisymm (one_le_iff_pos.2 xp)
  refine ⟨by rwa [x1] at Ew,?_,?_⟩
  · by_contra! C
    exact no C
  · have V : muBase 1 a<a^ω := by
      have N := earlier_arithmetic_does_not_restart E P
      apply N.lt_of_ne
      intro J
      obtain ⟨j,_,GJ⟩ := (exact_arithmetic_cycle_host_iff_G E P).1 J
      exact Oa ⟨j,GJ⟩
    exact repaired_wall_strict_below_cycle_roof E P V

#print axioms ordinary_branch_closed_below_point
#print axioms least_off_branch_cycle_has_exact_residual_one

/-- An early strict restart already forces a strictly earlier, isolated
disagreement, with a single native row-one edge witnessing the gap. -/
theorem early_restart_has_isolated_native_cycle_gap {R : Rows}
    (hR : presents (·≤2) false R) (H : FirstChartBeyondCycle R<point) :
    ∃ a, IsLeast {b | OffBranch R b} a ∧
      lhVal a=a^ω+a*(a*ω+1)+1 ∧ R 1 a (a^ω) ∧ (trackingPair [] a).total<a^ω := by
  have bp := (one_lt_of_eps (firstChartBeyondCycle_spec hR).1.2.1).pos
  obtain ⟨x,_,X,E,M,_,_,O⟩ := early_restart_forces_cofinal_off_G_mu_gap hR H 0 0 bp bp
  let a := sInf {b | OffBranch R b}
  have I : IsLeast {b | OffBranch R b} a := isLeast_csInf
    ⟨_,X,E,M,(fun ⟨j,J⟩=>O ⟨j,J⟩)⟩
  obtain ⟨W,_,S⟩ := least_off_branch_cycle_has_exact_residual_one hR I
  have aH := I.1.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have E' := I.1.2.1
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E'
  have C := (kappaVal_spec hR aA).2.1.1
  change R 1 (kappaVal R a) (lhVal a) at C
  rw [K] at C
  have A0 : a≤a^ω := (Ordinal.opow_one a).symm.trans_le
    ((isNormal_opow (one_lt_of_eps E')).monotone one_lt_omega0.le)
  exact ⟨a,I,W,(RnKappaIndex.laws hR).between C A0 (W.symm ▸ le_self_add.trans le_self_add),S⟩

#print axioms early_restart_has_isolated_native_cycle_gap
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstOffBranchIsolated
