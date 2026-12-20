import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartComparison
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakExactSet

namespace LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartArithmetic
open DotWilkenBridgeUniformRestartComparison
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeWeakCycleOrder DotWilkenBridgeTransfiniteWeakOrder
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2600000

private def prefixIso (f : O→O) (F : StrictMono f) {i : O} (P : O→Prop)
    (R : ∀ b≤f i,P b ↔ b∈Set.range f) :
    Set.Iio (i+1) ≃o {b : O // b≤f i ∧ P b} :=
  { toEquiv := Equiv.ofBijective
      (fun (j : Set.Iio (i+1)) => ⟨f j.1,F.monotone (Order.lt_add_one_iff.1 j.2),
        (R _ (F.monotone (Order.lt_add_one_iff.1 j.2))).2 ⟨_,rfl⟩⟩)
      ⟨fun _ _ Q=>Subtype.ext (F.injective (congrArg Subtype.val Q)),
       fun b=>by
         obtain ⟨j,J⟩ := (R b.1 b.2.1).1 b.2.2
         exact ⟨⟨j,Order.lt_add_one_iff.2 (F.le_iff_le.1 (J.le.trans b.2.1))⟩,Subtype.ext J⟩⟩
    map_rel_iff' := fun {_ _}=>F.le_iff_le }

theorem range_branch_next_iff_fixed (n : ℕ) (a : O) :
    a∈Set.range (branch (n+1)) ↔ branch n a=a := by
  constructor
  · rintro ⟨i,rfl⟩
    exact branch_fixed_by_earlier (Nat.lt_succ_self _) i
  · intro X
    apply (mem_range_veblenWith G_normal (by simp)).2
    intro j J
    rcases (Order.lt_add_one_iff.1 (by simpa only [Nat.cast_succ] using J)).lt_or_eq with L|rfl
    · have N : (n:O)≠0 := (zero_le.trans_lt L).ne'
      exact (mem_range_veblenWith G_normal N).1 (show a∈Set.range (veblenWith G (n:O))
        from ⟨a,X⟩) j L
    · exact X

theorem first_phase_is_strict {R : Rows} (hR : presents (·≤2) false R) (a : O) :
    PhaseCycle R 0 a ↔ StrictCycle R a := by
  refine ⟨phase_cycle_strict,fun S=>?_⟩
  obtain ⟨AH,E,M⟩ := S
  have H := restart_index_admitted hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E M
  exact ⟨AH,E,by simpa only [phaseIndex,phaseExp,Nat.cast_zero,add_zero,restartIndex] using H⟩

theorem finite_native_phase_exactly_arithmetic_if_weak_order_exact {R : Rows}
    (hR : presents (·≤2) false R) {B : O} (BH : B≤nativeChainIndex 1)
    (Weak : ∀ a≤B,WeakCycle R a ↔ a∈Set.range G) :
    ∀ (n : ℕ) (a : O),a≤B → (PhaseCycle R n a ↔ a∈Set.range (branch (n+1))) := by
  intro n
  induction n with
  | zero =>
    intro a A
    refine ⟨fun P=>?_,fun P=>?_⟩
    · obtain ⟨H,E,S⟩ := (first_phase_is_strict hR a).1 P
      have W : WeakCycle R a := ⟨H,E,S.le⟩
      obtain ⟨i,rfl⟩ := (Weak a A).1 W
      let e := prefixIso G G_normal.strictMono (WeakCycle R) (fun b B=>Weak b (B.trans A))
      let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
      have X := (weak_cycle_strict_iff_position_eq_base hR e.symm (e j)).1 S
      rw [e.symm_apply_apply] at X
      have I : i=G i := X
      apply (range_branch_next_iff_fixed 0 (G i)).2
      rw [←I]
      simpa only [branch,Nat.cast_zero,veblenWith_zero] using I.symm
    · obtain ⟨i,rfl⟩ := P
      exact phase_cycle_at_all_arithmetic_branch_sites hR 0 i (A.trans BH)
  | succ n IH =>
    intro a A
    refine ⟨fun P=>?_,fun P=>?_⟩
    · obtain ⟨i,rfl⟩ := (IH a A).1 (phase_cycle_lower P)
      let e := prefixIso (branch (n+1)) (branch_normal _).strictMono (PhaseCycle R n)
        (fun b B=>IH b (B.trans A))
      let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
      have L := (phase_next_iff_index_lt hR ((A.trans BH).trans_lt (nativeChainIndex_lt_A 1))
        P.2.1).1 P.2.2
      have X := (phase_cycle_overshoot_iff_position_eq_base hR e.symm (e j)).1 L
      rw [e.symm_apply_apply] at X
      have I : i=branch (n+1) i := X
      apply (range_branch_next_iff_fixed (n+1) (branch (n+1) i)).2
      rw [←I]
      exact I.symm
    · obtain ⟨i,rfl⟩ := P
      exact phase_cycle_at_all_arithmetic_branch_sites hR (n+1) i (A.trans BH)

theorem any_extra_finite_restart_requires_an_extra_native_weak_carrier {R : Rows}
    (hR : presents (·≤2) false R) {a : O} {n : ℕ}
    (P : PhaseCycle R n a) (X : a∉Set.range (branch (n+1))) :
    ∃ b≤a, WeakCycle R b ∧ b∉Set.range G := by
  by_contra! H
  have weakBridge (b : O) (B : b≤a) : WeakCycle R b ↔ b∈Set.range G := by
    refine ⟨H b B,?_⟩
    rintro ⟨j,rfl⟩
    have AH := B.trans P.1
    have E := DotWilkenBridgeNativeSecondTower.G_eps j
    have M := DotWilkenBridgeNativeSecondTower.G_admits_limit hR j AH
    exact ⟨AH,E,(DotWilkenBridgeNativeCycleLimitRoom.idx_power E).symm.trans_le M⟩
  exact X ((finite_native_phase_exactly_arithmetic_if_weak_order_exact hR P.1 weakBridge
    n a le_rfl).1 P)

#print axioms range_branch_next_iff_fixed
#print axioms finite_native_phase_exactly_arithmetic_if_weak_order_exact
#print axioms any_extra_finite_restart_requires_an_extra_native_weak_carrier
end
end LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
