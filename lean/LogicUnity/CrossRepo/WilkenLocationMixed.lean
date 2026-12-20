import LogicUnity.CrossRepo.WilkenLocationBootstrap

/-!
# Exact mixed order at every coefficient

Adapted from `DotWilkenBridgeMixedRoomReduction`. The shift disappears at
an epsilon fixed point, so the induction continues through and beyond D.
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomOrder
open DotWilkenBridgeMixedRoomRank DotWilkenBridgeMixedRoomWall
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartReduction
open DotWilkenBridgeWeakCycleOrder DotWilkenBridgeTransfiniteWeakOrder
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit)
open DotWilkenBridgeNativeCycleLimitRoom (idx_power)
open WilkenBridgeGeneralRoomClimbing (veblen_G_eta_second_tower)
open AnswerCoreFirstChainThreshold
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open DotWilkenBridgeMixedRoomReduction
open DotAnswerCoreWall (admissible_epsilon)
noncomputable section
set_option maxHeartbeats 5000000

/-- At a fixed coefficient the arithmetic branch starts one point too soon
for the strict inequality in the native host predicate. -/
def skip (γ : O) : O := if γ < veblenWith G γ 0 then 0 else 1

theorem skip_le_one (γ : O) : skip γ ≤ 1 := by
  unfold skip
  split <;> simp

def aboveBranch (γ i : O) : O := veblenWith G γ (skip γ + i)

theorem above_strict (γ : O) : StrictMono (aboveBranch γ) := by
  intro i j lt
  exact (isNormal_veblenWith G_normal γ).strictMono ((add_lt_add_iff_left _).2 lt)

theorem above_range (γ b : O) :
    b∈Set.range (aboveBranch γ) ↔ γ<b ∧ b∈Set.range (veblenWith G γ) := by
  have N := (isNormal_veblenWith G_normal γ).strictMono
  have base : γ ≤ veblenWith G γ 0 :=
    (isNormal_veblenWith_zero G_normal (admissible_epsilon (G_eps 0)).1.pos).strictMono.id_le γ
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨?_,skip γ + i,rfl⟩
    unfold aboveBranch skip
    split
    · next h => exact h.trans_le (N.monotone zero_le)
    · exact base.trans_lt (N (one_pos.trans_le le_self_add))
  · rintro ⟨h,i,rfl⟩
    have L : skip γ ≤ i := by
      unfold skip
      split
      · exact zero_le
      · next q =>
        exact one_le_iff_pos.2 (pos_of_ne_zero (fun hi=>q (hi ▸ h)))
    obtain ⟨j,hj⟩ := exists_add_of_le L
    exact ⟨j,congrArg (veblenWith G γ) hj.symm⟩

theorem mixed_iff_above_coefficient {R : Rows}
    (hR : presents (·≤2) false R) {B : O} (BH : B≤nativeChainIndex 1)
    (Weak : ∀ a≤B,WeakCycle R a ↔ a∈Set.range G)
    : ∀ δ,∀ a≤B,(MixedHost R δ a ↔ δ<a ∧ a∈Set.range (veblenWith G δ)) := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro a AB
    refine ⟨?_,?_⟩
    · intro H
      refine ⟨H.1,?_⟩
      rcases lt_or_ge δ ω with Fin|W
      · obtain ⟨n,DN⟩ := lt_omega0.1 Fin
        cases n with
        | zero =>
          have Z : δ=0 := by simpa only [Nat.cast_zero] using DN
          rw [Z] at H ⊢
          obtain ⟨D,AH,E,Q⟩ := H
          rw [mixedIndex,cutExp,add_zero,opow_mul,show (ω:O)^a=a from E] at Q
          have P : WeakCycle R a := ⟨AH,E,Q⟩
          simpa only [veblenWith_zero] using (Weak a AB).1 P
        | succ n =>
          have P : PhaseCycle R n a := ⟨H.2.1,H.2.2.1,by
            simpa only [DN,mixedIndex,cutExp,Nat.cast_succ,phaseIndex,phaseExp,add_assoc] using H.2.2.2⟩
          rw [DN]
          exact ((finite_native_phase_exactly_arithmetic_if_weak_order_exact hR BH Weak n a AB).1 P :
            a∈Set.range (branch (n+1)))
      · rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨γ,rfl⟩|L
        · exact (omega0_pos.not_ge (Z ▸ W)).elim
        · have Wγ : ω≤γ := le_of_not_gt (fun Z=>W.not_gt
            ((Order.succ_eq_add_one γ).trans_lt (isSuccLimit_omega0.add_one_lt Z)))
          have M := (mixed_next_iff_strict hR H.2.1 H.2.2.1).1
            (by simpa only [←Order.succ_eq_add_one] using H.2.2.2)
          have P : MixedHost R γ a := ⟨(Order.lt_succ γ).trans H.1,H.2.1,H.2.2.1,M.le⟩
          have Hγ : ∀ b≤B,MixedHost R γ b ↔ b∈Set.range (aboveBranch γ) :=
            fun b A=>(IH γ (Order.lt_succ γ) b A).trans (above_range γ b).symm
          obtain ⟨i,rfl⟩ := (Hγ a AB).1 P
          let f := aboveBranch γ
          let e := prefixIso f (above_strict γ) (MixedHost R γ)
            (fun t T=>Hγ t (T.trans AB))
          let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
          have Pos := (mixed_cycle_overshoot_iff_position_eq_base hR Wγ e.symm (e j)).1 M
          rw [e.symm_apply_apply] at Pos
          have I : i=f i := Pos
          have E : IsEps (f i) := P.2.2.1
          rw [Order.succ_eq_add_one]
          apply (mixed_veblen_range_succ_iff_fixed γ (f i)).2
          have shift : skip γ + i = f i := by
            exact (congrArg (skip γ + ·) I).trans <| (principal_of_eps E).add_eq_right ((skip_le_one γ).trans_lt (one_lt_of_eps E))
          exact congrArg (veblenWith G γ) shift.symm
        · apply (mem_range_veblenWith G_normal L.pos.ne').2
          intro γ gl0
          have T : γ+1<δ := L.add_one_lt gl0
          have S : mixedIndex a (γ+1)≤muVal R a :=
            ((isNormal_opow one_lt_omega0).monotone ((add_le_add_iff_left _).2 T.le)).trans H.2.2.2
          have C : MixedHost R (γ+1) a := ⟨T.trans H.1,H.2.1,H.2.2.1,S⟩
          exact (mixed_veblen_range_succ_iff_fixed γ a).1 ((IH _ T a AB).1 C).2
    · rintro ⟨D,i,rfl⟩
      exact mixed_host_at_arithmetic_branch hR D (AB.trans BH)

#print axioms skip_le_one
#print axioms above_strict
#print axioms above_range
#print axioms mixed_iff_above_coefficient
end
end LogicUnity.CrossRepo.WilkenLocation
