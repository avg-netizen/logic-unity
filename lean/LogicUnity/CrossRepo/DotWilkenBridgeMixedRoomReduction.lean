import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomWall
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
import LogicUnity.CrossRepo.WilkenBridgeGeneralRoomClimbing

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomReduction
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
noncomputable section
set_option maxHeartbeats 5000000

theorem mixed_veblen_range_succ_iff_fixed (γ a : O) :
    a∈Set.range (veblenWith G (γ+1)) ↔ veblenWith G γ a=a := by
  constructor
  · intro H
    exact (mem_range_veblenWith G_normal (lt_add_one γ).bot_lt.ne').1 H γ (lt_add_one γ)
  · intro F
    apply (mem_range_veblenWith G_normal (lt_add_one γ).bot_lt.ne').2
    intro q L
    rcases (lt_add_one_iff.1 L).lt_or_eq with L|rfl
    · exact (mem_range_veblenWith G_normal (zero_le.trans_lt L).ne').1
        (show a∈Set.range (veblenWith G γ) from ⟨a,F⟩) q L
    · exact F

theorem mixed_host_at_arithmetic_branch {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (D : δ<veblenWith G δ i) (A : veblenWith G δ i≤nativeChainIndex 1) :
    MixedHost R δ (veblenWith G δ i) := by
  have EP := WilkenBridgeGeneralRoomClimbing.veblen_G_eps δ i
  have M := veblen_G_eta_second_tower hR δ i D A
  refine ⟨D,A,EP,?_⟩
  simpa only [mixedIndex,cutExp,opow_add,opow_mul,EP] using M

theorem weak_order_exact_suffices_for_all_mixed_coefficients {R : Rows}
    (hR : presents (·≤2) false R) {B cap : O} (BH : B≤nativeChainIndex 1)
    (Weak : ∀ a≤B,WeakCycle R a ↔ a∈Set.range G)
    (Proper : ∀ δ<cap,δ<veblenWith G δ 0) :
    ∀ δ<cap,∀ a≤B,(MixedHost R δ a ↔ a∈Set.range (veblenWith G δ)) := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro DB a AB
    refine ⟨?_,?_⟩
    · intro H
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
          have Cγ := (Order.lt_succ γ).trans DB
          have M := (mixed_next_iff_strict hR H.2.1 H.2.2.1).1
            (by simpa only [←Order.succ_eq_add_one] using H.2.2.2)
          have P : MixedHost R γ a := ⟨(Order.lt_succ γ).trans H.1,H.2.1,H.2.2.1,M.le⟩
          obtain ⟨i,rfl⟩ := (IH γ (Order.lt_succ γ) Cγ a AB).1 P
          let f := veblenWith G γ
          let e := prefixIso f (isNormal_veblenWith G_normal γ).strictMono (MixedHost R γ)
            (fun t T=>IH γ (Order.lt_succ γ) Cγ t (T.trans AB))
          let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
          have Pos := (mixed_cycle_overshoot_iff_position_eq_base hR Wγ e.symm (e j)).1 M
          rw [e.symm_apply_apply] at Pos
          have I : i=f i := Pos
          rw [Order.succ_eq_add_one]
          exact (mixed_veblen_range_succ_iff_fixed γ (f i)).2 (by rw [←I]; exact I.symm)
        · apply (mem_range_veblenWith G_normal L.pos.ne').2
          intro γ gl0
          have T : γ+1<δ := L.add_one_lt gl0
          have S : mixedIndex a (γ+1)≤muVal R a :=
            ((isNormal_opow one_lt_omega0).monotone ((add_le_add_iff_left _).2 T.le)).trans H.2.2.2
          have C : MixedHost R (γ+1) a := ⟨T.trans H.1,H.2.1,H.2.2.1,S⟩
          exact (mixed_veblen_range_succ_iff_fixed γ a).1 ((IH _ T (T.trans DB) a AB).1 C)
    · rintro ⟨i,rfl⟩
      exact mixed_host_at_arithmetic_branch hR
        ((Proper δ DB).trans_le ((isNormal_veblenWith G_normal δ).monotone zero_le)) (AB.trans BH)

theorem any_extra_mixed_host_has_an_extra_native_weak_carrier {R : Rows}
    (hR : presents (·≤2) false R) {a δ cap : O} (D : δ<cap) (H : MixedHost R δ a)
    (Proper : ∀ γ<cap,γ<veblenWith G γ 0) (X : a∉Set.range (veblenWith G δ)) :
    ∃ b≤a,WeakCycle R b ∧ b∉Set.range G := by
  by_contra! Z
  have Weak (b : O) (B : b≤a) : WeakCycle R b ↔ b∈Set.range G := by
    refine ⟨Z b B,?_⟩
    rintro ⟨i,rfl⟩
    have AH := B.trans H.2.1
    have E := G_eps i
    exact ⟨AH,E,(idx_power E).symm.trans_le (G_admits_limit hR i AH)⟩
  exact X ((weak_order_exact_suffices_for_all_mixed_coefficients hR H.2.1 Weak Proper δ D a le_rfl).1 H)

theorem mixed_arithmetic_branch_native_mu_wall_of_weak_order {R : Rows}
    (hR : presents (·≤2) false R) {B cap δ i : O} (BH : B≤nativeChainIndex 1)
    (Weak : ∀ a≤B,WeakCycle R a ↔ a∈Set.range G) (Proper : ∀ δ<cap,δ<veblenWith G δ 0)
    (W : ω≤δ) (DC : δ<cap) (AB : veblenWith G δ i≤B) (I : i<veblenWith G δ i) :
    let a := veblenWith G δ i
    muVal R a=mixedIndex a δ ∧ lhVal a=mixedGrid R a δ+lhVal (logend δ+logend i) := by
  let f := veblenWith G δ
  let a := f i
  have D : δ<a := (Proper δ DC).trans_le ((isNormal_veblenWith G_normal δ).monotone zero_le)
  have H := mixed_host_at_arithmetic_branch hR D (AB.trans BH)
  let e := prefixIso f (isNormal_veblenWith G_normal δ).strictMono (MixedHost R δ)
    (fun t T=>weak_order_exact_suffices_for_all_mixed_coefficients hR BH Weak Proper δ DC t (T.trans AB))
  let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  have Not : ¬mixedIndex a δ<muVal R a := by
    intro L
    have J := (mixed_cycle_overshoot_iff_position_eq_base hR W e.symm (e j)).1 L
    rw [e.symm_apply_apply] at J
    exact I.ne J
  have M := (le_of_not_gt Not).antisymm H.2.2.2
  have Wall := exact_mixed_terminal_wall_in_native_host_order hR W e.symm (e j) M
  rw [e.symm_apply_apply] at Wall
  exact ⟨M,Wall⟩

#print axioms mixed_host_at_arithmetic_branch
#print axioms weak_order_exact_suffices_for_all_mixed_coefficients
#print axioms any_extra_mixed_host_has_an_extra_native_weak_carrier
#print axioms mixed_arithmetic_branch_native_mu_wall_of_weak_order
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomReduction
