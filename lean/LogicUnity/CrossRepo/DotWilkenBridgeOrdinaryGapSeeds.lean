import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartSolved

namespace LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapSeeds
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight
open DotWilkenBridgeNativeSecondTower (G G_normal nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeAlignedRootedSeeds (Anchor initial_anchor)
open DotWilkenBridgeCappedCycleNoGap
open DotWilkenBridgeCappedSuccessorIteration (promote_capped_seed_at_next_exact_cycle)
open DotWilkenBridgeTransfiniteOrdinaryAdvance
open RnWilken2006Veblen (logend le_logend_iff_opow_dvd)
noncomputable section
set_option maxHeartbeats 2400000

theorem limit_index_aligned_last_power {i : O} (I : IsSuccLimit i) :
    ∃ b < i,∃ η : O,0 < η ∧ (ω:O)^η∣b ∧ i=b+(ω:O)^η ∧ (b=0 ∨ IsSuccLimit b) := by
  let η := logend i
  let p := (ω:O)^η
  have ip := I.bot_lt
  obtain ⟨q,Q⟩ := (le_logend_iff_opow_dvd ip η).1 le_rfl
  rcases Ordinal.zero_or_succ_or_isSuccLimit q with Z|⟨v,V⟩|L
  · rw [Z,mul_zero] at Q
    exact (ip.ne' Q).elim
  · let b := p*v
    have E : i=b+p := by
      rw [Q,←V,Order.succ_eq_add_one,mul_add_one]
    have ηp : 0<η := by
      by_contra! H
      have Z := nonpos_iff_eq_zero.1 H
      have E1 : p=1 := by simp [p,Z]
      have J : i=v+1 := by simpa [b,E1] using E
      have X : v < i := (lt_add_one v).trans_eq J.symm
      exact (I.add_one_lt X).ne J.symm
    have BL : b < i := (lt_add_of_pos_right b (opow_pos η omega0_pos)).trans_eq E.symm
    refine ⟨b,BL,η,ηp,⟨v,rfl⟩,E,?_⟩
    rcases eq_zero_or_pos v with rfl|VP
    · simp [b]
    · right
      exact Ordinal.isSuccLimit_mul_left (RnCarlsonRecurrence.isSuccLimit_omega0_opow ηp) VP
  · obtain ⟨w,W⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.1 L.isSuccPrelimit
    have Higher : (ω:O)^(η+1)∣i := ⟨w,by rw [Q,W,opow_add_one,mul_assoc]⟩
    exact ((lt_add_one η).not_ge ((le_logend_iff_opow_dvd ip (η+1)).2 Higher)).elim

theorem anchor_at_every_ordinary_limit {R : Rows}
    (hR : presents (·≤2) false R) :
    ∀ i : O,i<point → (i=0 ∨ IsSuccLimit i) → Nonempty (Anchor R i) := by
  intro i
  induction i using Ordinal.lt_wf.induction with
  | h i IH =>
    intro P L
    rcases L with rfl|L
    · exact initial_anchor hR
    · obtain ⟨b,B,η,ηp,D,E,BL⟩ := limit_index_aligned_last_power L
      obtain ⟨S⟩ := IH b B (B.trans P) BL
      have P' : b+(ω:O)^η<point := by rw [←E]; exact P
      have T := aligned_transfinite_power_advance hR η ηp S D P'
      rwa [←E] at T

theorem seed_at_every_ordinary_position {R : Rows}
    (hR : presents (·≤2) false R) :
    ∀ i : O,i<point → Nonempty (CappedCycleSeed R i) := by
  intro i
  induction i using Ordinal.lt_wf.induction with
  | h i IH =>
    intro P
    rcases Ordinal.zero_or_succ_or_isSuccLimit i with Z|⟨j,rfl⟩|L
    · subst i
      obtain ⟨S⟩ := initial_anchor hR
      exact ⟨S.seed⟩
    · have JP := (Order.lt_succ j).trans P
      obtain ⟨S⟩ := IH j (Order.lt_succ j) JP
      rw [Order.succ_eq_add_one] at P ⊢
      have B : G (j+1)<FirstChartBeyondCycle R :=
        ((G_normal.strictMono P).trans_eq nextCheck_fixed).trans_eq
          (first_strict_native_restart_eq_arithmetic hR).symm
      exact promote_capped_seed_at_next_exact_cycle hR S B
    · obtain ⟨S⟩ := anchor_at_every_ordinary_limit hR i P (.inr L)
      exact ⟨S.seed⟩

#print axioms limit_index_aligned_last_power
#print axioms anchor_at_every_ordinary_limit
#print axioms seed_at_every_ordinary_position
end
end LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapSeeds
