import LogicUnity.CrossRepo.DotWilkenBridgeAlignedOrdinalRoof

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteOrdinaryAdvance
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point)
open DotWilkenBridgeFirstOffBranchIsolated (early_restart_has_isolated_native_cycle_gap)
open DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open DotWilkenBridgeCappedCycleNoGap
open DotWilkenBridgeOrdinaryOmegaBlock
open DotWilkenBridgeOrdinaryFiniteOmegaBlocks (ordinary_block_cofinal finite_shift_below_block_end)
open DotWilkenBridgeFinitePowerInduction (ordinary_mul_block_finite_below ordinary_mul_block_cofinal)
open DotWilkenBridgeAlignedRootedSeeds (Anchor initial_anchor)
open DotWilkenBridgeAlignedOrdinalRoof (finish_aligned_ordinal_step)
open AnswerCoreFirstChainThreshold
open Wilken2021 (one_lt_of_eps)
noncomputable section
set_option maxHeartbeats 4000000

theorem ordinary_limit_power_cofinal {i η b : O} (ηL : IsSuccLimit η) (B : b<G (i+(ω:O)^η)) :
    ∃ j : η.ToType,b<G (i+(ω:O)^((Ordinal.ToType.mk.symm j).1+1)) := by
  have ηP := ηL.bot_lt
  have Lim := RnCarlsonRecurrence.isSuccLimit_omega0_opow ηP
  have A := Ordinal.isSuccLimit_add i Lim
  rw [G_normal.apply_of_isSuccLimit A] at B
  obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp B
  by_cases U : j.1 < i
  · let r : Set.Iio η := ⟨0,ηP⟩
    exact ⟨Ordinal.ToType.mk r,J.trans (G_normal.strictMono
      (U.trans_le le_self_add))⟩
  · obtain ⟨k,K⟩ := exists_add_of_le (not_lt.1 U)
    have KL : k<(ω:O)^η := (add_lt_add_iff_left _).1 (K.symm.trans_lt j.2)
    rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit ηL] at KL
    obtain ⟨l,L⟩ := Ordinal.lt_iSup_iff.mp KL
    refine ⟨Ordinal.ToType.mk l,?_⟩
    rw [Ordinal.ToType.mk.symm_apply_apply]
    exact J.trans (G_normal.strictMono (K.trans_lt ((add_lt_add_iff_left _).2
      (L.trans_le ((isNormal_opow one_lt_omega0).monotone (lt_add_one l.1).le)))))

theorem aligned_transfinite_power_advance {R : Rows} (hR : presents (·≤2) false R) :
    ∀ η : O, 0<η → ∀ {i : O},Anchor R i → (ω:O)^η∣i →
      i+(ω:O)^η<point → Nonempty (Anchor R (i+(ω:O)^η)) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro ηP i P D IP
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with Z|⟨γ,rfl⟩|ηL
    · exact (ηP.ne' Z).elim
    · rcases eq_zero_or_pos γ with rfl|γP
      · have E : (ω:O)^(Order.succ (0:O))=ω := by
          have J : Order.succ (0:O)=(1:O) := by rw [Order.succ_eq_add_one,zero_add]
          rw [J,opow_one]
        have OP : i+ω<point := by simpa only [E] using IP
        have Pi : i<point := (lt_add_of_pos_right i omega0_pos).trans OP
        have BB := ordinary_block_end_before_restart hR OP P.before P.seed P.ordinary
        have CC := ordinary_block_end_no_extras hR Pi P.before P.seed P.ordinary
        let S (n : Nat) := Classical.choice
          (ordinary_block_finite_stages hR Pi P.before P.seed P.ordinary n).2.2.1
        exact finish_aligned_ordinal_step hR ηP P D (by simpa only [E] using BB)
          (by simpa only [E] using CC) (F:=fun (n : Nat)=>i+(n:O))
          (fun n=>by simpa only [E] using finite_shift_below_block_end i n)
          (fun _ L=>ordinary_block_cofinal (by simpa only [E] using L)) S
      · let p := (ω:O)^γ
        have pp : 0<p := opow_pos γ omega0_pos
        have E : (ω:O)^Order.succ γ=p*ω := by rw [Order.succ_eq_add_one,opow_add_one]
        have IP' : i+p*ω<point := by simpa only [E] using IP
        have Base : p∣i := (show p∣(ω:O)^Order.succ γ from ⟨ω,E⟩).trans D
        have History (n : Nat) : Nonempty (Anchor R (i+p*(n:O))) := by
          induction n with
          | zero => simpa only [Nat.cast_zero,mul_zero,add_zero] using
              (show Nonempty (Anchor R i) from ⟨P⟩)
          | succ n NJ =>
            obtain ⟨J⟩ := NJ
            have Align : p∣(i+p*(n:O)) := dvd_add Base (dvd_mul_right _ _)
            have V := (ordinary_mul_block_finite_below i p pp (n+1)).trans IP'
            rw [Nat.cast_succ,mul_add_one,←add_assoc] at V
            have H := IH γ (Order.lt_succ γ) γP J Align V
            simpa only [Nat.cast_succ,mul_add_one,←add_assoc] using H
        let Pn (n : Nat) := Classical.choice (History n)
        have Only : OnlyOrdinaryBelow R (G (i+p*ω)) := by
          intro a L AH E M
          obtain ⟨n,N⟩ := ordinary_mul_block_cofinal pp L
          exact (Pn n).ordinary a N AH E M
        have Before : G (i+p*ω)<FirstChartBeyondCycle R :=
          ordinary_stage_bound_of_no_extras hR ((G_normal.strictMono IP').trans_eq nextCheck_fixed) Only
        exact finish_aligned_ordinal_step hR ηP P D (by simpa only [E] using Before)
          (by simpa only [E] using Only) (F:=fun n=>i+p*(n:O))
          (fun n=>by simpa only [E] using ordinary_mul_block_finite_below i p pp n)
          (fun _ L=>ordinary_mul_block_cofinal pp (by simpa only [E] using L))
          (fun n=>(Pn n).seed)
    · let exp (j : η.ToType) : O := (Ordinal.ToType.mk.symm j).1+1
      have ExpL (j : η.ToType) : exp j<η := ηL.add_one_lt (Ordinal.ToType.mk.symm j).2
      have ExpP (j : η.ToType) : 0<exp j := (lt_add_one _).bot_lt
      let F (j : η.ToType) : O := i+(ω:O)^exp j
      have Flt (j : η.ToType) : F j < i+(ω:O)^η :=
        (add_lt_add_iff_left i).2 ((isNormal_opow one_lt_omega0).strictMono (ExpL j))
      let S (j : η.ToType) : Anchor R (F j) :=
        Classical.choice (IH (exp j) (ExpL j) (ExpP j) P
          ((Ordinal.opow_dvd_opow ω (ExpL j).le).trans D) ((Flt j).trans IP))
      have Only : OnlyOrdinaryBelow R (G (i+(ω:O)^η)) := by
        intro a L AH E M
        obtain ⟨j,J⟩ := ordinary_limit_power_cofinal ηL L
        exact (S j).ordinary a J AH E M
      have Before : G (i+(ω:O)^η)<FirstChartBeyondCycle R :=
        ordinary_stage_bound_of_no_extras hR ((G_normal.strictMono IP).trans_eq nextCheck_fixed) Only
      exact finish_aligned_ordinal_step hR ηP P D Before Only Flt
        (fun _ L=>ordinary_limit_power_cofinal ηL L) (fun j=>(S j).seed)

theorem ordinary_power_position_has_anchor {R : Rows} (hR : presents (·≤2) false R)
    {η : O} (P : 0<η) (L : η<point) :
    Nonempty (Anchor R ((ω:O)^η)) := by
  obtain ⟨A⟩ := initial_anchor hR
  have LT : (0:O)+(ω:O)^η<point := by
    rw [zero_add]
    exact ((isNormal_opow one_lt_omega0).strictMono L).trans_eq point_eps
  simpa only [zero_add] using aligned_transfinite_power_advance hR η P A (dvd_zero _) LT

theorem no_extra_ordinary_cycles_below_first_arithmetic_restart {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (L : a<point)
    (AH : a<nativeChainIndex 1) (E : Wilken2021.IsEps a) (M : muVal R a=a^ω) :
    a∈Set.range G := by
  have AP := (NativeMuFirstLevel.eps_limit point_eps (one_lt_of_eps point_eps).pos).add_one_lt L
  obtain ⟨S⟩ := ordinary_power_position_has_anchor hR (η:=a+1) (lt_add_one a).bot_lt AP
  have F : a<G ((ω:O)^(a+1)) :=
    ((lt_add_one a).trans_le (Ordinal.right_le_opow (a+1) one_lt_omega0)).trans_le
      G_normal.strictMono.le_apply
  exact S.ordinary a F AH E M

theorem first_strict_native_restart_eq_arithmetic {R : Rows}
    (hR : presents (·≤2) false R) : FirstChartBeyondCycle R=point := by
  refine (first_native_restart_le_point hR).antisymm (le_of_not_gt fun H=>?_)
  obtain ⟨a,I,_,_,_⟩ := early_restart_has_isolated_native_cycle_gap hR H
  obtain ⟨A,E,M,N⟩ := I.1
  exact N (no_extra_ordinary_cycles_below_first_arithmetic_restart hR (A.trans H)
    (A.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)) E M)

#print axioms aligned_transfinite_power_advance
#print axioms no_extra_ordinary_cycles_below_first_arithmetic_restart
#print axioms first_strict_native_restart_eq_arithmetic
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteOrdinaryAdvance
