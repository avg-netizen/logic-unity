import LogicUnity.CrossRepo.DotWilkenBridgeAlignedRootedSeeds

namespace LogicUnity.CrossRepo.DotWilkenBridgeFinitePowerInduction
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open DotWilkenBridgeCappedCycleNoGap
open DotWilkenBridgeOrdinaryOmegaBlock
open DotWilkenBridgeOrdinaryFiniteOmegaBlocks (ordinary_block_cofinal finite_shift_below_block_end)
open DotWilkenBridgeOrdinaryFiniteRoom DotWilkenBridgeAlignedRootedSeeds
open AnswerCoreFirstChainThreshold
open Wilken2021 (one_lt_of_eps)
open private omega_point from LogicUnity.CrossRepo.DotWilkenBridgeFiniteCycleIteration
noncomputable section
set_option maxHeartbeats 3500000

theorem step_power_zero : stepPower 0=ω := by simp [stepPower]

theorem step_power_succ (n : Nat) : stepPower (n+1)=stepPower n*ω := by
  unfold stepPower
  rw [Nat.cast_add ((n+1):Nat) 1,Nat.cast_one,opow_add_one]

theorem ordinary_mul_block_finite_below (i p : O) (P : 0<p) (n : Nat) :
    i+p*(n:O) < i+p*ω :=
  (add_lt_add_iff_left i).2 ((isNormal_mul_right P).strictMono (natCast_lt_omega0 n))

theorem ordinary_mul_block_cofinal {i p b : O} (P : 0<p) (B : b<G (i+p*ω)) :
    ∃ n : Nat,b<G (i+p*(n:O)) := by
  have Lim := Ordinal.isSuccLimit_mul_right P isSuccLimit_omega0
  have A := Ordinal.isSuccLimit_add i Lim
  rw [G_normal.apply_of_isSuccLimit A] at B
  obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp B
  by_cases U : j.1 < i
  · exact ⟨0,by simpa [Nat.cast_zero,mul_zero] using J.trans (G_normal.strictMono U)⟩
  · obtain ⟨k,K⟩ := exists_add_of_le (not_lt.1 U)
    have KL : k<p*ω := (add_lt_add_iff_left _).1 (K.symm.trans_lt j.2)
    rw [(isNormal_mul_right P).apply_of_isSuccLimit isSuccLimit_omega0] at KL
    obtain ⟨l,L⟩ := Ordinal.lt_iSup_iff.mp KL
    obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 l.2
    exact ⟨n,J.trans (G_normal.strictMono (K.trans_lt
      ((add_lt_add_iff_left _).2 (L.trans_eq (congrArg (p*·) N)))))⟩

theorem every_aligned_finite_power_step {R : Rows} (hR : presents (·≤2) false R) (k : Nat) :
    ∀ {i : O}, Anchor R i→stepPower k∣i → i+stepPower k<point →
      Nonempty (Anchor R (i+stepPower k)) := by
  induction k with
  | zero =>
    intro i P D IP
    have OP : i+ω<point := by simpa only [step_power_zero] using IP
    have Pi : i<point := (lt_add_of_pos_right i omega0_pos).trans OP
    have BB := ordinary_block_end_before_restart hR OP P.before P.seed P.ordinary
    have CC := ordinary_block_end_no_extras hR Pi P.before P.seed P.ordinary
    let S (n : Nat) := Classical.choice
      (ordinary_block_finite_stages hR Pi P.before P.seed P.ordinary n).2.2.1
    exact finish_aligned_power_step hR 0 P D (by simpa only [step_power_zero] using BB)
      (by simpa only [step_power_zero] using CC)
      (F:=fun n=>i+(n:O)) (fun n=>by simpa only [step_power_zero] using finite_shift_below_block_end i n)
      (fun _ L=>ordinary_block_cofinal (by simpa only [step_power_zero] using L)) S
  | succ k IH =>
    intro i P D IP
    let p := stepPower k
    have pp : 0<p := stepPower_pos k
    have IP' : i+p*ω<point := by simpa only [step_power_succ] using IP
    have Base : p∣i := (show p∣stepPower (k+1) from
      ⟨ω,step_power_succ k⟩).trans D
    have History (n : Nat) : Nonempty (Anchor R (i+p*(n:O))) := by
      induction n with
      | zero => simpa only [Nat.cast_zero,mul_zero,add_zero] using (show Nonempty (Anchor R i) from ⟨P⟩)
      | succ n NJ =>
        obtain ⟨J⟩ := NJ
        have Align : p∣(i+p*(n:O)) := dvd_add Base (dvd_mul_right _ _)
        have V := (ordinary_mul_block_finite_below i p pp (n+1)).trans IP'
        rw [Nat.cast_succ,mul_add_one,←add_assoc] at V
        have H := IH J Align V
        simpa only [Nat.cast_succ,mul_add_one,←add_assoc] using H
    let Pn (n : Nat) := Classical.choice (History n)
    have Only : OnlyOrdinaryBelow R (G (i+p*ω)) := by
      intro a L AH E M
      obtain ⟨n,N⟩ := ordinary_mul_block_cofinal pp L
      exact (Pn n).ordinary a N AH E M
    have Before : G (i+p*ω)<FirstChartBeyondCycle R :=
      ordinary_stage_bound_of_no_extras hR ((G_normal.strictMono IP').trans_eq nextCheck_fixed) Only
    exact finish_aligned_power_step hR (k+1) P D (by simpa only [step_power_succ] using Before)
      (by simpa only [step_power_succ] using Only) (F:=fun n=>i+p*(n:O))
      (fun n=>by simpa only [step_power_succ] using ordinary_mul_block_finite_below i p pp n)
      (fun _ L=>ordinary_mul_block_cofinal pp (by simpa only [step_power_succ] using L))
      (fun n=>(Pn n).seed)

theorem every_finite_power_position_has_anchor {R : Rows}
    (hR : presents (·≤2) false R) (k : Nat) : Nonempty (Anchor R (stepPower k)) := by
  obtain ⟨A⟩ := initial_anchor hR
  have T : stepPower k<point := ((isNormal_opow one_lt_omega0).strictMono
    ((natCast_lt_omega0 (k+1)).trans omega_point)).trans_eq point_eps
  have TP : (0:O)+stepPower k<point := by rw [zero_add]; exact T
  simpa only [zero_add] using every_aligned_finite_power_step hR k A (dvd_zero _) TP

theorem omega_to_omega_ordinary_no_extras {R : Rows}
    (hR : presents (·≤2) false R) : OnlyOrdinaryBelow R (G ((ω:O)^(ω:O))) := by
  intro a L AH E M
  have N := isNormal_opow (one_lt_omega0 : (1:O)<ω)
  have Lim := RnCarlsonRecurrence.isSuccLimit_omega0_opow (omega0_pos : (0:O)<ω)
  rw [G_normal.apply_of_isSuccLimit Lim] at L
  obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp L
  have JL : j.1<⨆ u : Set.Iio (ω:O), (ω:O)^u.1 :=
    j.2.trans_eq (N.apply_of_isSuccLimit isSuccLimit_omega0)
  obtain ⟨r,K⟩ := Ordinal.lt_iSup_iff.mp JL
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 r.2
  have X : r.1<((n+1:Nat):O) := by rw [N,Nat.cast_succ]; exact lt_add_one _
  obtain ⟨P⟩ := every_finite_power_position_has_anchor hR n
  exact P.ordinary a (J.trans (G_normal.strictMono (K.trans
    ((isNormal_opow one_lt_omega0).strictMono X)))) AH E M

theorem omega_to_omega_ordinary_before_restart {R : Rows}
    (hR : presents (·≤2) false R) : G ((ω:O)^(ω:O))<FirstChartBeyondCycle R := by
  have P := ((isNormal_opow one_lt_omega0).strictMono omega_point).trans_eq point_eps
  exact ordinary_stage_bound_of_no_extras hR ((G_normal.strictMono P).trans_eq nextCheck_fixed)
    (omega_to_omega_ordinary_no_extras hR)

theorem omega_to_omega_ordinary_exact_mu {R : Rows}
    (hR : presents (·≤2) false R) : ExactCycle R (G ((ω:O)^(ω:O))) :=
  ordinary_exact_cycle_of_before_restart hR (omega_to_omega_ordinary_before_restart hR)

#print axioms every_aligned_finite_power_step
#print axioms every_finite_power_position_has_anchor
#print axioms omega_to_omega_ordinary_no_extras
#print axioms omega_to_omega_ordinary_before_restart
#print axioms omega_to_omega_ordinary_exact_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeFinitePowerInduction
