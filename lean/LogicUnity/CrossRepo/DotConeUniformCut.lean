import LogicUnity.CrossRepo.BOReactivatedBridge
import LogicUnity.CrossRepo.Gain2SvoExact
import LogicUnity.CrossRepo.BOCalibrationEndpoint

/-! The reactivated bridge forces a uniform lower recurrence on the
literal BO floors. This recurrence, even with the exact base value,
does not imply cofinality in any larger proposed collapse. -/
namespace LogicUnity.CrossRepo.DotConeUniformCut

open Ordinal Order LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open BOCutSeries BOCalibrationEndpoint BOGainMultiplication RawLiteralReach
open scoped Ordinal

abbrev O := Ordinal.{0}
noncomputable def factor : O := (ω^ω)^ω
noncomputable def origin : O := gain 2
noncomputable def model (n : ℕ) : O := origin * factor^(n : O)
noncomputable def threshold : O := origin * factor^ω

theorem one_lt_factor : 1 < factor := by
  have h : (1 : O) < ω^ω := by
    simpa only [opow_zero] using (isNormal_opow one_lt_omega0).strictMono (omega0_pos : 0 < (ω : O))
  simpa only [factor, opow_zero] using (isNormal_opow h).strictMono (omega0_pos : 0 < (ω : O))

theorem literal_step (k : ℕ) : gain (k+2) * factor ≤ gain (k+3) := by
  simpa only [factor, Nat.succ_eq_add_one, Nat.add_assoc] using
    BOReactivatedBridge.compact_gain_bridge_reactivates (k+1)

theorem model_zero : model 0 = origin := by simp [model]

theorem model_step (n : ℕ) : model n * factor = model (n+1) := by
  simp only [model, Nat.cast_add, Nat.cast_one, opow_add_one, mul_assoc]

theorem model_le_gain (n : ℕ) : model n ≤ gain (n+2) := by
  induction n with
  | zero => rw [model_zero]; rfl
  | succ n ih =>
    rw [← model_step]
    exact (mul_le_mul_left ih _).trans (literal_step n)

theorem floor_step (m : ℕ) :
    fundamentalGain m * factor ^ ((2^(m+1) : ℕ) : O) ≤ fundamentalGain (m+1) := by
  let b := 2^(m+1)
  have hb : 2 ≤ b := by
    change 2 ≤ 2^(m+1)
    rw [pow_succ]
    have := Nat.one_le_pow m 2 (by decide)
    omega
  have hs (k : ℕ) : gain b * factor^(k : O) ≤ gain (b+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, opow_add_one, ← mul_assoc]
      have e : (b+k-2)+2=b+k := by omega
      have f : (b+k-2)+3=b+k.succ := by omega
      have step := literal_step (b+k-2)
      rw [e, f] at step
      exact (mul_le_mul_left ih _).trans step
  have eq : 2^((m+1)+1) = b+b := by rw [pow_succ]; change b*2=b+b; omega
  simpa only [fundamentalGain, eq, b] using hs b

/-- A rank bound at one floor yields a real descendant at the next
literal floor, not just an inequality about an abstract recurrence. -/
theorem next_floor_witness (m : ℕ) {x : O} (hx : x ≤ fundamentalGain m) :
    ∃ P Q, E Named.bo (m+2) = some P ∧ Reaches P Q ∧
      HasRankRaw Q (x * factor ^ ((2^(m+1) : ℕ) : O)) := by
  obtain ⟨P, _, hP, _, _, _⟩ := BOStageMatchedRanks.positive_child_ranks (m+1)
  obtain ⟨Q, r, h⟩ :=
    (BOStageMatchedRanks.exact_child_spectrum (m+1) hP _).mpr
      ((mul_le_mul_left hx _).trans (floor_step m))
  exact ⟨P, Q, hP, r, h⟩

theorem fundamental_strict (m : ℕ) : fundamentalGain m < fundamentalGain (m+1) := by
  have hb : (1 : O) ≤ ((2^(m+1) : ℕ) : O) := by
    exact_mod_cast (Nat.one_le_pow (m+1) 2 (by decide))
  have hf : (1 : O) < factor^((2^(m+1) : ℕ) : O) := by
    exact one_lt_factor.trans_le (by
      simpa only [opow_one] using opow_le_opow_right (zero_lt_one.trans one_lt_factor) hb)
  have hp : 0 < fundamentalGain m := gain_positive _
  have h := (isNormal_mul_right hp).strictMono hf
  exact (show fundamentalGain m < fundamentalGain m * factor^((2^(m+1) : ℕ) : O) by
    simpa only [mul_one] using h).trans_le (floor_step m)

/-- The exact gain-two cap cannot certify even the first dyadic lift. -/
theorem no_fixed_svo_cap :
    ¬ ∀ m, fundamentalGain m ≤ Gain2SvoCollapse.psiS Gain2SvoCollapse.svoOmega 0 := by
  intro h
  have e : fundamentalGain 0 = Gain2SvoCollapse.psiS Gain2SvoCollapse.svoOmega 0 :=
    Gain2SvoExact.gain2_eq_psiS_svoOmega
  exact (fundamental_strict 0).not_ge (e ▸ h 1)

theorem model_sup : (⨆ n : ℕ, model n) = threshold := by
  unfold threshold model
  have bd : BddAbove (Set.range fun n : ℕ => (n : O)) :=
    ⟨ω, by rintro _ ⟨n, rfl⟩; exact (natCast_lt_omega0 n).le⟩
  calc
    (⨆ n : ℕ, origin * factor^(n : O)) = origin * (⨆ n : ℕ, factor^(n : O)) :=
      (mul_iSup origin (fun n : ℕ => factor^(n : O))).symm
    _ = origin * factor^ω := by rw [← (isNormal_opow one_lt_factor).map_iSup bd, iSup_natCast]

theorem model_lt_threshold (n : ℕ) : model n < threshold := by
  exact (isNormal_mul_right (gain_positive 2)).strictMono
    ((isNormal_opow one_lt_factor).strictMono (natCast_lt_omega0 n))

theorem threshold_le_BO : threshold ≤ BOGainSeriesValue.ν := by
  rw [← model_sup]
  exact Ordinal.iSup_le fun n => (model_le_gain n).trans
    (gain_strict_below_compact_limit (n+2)).le

theorem threshold_formula :
    threshold = Gain2SvoCollapse.psiS Gain2SvoCollapse.svoOmega 0 * ω^(ω^ (3 : O)) := by
  unfold threshold origin factor
  rw [Gain2SvoExact.gain2_eq_psiS_svoOmega, ← opow_mul, ← opow_mul]
  have h : ω^ (3 : O) = (ω : O) * ω * ω := by
    rw [show (3 : O) = (1+1)+1 by exact_mod_cast (show (3 : ℕ) = (1+1)+1 by rfl)]
    simp only [opow_add_one, opow_one]
  rw [h, mul_assoc]

/-- The strongest constant-factor recurrence used here has its own
exact least possible supremum. Any target above that supremum needs
a further, genuinely stronger lower witness. -/
theorem recurrence_sharp {a : O} (ha : threshold < a) :
    ∃ f : ℕ → O, f 0 = origin ∧
      (∀ n, f n * factor ≤ f (n+1)) ∧ (∀ n, f n < a) ∧
      ¬ (∀ x < a, ∃ n, x < f n) := by
  refine ⟨model, model_zero, fun n => (model_step n).le,
    fun n => (model_lt_threshold n).trans ha, ?_⟩
  intro cofinal
  obtain ⟨n, hn⟩ := cofinal threshold ha
  exact hn.not_gt (model_lt_threshold n)

#print axioms literal_step
#print axioms floor_step
#print axioms next_floor_witness
#print axioms fundamental_strict
#print axioms no_fixed_svo_cap
#print axioms threshold_le_BO
#print axioms threshold_formula
#print axioms recurrence_sharp
end LogicUnity.CrossRepo.DotConeUniformCut
