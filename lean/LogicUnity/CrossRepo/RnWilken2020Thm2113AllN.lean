import LogicUnity.CrossRepo.RnGeneralCoreHierarchy
import LogicUnity.CrossRepo.RnFirstPairWitness
import LogicUnity.CrossRepo.RnSigmaExactUnconditional
import LogicUnity.CrossRepo.RnBeyondCore
import LogicUnity.CrossRepo.RnKappaIndexValue
import R1Calculator.Correctness

/-!
# Wilken (2020) Theorem 21.13, Lemma 21.7(5), and Exact Core-`R₂` Landmark Transfer
# to All Pure `R_n` (`n ≥ 2`)

Formalizes unconditionally against `OriginalProblems.Patterns.presents (· ≤ n) false R`
for every `n ≥ 2`, zero `sorry`, zero `native_decide`, and standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Core Agreement Bridge (`pureRn_agree_pureR2_below_coreBound`,
   `pureRn_hardWall_iff_rows2_below_coreBound`, `pureRn_hardWall_iff_mem_canonicalRange`):**
   Every pure `R_n` presentation (`n ≥ 2`) agrees with `RnWilken313.rows` on rows `0, 1, 2`
   at every target `y ≤ coreBound`. Consequently, for all `H < coreBound`,
   `HardWall R H ↔ HardWall RnWilken313.rows H ↔ H ∈ canonicalRange 2`.
2. **Wilken (2020) Theorem 21.13 in ALL Pure `R_n` (`n ≥ 2`):**
   - `firstPair_edge_all_n`: `R 2 (ε₀ * ω) (ε₀ * (ω + 1))`.
   - `firstPair_least_all_n`: `∀ a b, a < b → R 2 a b → ε₀ * ω ≤ a ∧ ε₀ * (ω + 1) ≤ b`.
   - `firstPair_target_least_all_n`: `∀ b, ε₀ * ω < b → R 2 (ε₀ * ω) b → ε₀ * (ω + 1) ≤ b`.
   - `firstPair_eq_all_n`: `firstSource R = ε₀ * ω ∧ firstTarget R = ε₀ * (ω + 1)`.
   - `firstPair_row1_chain_all_n`: `R 1 ε₀ (ε₀ * ω)`, `∀ u < ε₀, ¬ R 1 u (ε₀ * ω)`,
     `R 1 (ε₀ * ω) (ε₀ * (ω + 1))`, and `∀ k : ℕ, 1 ≤ k → R 1 (ε₀ * (k : O)) (ε₀ * (ω + 1))`.
3. **Wilken (2020) Lemma 21.7(5) Pure-`R_n` Lower Bounds:**
   - `lemma_21_7_5_pureRn`: for `1 ≤ m < n`, every proper `R k a c` (`m + 1 ≤ k ≤ n`)
     satisfies `coreBoundN m < c`.
   - `least_target_2_gt_1_all_n`: `coreBoundN 1 = ε₀ < ε₀ * (ω + 1) = firstTarget R`.
   - `higher_row_above_coreBound_all_n`: for `n ≥ 3`, `3 ≤ k ≤ n`, `a < c`,
     `R k a c → coreBound < c`.
4. **Core-`R₂` Landmark Transfer to All Pure `R_n` (`n ≥ 2`):**
   - `sigma_nu_lt_coreBound`: `ε_ (ω ^ ω) < ε_ (ω ^ ω) * (ω + 1) + ω + 1 < coreBound`.
   - `sigma_not_hardWall_all_n` & `nu_hardWall_all_n`: in every pure `R_n` (`n ≥ 2`),
     `σ = ε_ (ω ^ ω)` is not a hard wall while `ν = ε_ (ω ^ ω) * (ω + 1) + ω + 1` is a hard wall.
   - `sigma_min1_and_nu_isLh_all_n`: `Min1 (R 1) σ` and `IsLh (R 1) σ ν`
     in every pure `R_n` (`n ≥ 2`).
5. **`R1Calculator` Checks Below `ε₀` (`by decide`)** corroborating finite `R₁` endpoints
   and intervals (`0`, `ω`, `ω * 2`, `ω ^ 2`, `ω ^ ω`).
-/

namespace LogicUnity.CrossRepo.RnWilken2020Thm2113AllN

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnFirstPairMinima (firstSource firstTarget)
open LogicUnity.CrossRepo.RnFirstPairWitness (firstPair_eq_of_presents firstPair_witness_of_presents)
open LogicUnity.CrossRepo.RnGeneralCoreHierarchy
  (coreBoundN coreBoundN_one_eq_eps0 coreBoundN_two_eq_coreBound
   no_proper_higher_row_le_coreBoundN all_row_coreAgreement_N)
open LogicUnity.CrossRepo.RnKappaIndex
  (Min1 IsLh canonical_lt_coreBound iterationSup_next_value canonicalRange_two_eq)
open LogicUnity.CrossRepo.RnBeyondCore (hardWall_iff_mem_canonicalRange)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev rows2 := RnWilken313.rows

/-! ### 1. General `presents` Row-1 & Row-2 Helper Laws -/

private theorem rows1_between_gen {R : Rows} {n : ℕ} (hR : presents (· ≤ n) false R)
    (hn : 1 ≤ n) {x y z : O} (hxy : x ≤ y) (hyz : y ≤ z) (hxz : R 1 x z) : R 1 x y :=
  Proofs.N61.rowOne_between hR hn hxy hyz hxz

private theorem rows2_imp_rows1_gen {R : Rows} {n : ℕ} (hR : presents (· ≤ n) false R)
    (hn : 2 ≤ n) {x y : O} (h2 : R 2 x y) : R 1 x y := by
  have h := (hR.2 2 (by omega) hn x y).mp h2
  refine (hR.2 1 (by omega) (by omega) x y).mpr ⟨h.1, ?_⟩
  intro blocks hbl m p hsc v hv
  exact h.2 blocks (hbl.trans (by omega)) m p hsc v hv

private theorem rows1_trans_gen {R : Rows} {n : ℕ} (hR : presents (· ≤ n) false R)
    (hn : 1 ≤ n) {x y z : O} (hxy : R 1 x y) (hyz : R 1 y z) : R 1 x z := by
  have h1 := (hR.2 1 (by omega) hn x y).mp hxy
  have h2 := (hR.2 1 (by omega) hn y z).mp hyz
  refine (hR.2 1 (by omega) hn x z).mpr ⟨h1.1.trans h2.1, ?_⟩
  intro blocks hbl m p hsc v hv
  have hvy : ∀ i < m, v i < y := fun i hi => (hv i hi).trans_le h1.1
  exact (h1.2 blocks hbl m p hsc v hv).trans (h2.2 blocks hbl m p hsc v hvy)

/-! ### 2. Core Agreement Bridge for All Pure `R_n` (`n ≥ 2`) -/

/-- Every pure `R_n` presentation (`n ≥ 2`) agrees with `RnWilken313.rows` on rows `0, 1, 2`
at every target `y ≤ coreBound`. -/
theorem pureRn_agree_pureR2_below_coreBound {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) :
    ∀ y ≤ coreBound, ∀ k ≤ 2, ∀ x, R k x y ↔ rows2 k x y := by
  have hA : ∀ r, 1 ≤ r → r ≤ 2 → r ≤ n := fun _ _ hr2 => hr2.trans hn
  have hA2 : ∀ r, 1 ≤ r → r ≤ 2 → r ≤ 2 := fun _ _ hr2 => hr2
  have h1 := all_row_coreAgreement_N hR (by omega) hA
  have h2 := all_row_coreAgreement_N RnWilken313.presents_rows (by omega) hA2
  intro y hy k hk x
  have hy' : y ≤ coreBoundN 2 := by simpa [coreBoundN_two_eq_coreBound] using hy
  exact (h1 y hy' k hk x).2.trans (h2 y hy' k hk x).2.symm

/-- Below `coreBound`, hard walls of `R` in any pure `R_n` (`n ≥ 2`) agree with
hard walls of `RnWilken313.rows`. -/
theorem pureRn_hardWall_iff_rows2_below_coreBound {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) {H : O} (hH : H < coreBound) :
    HardWall R H ↔ HardWall rows2 H := by
  have hAgree := pureRn_agree_pureR2_below_coreBound hR hn
  constructor
  · intro hW x hx y hHy hR1
    have hsucc_le : H + 1 ≤ coreBound := (RnUnmarkedCore313.add_one_lt_coreBound hH).le
    have hH1_le : H + 1 ≤ y := by simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hHy
    have hR1' : rows2 1 x (H + 1) :=
      RnAnFamily.rows1_between RnWilken313.presents_rows (hx.trans (lt_add_one H).le) hH1_le hR1
    exact hW x hx (H + 1) (lt_add_one H) ((hAgree (H + 1) hsucc_le 1 (by omega) x).mpr hR1')
  · intro hW x hx y hHy hR1
    have hsucc_le : H + 1 ≤ coreBound := (RnUnmarkedCore313.add_one_lt_coreBound hH).le
    have hH1_le : H + 1 ≤ y := by simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hHy
    have hR1' : R 1 x (H + 1) :=
      rows1_between_gen hR (by omega) (hx.trans (lt_add_one H).le) hH1_le hR1
    exact hW x hx (H + 1) (lt_add_one H) ((hAgree (H + 1) hsucc_le 1 (by omega) x).mp hR1')

/-- Below `coreBound`, hard walls of `R` in any pure `R_n` (`n ≥ 2`) are exactly the
elements of `canonicalRange 2`. -/
theorem pureRn_hardWall_iff_mem_canonicalRange {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) {H : O} (hH : H < coreBound) :
    HardWall R H ↔ H ∈ canonicalRange 2 :=
  (pureRn_hardWall_iff_rows2_below_coreBound hR hn hH).trans
    (hardWall_iff_mem_canonicalRange RnWilken313.presents_rows)

/-! ### 3. `σ`, `ν`, and `ε₀ * (ω + 1)` Ordering Below `coreBound` -/

/-- `σ = ε_(ω^ω) < ν = ε_(ω^ω) * (ω + 1) + ω + 1 < coreBound`. -/
theorem sigma_nu_lt_coreBound :
    (ε_ (ω ^ ω) : O) < ε_ (ω ^ ω) * (ω + 1) + ω + 1 ∧
    (ε_ (ω ^ ω) * (ω + 1) + ω + 1 : O) < coreBound := by
  have hν_eq : RnSigmaOmegaBound.sOmegaValue = ε_ (ω ^ ω) * (ω + 1) + ω + 1 :=
    RnSigmaExactUnconditional.nu_eq_eps_omega_omega
  have hσ_eq : RnLimitIterationCode.iterationSup = ε_ (ω ^ ω) :=
    RnSigmaExactUnconditional.sigma_eq_eps_omega_omega RnWilken313.presents_rows
  have hlt1 : RnLimitIterationCode.iterationSup < RnSigmaOmegaBound.sOmegaValue :=
    RnSigmaOmegaBound.iterationSup_lt_sOmegaValue RnWilken313.presents_rows
  have hlt2 : RnSigmaOmegaBound.sOmegaValue < coreBound := by
    have hmem : RnSigmaOmegaBound.sOmegaValue ∈ canonicalRange 2 :=
      ⟨RnSigmaOmegaBound.sOmegaCode, RnSigmaOmegaBound.sOmegaCode_pattern, rfl⟩
    exact canonical_lt_coreBound ⟨_, hmem⟩
  rw [hσ_eq, hν_eq] at hlt1
  rw [hν_eq] at hlt2
  exact ⟨hlt1, hlt2⟩

private theorem eps0_mul_omega_lt_eps0_mul_omega_succ : (ε₀ : O) * ω < ε₀ * (ω + 1) :=
  (mul_lt_mul_iff_of_pos_left (epsilon_pos 0)).2 (lt_add_one ω)

private theorem eps0_lt_eps0_mul_omega : (ε₀ : O) < ε₀ * ω := by
  simp only [lt_mul_iff_one_lt_right (epsilon_pos 0)]
  exact one_lt_omega0

private theorem eps0_lt_eps0_mul_omega_succ : (ε₀ : O) < ε₀ * (ω + 1) :=
  eps0_lt_eps0_mul_omega.trans eps0_mul_omega_lt_eps0_mul_omega_succ

private theorem eps0_mul_omega_succ_lt_eps_pow :
    (ε₀ : O) * (ω + 1) < ε_ (ω ^ ω) := by
  have h1 : (ε₀ : O) * ω < ε_ (ω ^ ((1 : ℕ) : Ord)) := RnUpperWitness.epsilon_zero_mul_omega_lt
  have h0_lt_1 : (ε₀ : O) < ε_ (ω ^ ((1 : ℕ) : Ord)) := eps0_lt_eps0_mul_omega.trans h1
  have hadd : (ε₀ : O) * (ω + 1) < ε_ (ω ^ ((1 : ℕ) : Ord)) := by
    rw [mul_add_one]
    have hP : IsPrincipal (· + ·) (ω ^ (ε_ (ω ^ ((1 : ℕ) : Ord)))) :=
      Ordinal.isPrincipal_add_omega0_opow _
    rw [omega0_opow_epsilon] at hP
    exact hP h1 h0_lt_1
  have hpow : (ω : O) ^ ((1 : ℕ) : Ord) ≤ ω ^ ω :=
    opow_le_opow_right omega0_pos (by simpa using one_lt_omega0.le)
  exact hadd.trans_le ((veblen_right_strictMono 1).monotone hpow)

private theorem eps0_mul_omega_succ_lt_coreBound : (ε₀ : O) * (ω + 1) < coreBound :=
  eps0_mul_omega_succ_lt_eps_pow.trans (sigma_nu_lt_coreBound.1.trans sigma_nu_lt_coreBound.2)

private theorem eps0_mul_omega_lt_coreBound : (ε₀ : O) * ω < coreBound :=
  eps0_mul_omega_lt_eps0_mul_omega_succ.trans eps0_mul_omega_succ_lt_coreBound

/-! ### 4. Wilken (2020) Theorem 21.13 in ALL Pure `R_n` (`n ≥ 2`) -/

/-- **Wilken (2020) Theorem 21.13 (edge):** In every pure `R_n` (`n ≥ 2`),
`ε₀ * ω <₂ ε₀ * (ω + 1)`. -/
theorem firstPair_edge_all_n {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) :
    R 2 (ε₀ * ω) (ε₀ * (ω + 1)) := by
  have h2 : rows2 2 (ε₀ * ω) (ε₀ * (ω + 1)) := by
    have hfp := firstPair_witness_of_presents RnWilken313.presents_rows
    simp [mul_add_one] at hfp ⊢
    exact hfp
  exact (pureRn_agree_pureR2_below_coreBound hR hn _
    eps0_mul_omega_succ_lt_coreBound.le 2 le_rfl _).mpr h2

/-- **Wilken (2020) Theorem 21.13 (leastness):** In every pure `R_n` (`n ≥ 2`),
every proper `R 2 a b` (`a < b`) satisfies `ε₀ * ω ≤ a` and `ε₀ * (ω + 1) ≤ b`. -/
theorem firstPair_least_all_n {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) {a b : O}
    (hab : a < b) (h2 : R 2 a b) :
    ε₀ * ω ≤ a ∧ ε₀ * (ω + 1) ≤ b := by
  have hfp2 := firstPair_eq_of_presents RnWilken313.presents_rows
  by_cases hb : b ≤ coreBound
  · have hr2 : rows2 2 a b :=
      (pureRn_agree_pureR2_below_coreBound hR hn b hb 2 le_rfl a).mp h2
    refine ⟨?_, ?_⟩
    · rw [← hfp2.1]
      exact RnFirstPairMinima.firstSource_le hab hr2
    · rw [← hfp2.2]
      exact RnFirstPairMinima.firstTarget_le hab hr2
  · have hcb_lt_b : coreBound < b := lt_of_not_ge hb
    have hb_ge : ε₀ * (ω + 1) ≤ b := (eps0_mul_omega_succ_lt_coreBound.trans hcb_lt_b).le
    refine ⟨?_, hb_ge⟩
    by_contra ha_lt
    push Not at ha_lt
    have ha_lt_cb : a < coreBound := ha_lt.trans eps0_mul_omega_lt_coreBound
    have hcof : ∀ p < a, ∃ w < a, p < w ∧ R 1 w a :=
      RnGeneralCoreHierarchy.strict_higher_incoming_rowM hR (m := 1) (by omega)
        (fun r hr1 hrm => by omega) (j := 2) (by omega) hn hab h2
    have hAgree := pureRn_agree_pureR2_below_coreBound hR hn
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by simpa using h0
      subst ha0
      have hlim := strict_row_source_isLimit hR Nat.one_pos (by omega) hab
        (rows2_imp_rows1_gen hR hn h2)
      exact hlim.1 (isMin_iff_eq_bot.mpr rfl)
    have hpure_cof : ∀ p < a, ∃ w < a, p < w ∧ R1Calculator.PureR1.R1 w a := by
      intro p hp
      obtain ⟨w, hwa, hpw, hR1⟩ := hcof p hp
      have hr2 : rows2 1 w a := (hAgree a ha_lt_cb.le 1 (by omega) w).mp hR1
      have hs1 : RnFirstPairWitness.S1 1 w a :=
        (RnInitialReduct.first_agreement_of_pairTargets RnWilken313.presents_rows
          RnFirstPairWitness.S1_presents
          (fun u v hlt huv => by
            have := RnFirstPairMinima.firstTarget_le hlt huv
            rw [hfp2.2] at this
            exact this)
          a (ha_lt.trans eps0_mul_omega_lt_eps0_mul_omega_succ).le w).mp hr2
      exact ⟨w, hwa, hpw, (RnFirstPairWitness.S1_one w a).mp hs1⟩
    exact RnSharpSourceBound.no_cofinal_pureR1_predecessors_of_lt_epsilon_mul_omega
      (c := a) ha_pos ha_lt hpure_cof

/-- **Wilken (2020) Theorem 21.13 (target minimality at `ε₀ * ω`):** In every pure `R_n`
(`n ≥ 2`), `ε₀ * (ω + 1)` is the least proper `<₂`-successor of `ε₀ * ω`. -/
theorem firstPair_target_least_all_n {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) {b : O}
    (hb : ε₀ * ω < b) (h2 : R 2 (ε₀ * ω) b) :
    ε₀ * (ω + 1) ≤ b :=
  (firstPair_least_all_n hR hn hb h2).2

/-- **Wilken (2020) Theorem 21.13 (exact `firstSource` & `firstTarget`):**
In every pure `R_n` (`n ≥ 2`), `firstSource R = ε₀ * ω` and `firstTarget R = ε₀ * (ω + 1)`. -/
theorem firstPair_eq_all_n {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) :
    firstSource R = ε₀ * ω ∧ firstTarget R = ε₀ * (ω + 1) := by
  have h1 : R 2 (ε₀ * ω) (ε₀ * (ω + 1)) := firstPair_edge_all_n hR hn
  have hsrc_le : firstSource R ≤ ε₀ * ω :=
    RnFirstPairMinima.firstSource_le eps0_mul_omega_lt_eps0_mul_omega_succ h1
  have htgt_le : firstTarget R ≤ ε₀ * (ω + 1) :=
    RnFirstPairMinima.firstTarget_le eps0_mul_omega_lt_eps0_mul_omega_succ h1
  have hEx : RnFirstPairMinima.HasStrictSecond R :=
    ⟨ε₀ * ω, ε₀ * (ω + 1), eps0_mul_omega_lt_eps0_mul_omega_succ, h1⟩
  have hMin := RnFirstPairMinima.firstPair_minima hR (by omega) hn hEx
  have hge := firstPair_least_all_n hR hn hMin.1 hMin.2
  exact ⟨le_antisymm hsrc_le hge.1, le_antisymm htgt_le hge.2⟩

/-- **Wilken (2020) Theorem 21.13 (`≤₁`-chain structure):** In every pure `R_n` (`n ≥ 2`),
`ε₀` is the least `≤₁`-predecessor of `ε₀ * ω`, `R 1 (ε₀ * ω) (ε₀ * (ω + 1))`, and
`R 1 (ε₀ * k) (ε₀ * (ω + 1))` for every `k ≥ 1`. -/
theorem firstPair_row1_chain_all_n {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) :
    R 1 ε₀ (ε₀ * ω) ∧
    (∀ u < ε₀, ¬ R 1 u (ε₀ * ω)) ∧
    R 1 (ε₀ * ω) (ε₀ * (ω + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → R 1 (ε₀ * (k : O)) (ε₀ * (ω + 1))) := by
  have hAgree := pureRn_agree_pureR2_below_coreBound hR hn
  have hfp2 := firstPair_eq_of_presents RnWilken313.presents_rows
  have hR1_agree_R2 : ∀ y < ε₀ * (ω + 1), ∀ x, rows2 1 x y ↔ RnFirstPairWitness.S1 1 x y := by
    intro y hy x
    exact RnInitialReduct.first_agreement_of_pairTargets RnWilken313.presents_rows
      RnFirstPairWitness.S1_presents
      (fun u v hlt huv => by
        have := RnFirstPairMinima.firstTarget_le hlt huv
        rw [hfp2.2] at this
        exact this)
      y hy.le x
  have h2_to_1 : R 1 (ε₀ * ω) (ε₀ * (ω + 1)) :=
    rows2_imp_rows1_gen hR hn (firstPair_edge_all_n hR hn)
  have hto_w : ∀ k : ℕ, 1 ≤ k → R 1 (ε₀ * (k : O)) (ε₀ * ω) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj_le : ((j : O) + 1) ≤ ω := by simp
    have hmul_le : ε₀ * ((j : O) + 1) ≤ ε₀ * ω :=
      (mul_le_mul_iff_of_pos_left (epsilon_pos 0)).2 hj_le
    have hS1_k : RnFirstPairWitness.S1 1 (ε₀ * ((j : O) + 1)) (ε₀ * ω) :=
      (RnFirstPairWitness.S1_one _ _).mpr (RnFirstPairWitness.reach_mul j (ε₀ * ω) hmul_le)
    have hr2_k : rows2 1 (ε₀ * ((j : O) + 1)) (ε₀ * ω) :=
      (hR1_agree_R2 _ eps0_mul_omega_lt_eps0_mul_omega_succ _).mpr hS1_k
    have := (hAgree (ε₀ * ω) eps0_mul_omega_lt_coreBound.le 1 (by omega) _).mpr hr2_k
    simpa [Nat.cast_succ] using this
  refine ⟨by simpa using hto_w 1 le_rfl, ?_, h2_to_1, ?_⟩
  · intro u hu h1
    have hr2 : rows2 1 u (ε₀ * ω) :=
      (hAgree (ε₀ * ω) eps0_mul_omega_lt_coreBound.le 1 (by omega) u).mp h1
    have hs1 : RnFirstPairWitness.S1 1 u (ε₀ * ω) :=
      (hR1_agree_R2 _ eps0_mul_omega_lt_eps0_mul_omega_succ u).mp hr2
    have hmin := RnKappaRecursion.pureR1_min1_eps0 RnFirstPairWitness.S1_presents
    exact hmin u hu (rows1_between_gen RnFirstPairWitness.S1_presents le_rfl
      hu.le eps0_lt_eps0_mul_omega.le hs1)
  · intro k hk
    exact rows1_trans_gen hR (by omega) (hto_w k hk) h2_to_1

/-! ### 5. Wilken (2020) Lemma 21.7(5) Lower Bounds -/

/-- **Wilken (2020) Lemma 21.7(5) (pure `R_n` lower bound):** For `1 ≤ m < n`,
every proper `R k a c` (`m + 1 ≤ k ≤ n`, `a < c`) in a pure `R_n` presentation
satisfies `coreBoundN m < c`. -/
theorem lemma_21_7_5_pureRn {R : Rows} {m n : ℕ}
    (hR : presents (· ≤ n) false R) (hm : 1 ≤ m) (hmn : m < n)
    {k : ℕ} (hk1 : m + 1 ≤ k) (hkn : k ≤ n) {a c : O} (hac : a < c) (hRac : R k a c) :
    coreBoundN m < c :=
  no_proper_higher_row_le_coreBoundN hR hm (fun _ _ hrm => hrm.trans hmn.le) k hk1 hkn a c hac hRac

/-- In every pure `R_n` (`n ≥ 2`), the least `<₂`-target strictly exceeds the
`R₁` core bound `coreBoundN 1 = ε₀`. -/
theorem least_target_2_gt_1_all_n {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) :
    coreBoundN 1 < firstTarget R := by
  rw [coreBoundN_one_eq_eps0, (firstPair_eq_all_n hR hn).2]
  exact eps0_lt_eps0_mul_omega_succ

/-- For every `n ≥ 3`, every proper higher-row edge `R k a c` (`3 ≤ k ≤ n`, `a < c`)
in a pure `R_n` presentation satisfies `coreBound < c`. -/
theorem higher_row_above_coreBound_all_n {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 3 ≤ n)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) {a c : O} (hac : a < c) (hRac : R k a c) :
    coreBound < c := by
  rw [← coreBoundN_two_eq_coreBound]
  exact lemma_21_7_5_pureRn hR (by omega) (by omega) hk3 hkn hac hRac

/-! ### 6. Exact Core-`R₂` Landmark Transfer to All Pure `R_n` (`n ≥ 2`) -/

/-- In every pure `R_n` (`n ≥ 2`), `σ = ε_(ω^ω)` is NOT a hard wall. -/
theorem sigma_not_hardWall_all_n {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) :
    ¬ HardWall R (ε_ (ω ^ ω)) := by
  have hσ_lt : (ε_ (ω ^ ω) : O) < coreBound :=
    sigma_nu_lt_coreBound.1.trans sigma_nu_lt_coreBound.2
  rw [pureRn_hardWall_iff_mem_canonicalRange hR hn hσ_lt]
  have hσ_eq := RnSigmaExactUnconditional.sigma_eq_eps_omega_omega RnWilken313.presents_rows
  rw [← hσ_eq]
  intro hmem
  obtain ⟨c, hc, hval⟩ := hmem
  have hv : valueIs rows2 2 c RnLimitIterationCode.iterationSup := by
    rw [← hval, ← RnCodedMinima.codeValue_eq_canonical RnWilken313.presents_rows hc]
    exact RnCodedMinima.codeValue_valueIs RnWilken313.presents_rows hc
  exact RnHardWallSigma.iterationSup_not_valueIs RnWilken313.presents_rows hc hv

/-- In every pure `R_n` (`n ≥ 2`), `ν = ε_(ω^ω) * (ω + 1) + ω + 1` IS a hard wall. -/
theorem nu_hardWall_all_n {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) :
    HardWall R (ε_ (ω ^ ω) * (ω + 1) + ω + 1 : O) := by
  have hν_lt : (ε_ (ω ^ ω) * (ω + 1) + ω + 1 : O) < coreBound := sigma_nu_lt_coreBound.2
  rw [pureRn_hardWall_iff_mem_canonicalRange hR hn hν_lt]
  have hν_eq := RnSigmaExactUnconditional.nu_eq_eps_omega_omega
  rw [← hν_eq]
  exact ⟨RnSigmaOmegaBound.sOmegaCode, RnSigmaOmegaBound.sOmegaCode_pattern, rfl⟩

/-- In every pure `R_n` (`n ≥ 2`), `σ = ε_(ω^ω)` is `≤₁`-minimal and
`ν = ε_(ω^ω) * (ω + 1) + ω + 1` is its exact `≤₁`-horizon (`IsLh (R 1) σ ν`). -/
theorem sigma_min1_and_nu_isLh_all_n {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) :
    Min1 (R 1) (ε_ (ω ^ ω)) ∧
    IsLh (R 1) (ε_ (ω ^ ω)) (ε_ (ω ^ ω) * (ω + 1) + ω + 1) := by
  have hσ_eq := RnSigmaExactUnconditional.sigma_eq_eps_omega_omega RnWilken313.presents_rows
  have hν_eq := RnSigmaExactUnconditional.nu_eq_eps_omega_omega
  have hσ_lt : (ε_ (ω ^ ω) : O) < coreBound :=
    sigma_nu_lt_coreBound.1.trans sigma_nu_lt_coreBound.2
  have hν_lt : (ε_ (ω ^ ω) * (ω + 1) + ω + 1 : O) < coreBound := sigma_nu_lt_coreBound.2
  have hAgree := pureRn_agree_pureR2_below_coreBound hR hn
  have hmin2 : Min1 (rows2 1) RnLimitIterationCode.iterationSup :=
    (iterationSup_next_value RnWilken313.presents_rows).1
  have hlh2 : IsLh (rows2 1) RnLimitIterationCode.iterationSup RnSigmaOmegaBound.sOmegaValue :=
    (RnNu.next RnWilken313.presents_rows).1
  rw [hσ_eq, hν_eq] at hlh2
  rw [hσ_eq] at hmin2
  have hν_W : HardWall R (ε_ (ω ^ ω) * (ω + 1) + ω + 1 : O) := nu_hardWall_all_n hR hn
  refine ⟨?_, ?_, ?_⟩
  · intro u hu hR1
    exact hmin2 u hu ((hAgree _ hσ_lt.le 1 (by omega) u).mp hR1)
  · exact (hAgree _ hν_lt.le 1 (by omega) _).mpr hlh2.1
  · intro z hz
    by_contra hgt
    push Not at hgt
    exact hν_W (ε_ (ω ^ ω)) sigma_nu_lt_coreBound.1.le z hgt hz

/-! ### 7. `R1Calculator` Sub-`ε₀` Corroboration (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nZero : NONote := ⟨ONote.zero, by decide⟩
private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaMul2 : NONote := ⟨ONote.oadd nOne.val 2 ONote.zero, by decide⟩
private def nOmegaMul2Plus1 : NONote := ⟨ONote.oadd nOne.val 2 nOne.val, by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmegaSqPlus2 : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩

theorem check_r1_endpoint_zero : endpoint nZero.val = nZero.val := by decide
theorem check_r1_endpoint_omega : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem check_r1_endpoint_omegaMul2 : endpoint nOmegaMul2.val = nOmegaMul2Plus1.val := by decide
theorem check_r1_endpoint_omegaSq : endpoint nOmegaSq.val = nOmegaSqPlus2.val := by decide
theorem check_r1_endpoint_omegaPowOmega : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide
theorem check_r1_interval_omegaMul2 : intervalCheck nOmegaMul2 nOmegaMul2Plus1 = true := by decide
theorem check_r1_interval_omegaSq : intervalCheck nOmegaSq nOmegaSqPlus2 = true := by decide
theorem check_r1_interval_omegaPowOmega : intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by decide

end R1CalculatorChecks

/-! ### 8. Axiom Audit -/

#print axioms pureRn_agree_pureR2_below_coreBound
#print axioms pureRn_hardWall_iff_rows2_below_coreBound
#print axioms pureRn_hardWall_iff_mem_canonicalRange
#print axioms firstPair_edge_all_n
#print axioms firstPair_least_all_n
#print axioms firstPair_target_least_all_n
#print axioms firstPair_eq_all_n
#print axioms firstPair_row1_chain_all_n
#print axioms lemma_21_7_5_pureRn
#print axioms least_target_2_gt_1_all_n
#print axioms higher_row_above_coreBound_all_n
#print axioms sigma_nu_lt_coreBound
#print axioms sigma_not_hardWall_all_n
#print axioms nu_hardWall_all_n
#print axioms sigma_min1_and_nu_isLh_all_n
#print axioms check_r1_endpoint_omegaSq
#print axioms check_r1_interval_omegaSq
#print axioms check_r1_endpoint_omegaPowOmega
#print axioms check_r1_interval_omegaPowOmega

end LogicUnity.CrossRepo.RnWilken2020Thm2113AllN
