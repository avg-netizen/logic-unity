import LogicUnity.CrossRepo.WilkenBridgeFirstBandLimitWalls
import LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction
import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
import LogicUnity.CrossRepo.WilkenLocationAgreement

/-!
# First-band (`< φ(2, 0)`) native terminal wall recursion and unconditional full agreement

This module closes the entire first Veblen band `x < unit = φ(2, 0)` unconditionally:

1. **Uniform native terminal wall lower bound (`first_band_native_wall_lower_of_dvd`,
   `first_band_native_wall_lower`)**: for every `η < φ(2, 0)`,
   `ε_ η * (ω + 1) + lhVal (logend η) ≤ lhVal (ε_ η)`.
   Proved by `Ordinal.limitRecOn j` for `(ω : O) ^ j ∣ η`:
   - `j = 0`: `terminal_wall_omega_bounds`;
   - `j + 1`: `cofinal_opow_dvd` + `omega_tail_succ_of_cofinal_copy`;
   - limit `j`: supremum to `kappaVal R j`, then `smallInterval_recurrence` lifting
     `R 1 (kappaVal R j) (lhVal j)` across the terminal block `[ε_ η * (ω + 1), lhVal (ε_ η)]`.

2. **Exact native terminal wall recursion (`first_band_native_wall_exact`)**: for every `η < φ(2, 0)`,
   `lhVal (ε_ η) = ε_ η * (ω + 1) + lhVal (logend η)`.
   The matching upper bound is proved by strong induction on `η`:
   - `logend η = 0`: `eps0_full_repaired_comparison` (for `η = 0`) and
     `nextEps_full_repaired_comparison` (for successor `η`);
   - `z = logend η > 0`: write `η = η₀ + ω ^ z` via `lastSplit_spec`. Place a canonical positive
     seed `Y_pre` for `lhVal (ε_ η₀)` inside the `(u, v) = (a * ω, a * (ω + 1))` gap (when `η₀ > 0`)
     and a canonical positive seed `Y_tail` for `lhVal z` inside `(v, lhVal a)`. If
     `v + lhVal z < lhVal a`, reflecting via `R 1 a (lhVal a)` yields a minimal witness `u₀ < a`.
     Non-epsilon hosts `b = kIndex u₀` are eliminated globally by `isLhK_two_self_of_min1`,
     `kappaVal_rowOne_double_iff_epsilon`, and `min1_shift_iff`; epsilon hosts `b = ε_ γ` (`γ < η`)
     are pinned to `u₀ = b * ω`, `v' = b * (ω + 1)` by `non_initial_row1_same_address_cell` and
     `lh2_nuVal_zero`/`lh2_nuVal_succ_eq_self`, where `Y_pre` forces `η₀ < γ` (hence `logend γ < z`)
     while `Y_tail` forces `lhVal z ≤ lhVal (logend γ)`, a contradiction.

3. **Unconditional full-segment agreement below `φ(2, 0)`**:
   Combining `first_band_native_wall_exact`, `first_band_repaired_wall_reduction`, and
   `all_walls_below_gamma0_iff_limit_eps` yields:
   - `below_phi_two_unconditional`: `∀ x < φ(2, 0), kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x`;
   - `first_band_full_agreement`: full 5-way native / repaired-Wilken agreement
     (`κ`, `μ`, full `ν`, `ExactWall`, `lh2`) at every `ε_ η < φ(2, 0)`;
   - `first_band_agreement_wilken`: `∀ η < φ(2, 0), WilkenLocation.Agreement R (ε_ η)`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open RnSerialCalibration (rows2_rows1 rows_le)
open RnCanonicalValueLimit
open RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open DotWilkenHeight
open RnQ2DirectUpper (unit unit_epsilon_fixed unit_exponential_fixed)
open DotWilkenBridgeFirstVeblenBand (native_mu_eq_omega_below_phi_two)
open DotWilkenBridgeWilkenFirstBand (pure_mu_bridge_below_phi_two)
open DotWilkenBridgeFirstBandTails (first_veblen_lt_gamma first_veblen_lt_answer
  kappa_fixed_below_first_veblen opow_dvd_opow_of_le cofinal_opow_dvd)
open DotWilkenBridgeOmegaTerminal (finite_native_nu_at_mu_omega native_nu_omega_exact
  terminal_wall_omega_bounds native_pair_at_mu_omega)
open DotWilkenBridgeOmegaCopy (omegaTail omega_tail_succ_of_cofinal_copy)
open DotWilkenBridgeBlockFold
open DotWilkenBridgeCellFold
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower address_grid_dvd positive_residue_rows)
open DotWilkenBridgeNativePairFold (non_initial_row1_same_address_cell)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeFullCommonNu (native_repaired_nu_entire_common_domain)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeFirstBandLimitWalls (first_band_repaired_wall_reduction first_band_native_lh2)
open WilkenBridgeSuccEpsAndE4Walls (eps0_full_repaired_comparison nextEps_full_repaired_comparison)
open WilkenBridgeNonEpsWallReduction (all_walls_below_gamma0_iff_limit_eps)
open WilkenLocation (ExactWall Agreement)
open RnSigmaExactUnconditional (omega_mul_lim)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: Elementary `logend` and first-band helpers -/

private theorem eps_lt_unit {η : O} (small : η < unit) : ε_ η < unit :=
  ((veblen_right_strictMono 1) small).trans_eq unit_epsilon_fixed

private theorem lt_eps_of_lt_unit {η : O} (small : η < unit) : η < ε_ η := by
  have hle : η ≤ ε_ η := by
    have h := (isNormal_veblen 1).strictMono.id_le η
    rw [HeightThetaGammaZero.veblen_one_eq_epsilon] at h
    exact h
  refine hle.lt_of_ne fun heq => ?_
  have hmem : η ∈ Set.range (deriv (veblen 1)) := by
    rw [mem_range_deriv (isNormal_veblen 1)]
    rw [HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact heq.symm
  obtain ⟨ξ, hξ⟩ := hmem
  have hunit : unit = deriv (veblen 1) 0 := by
    change veblen 2 0 = deriv (veblen 1) 0
    rw [show (2 : O) = 1 + 1 by norm_num, veblen_add_one]
  have hle : unit ≤ η := by
    rw [hunit, ← hξ]
    exact (isNormal_deriv (veblen 1)).monotone zero_le
  exact small.not_ge hle

private theorem gamma0_lt_towerID_one : (Γ₀ : O) < towerID 1 :=
  DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸
    DotWilkenBridgeBHOArithmeticDonors.donor_lt_BHO 2

private theorem unit_lt_towerID_one : unit < towerID 1 :=
  first_veblen_lt_gamma.trans gamma0_lt_towerID_one

/-- For every nonzero `η`, `ω ^ (logend η) ∣ η`. -/
theorem opow_logend_dvd {η : O} (hη : η ≠ 0) : (ω : O) ^ logend η ∣ η := by
  have hsp := lastSplit_spec hη
  rw [opow_logend hη]
  have h := dvd_add hsp.2.2.2 (dvd_refl (lastSplit η).2)
  rwa [← hsp.1] at h

/-- If `η = (lastSplit η).1 + ω ^ (logend η)` (`η ≠ 0`), then every `γ` strictly between
`(lastSplit η).1` and `η` satisfies `logend γ < logend η`. -/
theorem logend_lt_of_between_lastSplit {η γ : O} (hη : η ≠ 0)
    (hlo : (lastSplit η).1 < γ) (hhi : γ < η) : logend γ < logend η := by
  have hsp := lastSplit_spec hη
  by_cases hγ : γ = 0
  · subst hγ
    exact absurd hlo (not_lt_of_ge zero_le)
  by_contra! hle
  have hw_dvd_γ : (ω : O) ^ logend η ∣ γ :=
    dvd_trans (opow_dvd_opow_of_le hle) (opow_logend_dvd hγ)
  have hw_dvd_pre : (ω : O) ^ logend η ∣ (lastSplit η).1 := by
    rw [opow_logend hη]; exact hsp.2.2.2
  obtain ⟨q0, hq0⟩ := hw_dvd_pre
  obtain ⟨q1, hq1⟩ := hw_dvd_γ
  have hwp : 0 < (ω : O) ^ logend η := opow_pos _ omega0_pos
  have hq_lt : q0 < q1 := by
    rw [hq0, hq1] at hlo
    exact (Ordinal.isNormal_mul_right hwp).strictMono.lt_iff_lt.1 hlo
  have hη_le : η ≤ γ := by
    have hsplit : η = (lastSplit η).1 + (ω : O) ^ logend η := by
      rw [opow_logend hη]; exact hsp.1
    calc η = (lastSplit η).1 + (ω : O) ^ logend η := hsplit
      _ = (ω : O) ^ logend η * (q0 + 1) := by rw [hq0, mul_add_one]
      _ ≤ (ω : O) ^ logend η * q1 := mul_le_mul_right (Order.add_one_le_of_lt hq_lt) _
      _ = γ := hq1.symm
  exact hhi.not_ge hη_le

/-- Every `γ < ω ^ z` satisfies `logend γ < z` when `0 < z`. -/
theorem logend_lt_of_lt_opow {z γ : O} (hz : 0 < z) (hγ : γ < (ω : O) ^ z) :
    logend γ < z := by
  by_cases h0 : γ = 0
  · simpa [h0, logend] using hz
  · by_contra! hle
    have hd : (ω : O) ^ z ∣ γ := dvd_trans (opow_dvd_opow_of_le hle) (opow_logend_dvd h0)
    obtain ⟨q, hq⟩ := hd
    have hqp : 0 < q := by
      by_contra! hq0
      rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
      exact h0 hq
    exact hγ.not_ge (hq ▸ Ordinal.le_mul_left _ hqp)

/-- For any `j + 1 < A`, `lhVal (j + 1) = lhVal j + 1`. -/
theorem lhVal_succ_eq {R : Rows} (hR : presents (· ≤ 2) false R) {j : O} (hj : j + 1 < A) :
    lhVal (j + 1) = lhVal j + 1 := by
  have hk := kappaVal_succ hR hj
  have hle := kappaVal_le_lhVal hR hj
  apply le_antisymm
  · have hsucc := lhVal_add_opow hR (γ := j) (β := 0) (by simpa only [opow_zero] using hj)
    simpa only [opow_zero, lhVal_zero, add_zero, hk] using hsucc.le
  · exact hk.symm.trans_le hle

/-- Every epsilon number strictly below `unit = φ(2, 0)` is `ε_ η` for some `η < unit`. -/
theorem exists_index_lt_unit_of_isEps {α : O} (hα : α < unit) (hE : IsEps α) :
    ∃ η < unit, ε_ η = α := by
  have hm : α ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    have eb : b = 0 := Order.lt_one_iff.mp hb
    subst b
    simpa [veblen_zero] using (show (ω : O) ^ α = α from hE)
  obtain ⟨η, hη⟩ := hm
  rw [HeightThetaGammaZero.veblen_one_eq_epsilon] at hη
  have hηu : η < unit := by
    rw [← unit_epsilon_fixed, ← hη] at hα
    exact (veblen_right_strictMono 1).lt_iff_lt.1 hα
  exact ⟨η, hηu, hη⟩

private theorem eps_succ_eq_nextEps (γ : O) : ε_ (γ + 1) = nextEps (ε_ γ) := by
  apply le_antisymm
  · have hlt : ε_ γ < nextEps (ε_ γ) := lt_nextEps (ε_ γ)
    have hmem : nextEps (ε_ γ) ∈ Set.range (veblen 1) := by
      rw [mem_range_veblen one_ne_zero]
      intro b hb
      have eb : b = 0 := Order.lt_one_iff.mp hb
      subst b
      simpa [veblen_zero] using nextEps_isEps (ε_ γ)
    obtain ⟨ζ, hζ⟩ := hmem
    rw [HeightThetaGammaZero.veblen_one_eq_epsilon] at hζ
    have hγζ : γ < ζ := by
      rw [← hζ] at hlt
      exact (veblen_right_strictMono 1).lt_iff_lt.1 hlt
    rw [← hζ]
    exact (veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt hγζ)
  · exact nextEps_le_of_lt_eps
      ((veblen_right_strictMono 1) (lt_add_one γ)) (omega0_opow_epsilon _)

private theorem dvd_pos_le {w η : O} (hη : 0 < η) (hd : w ∣ η) : w ≤ η := by
  obtain ⟨q, hq⟩ := hd
  have hqp : 0 < q := by
    by_contra! hq0
    rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
    exact hη.ne' hq
  exact hq ▸ Ordinal.le_mul_left w hqp

/-! ### Section 2: Uniform first-band native terminal wall lower bound -/

/-- **Uniform first-band native terminal wall lower bound by index divisibility**:
for every `j < unit` and every `0 < η < unit` with `ω ^ j ∣ η`,
`omegaTail R (ε_ η) (lhVal j) ≤ lhVal (ε_ η)`. -/
theorem first_band_native_wall_lower_of_dvd {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ j < unit, ∀ η : O, 0 < η → η < unit → (ω : O) ^ j ∣ η →
      omegaTail R (ε_ η) (lhVal j) ≤ lhVal (ε_ η) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro _ η _ hη _
    have ea : ε_ η < unit := eps_lt_unit hη
    have ep : (ω : O) ^ (ε_ η) = ε_ η := omega0_opow_epsilon _
    have aa := ea.trans first_veblen_lt_answer
    simpa only [omegaTail, lhVal_zero, add_zero] using
      (terminal_wall_omega_bounds hR aa ep (native_mu_eq_omega_below_phi_two hR ea ep)).1
  | add_one j ih =>
    intro hj1 η hηp hηu hdvd
    have hj : j < unit := (lt_add_one j).trans hj1
    have ea : ε_ η < unit := eps_lt_unit hηu
    have ep : (ω : O) ^ (ε_ η) = ε_ η := omega0_opow_epsilon _
    have aa : ε_ η < A := ea.trans first_veblen_lt_answer
    have μa : muVal R (ε_ η) = ω := native_mu_eq_omega_below_phi_two hR ea ep
    have ka : kappaVal R (ε_ η) = ε_ η := kappa_fixed_below_first_veblen hR ea.le ep
    have hdvd_j : (ω : O) ^ j ∣ η := dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd
    have reach : omegaTail R (ε_ η) (lhVal j) ≤ lhVal (ε_ η) := ih hj η hηp hηu hdvd_j
    have j_lt_η : j < η :=
      (lt_add_one j).trans_le ((right_le_opow (j + 1) one_lt_omega0).trans (dvd_pos_le hηp hdvd))
    have j_lt_a : j < ε_ η := j_lt_η.trans (lt_eps_of_lt_unit hηu)
    have lhj_lt_k : lhVal j < kappaVal R (ε_ η) := lhVal_lt_kappaVal_of_lt hR j_lt_a aa
    have hη_lim : IsSuccLimit η := by
      have hω_dvd : (ω : O) ∣ η := by
        simpa only [opow_one] using
          dvd_trans (opow_dvd_opow_of_le (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j)))) hdvd
      obtain ⟨q, hq⟩ := hω_dvd
      have hqp : 0 < q := by
        by_contra! hq0
        rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
        exact hηp.ne' hq
      rw [hq]
      exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hqp
    have cof : ∀ z < ε_ η, ∃ β, z < β ∧ β < ε_ η ∧ (ω : O) ^ β = β ∧ muVal R β = ω ∧
        omegaTail R β (lhVal j) ≤ lhVal β := by
      intro z hz
      have hsup : ε_ η = ⨆ δ : Set.Iio η, ε_ δ.1 := by
        simpa only [HeightThetaGammaZero.veblen_one_eq_epsilon] using
          (isNormal_veblen 1).apply_of_isSuccLimit hη_lim
      rw [hsup] at hz
      obtain ⟨⟨δ, hδη⟩, hzδ⟩ := (Ordinal.lt_iSup_iff).1 hz
      obtain ⟨γ, hδγ, hγη, hγdvd⟩ := cofinal_opow_dvd hηp hdvd δ hδη
      have hγp : 0 < γ := zero_le.trans_lt hδγ
      have hγu : γ < unit := hγη.trans hηu
      have eγ : ε_ γ < unit := eps_lt_unit hγu
      have epγ : (ω : O) ^ (ε_ γ) = ε_ γ := omega0_opow_epsilon _
      refine ⟨ε_ γ, hzδ.trans ((veblen_right_strictMono 1) hδγ),
        (veblen_right_strictMono 1) hγη, epγ,
        native_mu_eq_omega_below_phi_two hR eγ epγ, ih hj γ hγp hγu hγdvd⟩
    have bc : omegaTail R (ε_ η) (lhVal j) + 1 < coreBound := by
      have hlt : omegaTail R (ε_ η) (lhVal j) < coreBound :=
        reach.trans_lt (lhVal_lt_coreBound aa)
      exact (HeightCoreThetaDichotomy.coreBound_isSuccLimit).add_one_lt hlt
    have hR1 : R 1 (kappaVal R (ε_ η)) (omegaTail R (ε_ η) (lhVal j) + 1) :=
      omega_tail_succ_of_cofinal_copy hR aa ep μa lhj_lt_k reach cof bc
    have hle : omegaTail R (ε_ η) (lhVal j) + 1 ≤ lhVal (ε_ η) :=
      (kappaVal_spec hR aa).2.1.2 hR1
    rw [lhVal_succ_eq hR (hj1.trans first_veblen_lt_answer)]
    simpa only [omegaTail, add_assoc] using hle
  | limit j hjlim ih =>
    intro hju η hηp hηu hdvd
    have ea : ε_ η < unit := eps_lt_unit hηu
    have ep : (ω : O) ^ (ε_ η) = ε_ η := omega0_opow_epsilon _
    have aa : ε_ η < A := ea.trans first_veblen_lt_answer
    have jA : j < A := hju.trans first_veblen_lt_answer
    obtain ⟨a1, ai⟩ := admissible_epsilon ep
    have j_le_η : j ≤ η :=
      (right_le_opow j one_lt_omega0).trans (dvd_pos_le hηp hdvd)
    have j_lt_a : j < ε_ η := j_le_η.trans_lt (lt_eps_of_lt_unit hηu)
    -- Step 1: reach `omegaTail R (ε_ η) (kappaVal R j)` by contradiction using `kIndex`
    have hreach_k : omegaTail R (ε_ η) (kappaVal R j) ≤ lhVal (ε_ η) := by
      by_contra! hlt
      have hbase : kappaVal R (ε_ η) * (ω + 1) ≤ lhVal (ε_ η) :=
        (terminal_wall_omega_bounds hR aa ep (native_mu_eq_omega_below_phi_two hR ea ep)).1
      let y := lhVal (ε_ η) - kappaVal R (ε_ η) * (ω + 1)
      have hxy : kappaVal R (ε_ η) * (ω + 1) + y = lhVal (ε_ η) :=
        Ordinal.add_sub_cancel_of_le hbase
      have hy_lt : y < kappaVal R j := by
        rw [omegaTail] at hlt
        exact (add_lt_add_iff_left _).1 (hxy.trans_lt hlt)
      have ht : kIndex y < j := (lt_kappaVal_iff_kIndex_lt hR jA).1 hy_lt
      have ht1 : kIndex y + 1 < j := hjlim.add_one_lt ht
      have hmem := (kIndex_eq_iff_mem_compI hR (ht.trans jA)).1 rfl
      have hy_lt_succ : y < lhVal (kIndex y + 1) := by
        rw [lhVal_succ_eq hR (ht1.trans jA)]
        exact Order.lt_add_one_iff.2 hmem.2
      have htdvd : (ω : O) ^ (kIndex y + 1) ∣ η := dvd_trans (opow_dvd_opow_of_le ht1.le) hdvd
      have hstep := ih (kIndex y + 1) ht1 (ht1.trans hju) η hηp hηu htdvd
      have hcontra : lhVal (ε_ η) < lhVal (ε_ η) :=
        (hxy.symm ▸ (add_lt_add_iff_left _).2 hy_lt_succ).trans_le hstep
      exact lt_irrefl _ hcontra
    -- Step 2: lift `R 1 (kappaVal R j) (lhVal j)` via `smallInterval_recurrence`
    have hkj_pos : 0 < kappaVal R j := hjlim.pos.trans_le (le_kappaVal hR jA)
    have hkj_le_lhj : kappaVal R j ≤ lhVal j := kappaVal_le_lhVal hR jA
    have hlhj_le_ka : lhVal j ≤ kappaVal R (ε_ η) :=
      (lhVal_lt_kappaVal_of_lt hR j_lt_a aa).le
    have hRj : R 1 (kappaVal R j) (lhVal j) := (kappaVal_spec hR jA).2.1.1
    have hRlift : R 1 (omegaTail R (ε_ η) (kappaVal R j)) (omegaTail R (ε_ η) (lhVal j)) :=
      (smallInterval_recurrence hR a1 aa ai (ω + 1) (kappaVal R j) (lhVal j)
        hkj_pos hkj_le_lhj hlhj_le_ka).1.2 hRj
    have hka_le_w : kappaVal R (ε_ η) ≤ omegaTail R (ε_ η) (kappaVal R j) :=
      (Ordinal.le_mul_left _ (omega0_pos.trans (lt_add_one _))).trans le_self_add
    have hRbase : R 1 (kappaVal R (ε_ η)) (omegaTail R (ε_ η) (kappaVal R j)) :=
      (laws hR).between (kappaVal_spec hR aa).2.1.1 hka_le_w hreach_k
    exact (kappaVal_spec hR aa).2.1.2 ((laws hR).trans hRbase hRlift)

/-- **Uniform first-band native terminal wall lower bound**:
for every `η < φ(2, 0)`, `ε_ η * (ω + 1) + lhVal (logend η) ≤ lhVal (ε_ η)`. -/
theorem first_band_native_wall_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (hη : η < unit) :
    ε_ η * (ω + 1) + lhVal (logend η) ≤ lhVal (ε_ η) := by
  have ea : ε_ η < unit := eps_lt_unit hη
  have ep : (ω : O) ^ (ε_ η) = ε_ η := omega0_opow_epsilon _
  have ka : kappaVal R (ε_ η) = ε_ η := kappa_fixed_below_first_veblen hR ea.le ep
  by_cases h0 : η = 0
  · subst h0
    have aa := ea.trans first_veblen_lt_answer
    simpa only [logend, ite_true, lhVal_zero, add_zero, ka] using
      (terminal_wall_omega_bounds hR aa ep (native_mu_eq_omega_below_phi_two hR ea ep)).1
  · have hstep := first_band_native_wall_lower_of_dvd hR (logend η)
      ((logend_le_self η).trans_lt hη) η (pos_iff_ne_zero.2 h0) hη (opow_logend_dvd h0)
    simpa only [omegaTail, ka] using hstep

/-! ### Section 3: Exact first-band native terminal wall recursion (`< φ(2, 0)`) -/

/-- Canonical positive-seed rank with explicit `p ≤ m` bound on every seed element. -/
private theorem canonical_positive_seed_rank_le {R : Rows} (hR : presents (· ≤ 2) false R)
    {m : O} (hm : m ∈ canonicalRange 2) :
    ∃ Y : Finset O, (∀ p ∈ Y, 0 < p ∧ p ≤ m) ∧
      ∀ f : O → O, SeedMap R Y f → (∀ p ∈ Y, 0 < f p) →
        ∀ t : O, (∀ p ∈ Y, f p ≤ t) → m ≤ t := by
  obtain ⟨c, hV, hE⟩ := hm
  have hW : valueIs R 2 c m := by
    rw [← hE, ← codeValue_eq_canonical hR hV]
    exact codeValue_valueIs hR hV
  obtain ⟨⟨g, hg, h1, h2⟩, hMin⟩ := hW
  let Y := (Finset.univ.image g).filter (fun x => 0 < x)
  have hgm (i : Fin (size c)) : g i ≤ m := h2 ⟨i, rfl⟩
  have hmem (i : Fin (size c)) (hp : 0 < g i) : g i ∈ Y :=
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hp⟩
  refine ⟨Y, ?_, ?_⟩
  · intro p hp
    obtain ⟨hI, hpos⟩ := Finset.mem_filter.1 hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hI
    exact ⟨hpos, hgm i⟩
  · intro f hF hf0 t hft
    let g' : Fin (size c) → O := fun i => if g i = 0 then 0 else f (g i)
    have rels : ∀ i j : Fin (size c), ∀ k ≤ 2, R k (g i) (g j) → R k (g' i) (g' j) := by
      intro i j k hk H
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · have lij := (hR.1 _ _).1 H
        apply (hR.1 _ _).2
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · simp only [g', if_pos iz, zero_le]
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact (hF.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt).le
        · simp [g', Oeq]
      · have lij := (laws hR).le H
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · have J : 0 < A := RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0
            have B := (kappaVal_spec hR J).2.1.2
            rw [kappaVal_zero hR, lhVal_zero] at B
            rw [iz] at H Olt
            exact (Olt.not_ge (B H)).elim
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact hF.2.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt H
        · have I : g' i = g' j := by simp [g', Oeq]
          rw [I]; exact (laws hR).refl _
      · have lij := (laws hR).le (rows2_rows1 hR H)
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · have J : 0 < A := RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0
            have B := (kappaVal_spec hR J).2.1.2
            rw [kappaVal_zero hR, lhVal_zero] at B
            rw [iz] at H Olt
            exact (Olt.not_ge (B (rows2_rows1 hR H))).elim
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact hF.2.2 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt H
        · have I : g' i = g' j := by simp [g', Oeq]
          rw [I]; exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
    have hS : StrictMono g' := by
      intro i j hij
      have Olt := hg.1 hij
      by_cases iz : g i = 0
      · have jp : 0 < g j := iz ▸ Olt
        simp only [g', if_pos iz, if_neg jp.ne']
        exact hf0 _ (hmem j jp)
      · have ip : 0 < g i := pos_iff_ne_zero.2 iz
        simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
        exact hF.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt
    have hG' : covers R 2 c g' := ⟨hS, fun k hk i j e => rels i j k hk (hg.2 k hk i j e)⟩
    obtain ⟨i, hI⟩ := h1
    have hgmax : IsGreatest (Set.range g') (g' i) := by
      refine ⟨⟨i, rfl⟩, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact hS.monotone (hg.1.le_iff_le.1 ((hgm j).trans_eq hI.symm))
    have hB := hMin ⟨g', hG', hgmax⟩
    exact hB.trans (by
      by_cases iz : g i = 0
      · simp [g', iz]
      · simp only [g', if_neg iz]
        exact hft _ (hmem i (pos_iff_ne_zero.2 iz)))

/-- A first-band two-seed witness anchored at `u'`:
`u' < v'` with `R 2 u' v'`, `Y_pre` embedded inside `(u', v')`, and `Y_tail` embedded above `v'`
with `R 1 u' (f_tail p)`. -/
private def HasFirstBandSeed (R : Rows) (Y_pre Y_tail : Finset O) (u' : O) : Prop :=
  ∃ v' : O, ∃ f_pre f_tail : O → O,
    u' < v' ∧ R 2 u' v' ∧
    (∀ q ∈ Y_pre, u' < f_pre q ∧ f_pre q < v') ∧ SeedMap R Y_pre f_pre ∧
    (∀ p ∈ Y_tail, v' < f_tail p ∧ R 1 u' (f_tail p)) ∧ SeedMap R Y_tail f_tail

private theorem seedMap_comp {R : Rows} {Y : Finset O} {f g : O → O}
    (hf : SeedMap R Y f)
    (hg_lt : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → g (f x) < g (f y))
    (hg1 : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → R 1 (f x) (f y) → R 1 (g (f x)) (g (f y)))
    (hg2 : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → R 2 (f x) (f y) → R 2 (g (f x)) (g (f y))) :
    SeedMap R Y (fun x => g (f x)) :=
  ⟨fun x hx y hy hxy => hg_lt x hx y hy (hf.1 x hx y hy hxy),
   fun x hx y hy hxy hr => hg1 x hx y hy (hf.1 x hx y hy hxy) (hf.2.1 x hx y hy hxy hr),
   fun x hx y hy hxy hr => hg2 x hx y hy (hf.1 x hx y hy hxy) (hf.2.2 x hx y hy hxy hr)⟩

/-- Subtracting a `Min1` base `κ` from a `HasFirstBandSeed` witness above `κ` yields a strictly
smaller witness whenever `u' < κ + κ`. -/
private theorem hasFirstBandSeed_shift_down_min1 {R : Rows} (hR : presents (· ≤ 2) false R)
    {Y_pre Y_tail : Finset O} {κ u' : O} (hMin : Min1 (R 1) κ)
    (hκu : κ < u') (hW : HasFirstBandSeed R Y_pre Y_tail u') :
    HasFirstBandSeed R Y_pre Y_tail (u' - κ) := by
  obtain ⟨v', f_pre, f_tail, huv, h2, hpreB, hpreM, htailB, htailM⟩ := hW
  have hsub (x : O) (hx : κ < x) : κ + (x - κ) = x ∧ 0 < x - κ := by
    have heq := Ordinal.add_sub_cancel_of_le hx.le
    refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_⟩
    rw [hz, add_zero] at heq
    exact hx.ne heq
  have hu := hsub u' hκu
  have hv := hsub v' (hκu.trans huv)
  have hpreS (q : O) (hq : q ∈ Y_pre) := hsub (f_pre q) (hκu.trans (hpreB q hq).1)
  have htailS (p : O) (hp : p ∈ Y_tail) := hsub (f_tail p) ((hκu.trans huv).trans (htailB p hp).1)
  have hlt_sub {x y : O} (hx : κ < x) (hxy : x < y) : x - κ < y - κ := by
    rw [← add_lt_add_iff_left κ, (hsub x hx).1, (hsub y (hx.trans hxy)).1]
    exact hxy
  have hR1_sub {x y : O} (hx : κ < x) (hxy : x < y) (hr : R 1 x y) : R 1 (x - κ) (y - κ) := by
    have hlt := hlt_sub hx hxy
    have h := (min1_shift_iff hR hMin (hsub x hx).2 hlt.le).1.1
    rw [(hsub x hx).1, (hsub y (hx.trans hxy)).1] at h
    exact h hr
  have hR2_sub {x y : O} (hx : κ < x) (hxy : x < y) (hr : R 2 x y) : R 2 (x - κ) (y - κ) := by
    have hlt := hlt_sub hx hxy
    have h := (min1_shift_iff hR hMin (hsub x hx).2 hlt.le).2.1
    rw [(hsub x hx).1, (hsub y (hx.trans hxy)).1] at h
    exact h hr
  refine ⟨v' - κ, fun q => f_pre q - κ, fun p => f_tail p - κ,
    hlt_sub hκu huv, hR2_sub hκu huv h2, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨hlt_sub hκu (hpreB q hq).1, hlt_sub (hκu.trans (hpreB q hq).1) (hpreB q hq).2⟩
  · exact seedMap_comp (g := fun x => x - κ) hpreM
      (fun x hx _ _ h => hlt_sub (hκu.trans (hpreB x hx).1) h)
      (fun x hx _ _ h hr => hR1_sub (hκu.trans (hpreB x hx).1) h hr)
      (fun x hx _ _ h hr => hR2_sub (hκu.trans (hpreB x hx).1) h hr)
  · intro p hp
    exact ⟨hlt_sub (hκu.trans huv) (htailB p hp).1,
      hR1_sub hκu (huv.trans (htailB p hp).1) (htailB p hp).2⟩
  · exact seedMap_comp (g := fun x => x - κ) htailM
      (fun x hx _ _ h => hlt_sub ((hκu.trans huv).trans (htailB x hx).1) h)
      (fun x hx _ _ h hr => hR1_sub ((hκu.trans huv).trans (htailB x hx).1) h hr)
      (fun x hx _ _ h hr => hR2_sub ((hκu.trans huv).trans (htailB x hx).1) h hr)

/-- **Exact first-band native terminal wall recursion**:
for every `η < φ(2, 0)`, `lhVal (ε_ η) = ε_ η * (ω + 1) + lhVal (logend η)`. -/
theorem first_band_native_wall_exact {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ η < unit, lhVal (ε_ η) = ε_ η * (ω + 1) + lhVal (logend η) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η ih =>
    intro hη
    apply le_antisymm _ (first_band_native_wall_lower hR hη)
    have ea : ε_ η < unit := eps_lt_unit hη
    have ep : (ω : O) ^ (ε_ η) = ε_ η := omega0_opow_epsilon _
    have aa : ε_ η < A := ea.trans first_veblen_lt_answer
    have ka : kappaVal R (ε_ η) = ε_ η := kappa_fixed_below_first_veblen hR ea.le ep
    have μa : muVal R (ε_ η) = ω := native_mu_eq_omega_below_phi_two hR ea ep
    obtain ⟨a1, ai⟩ := admissible_epsilon ep
    -- Case 1: `logend η = 0` (`η = 0` or successor `η = γ + 1`)
    by_cases hz0 : logend η = 0
    · rw [hz0, lhVal_zero, add_zero]
      rcases logend_eq_zero_iff.1 hz0 with rfl | h1
      · have h0 := eps0_full_repaired_comparison hR
        have hwall : lhVal ε₀ = (trackingPair [] ε₀).total := h0.2.2.2.2.2.1
        have hrep := first_band_repaired_wall_reduction hη
        rw [logend, if_pos rfl] at hrep
        have hz : (trackingPair [] 0).total = 0 := by
          have h := WilkenLocation.zero_wall
          unfold ExactWall at h
          rw [lhVal_zero] at h
          exact h.symm
        rw [hwall, hrep, hz, add_zero]
      · have hη0 : η ≠ 0 := by
          intro h
          rw [h, lastSplit, dif_neg (by
            rintro ⟨p, hp⟩
            exact hp.2.2.1 (le_antisymm (le_add_self.trans_eq hp.1.symm) zero_le))] at h1
          exact zero_ne_one h1
        have hsp := lastSplit_spec hη0
        let η_pre := (lastSplit η).1
        have hη_succ : η = η_pre + 1 := by change η = (lastSplit η).1 + 1; rw [← h1]; exact hsp.1
        have heq : ε_ η = nextEps (ε_ η_pre) := by
          rw [hη_succ, eps_succ_eq_nextEps]
        have hcH : ε_ η_pre < towerID 1 := by
          have hpre_lt : η_pre < η := by
            rw [hη_succ]; exact lt_add_one η_pre
          exact (eps_lt_unit (hpre_lt.trans hη)).trans unit_lt_towerID_one
        have hcmp := nextEps_full_repaired_comparison hR hcH
        have hwall : lhVal (ε_ η) = (trackingPair [] (ε_ η)).total := by
          rw [heq]; exact hcmp.2.2.2.2.2.1
        have hrep := first_band_repaired_wall_reduction hη
        rw [hz0] at hrep
        have hz : (trackingPair [] 0).total = 0 := by
          have h := WilkenLocation.zero_wall
          unfold ExactWall at h
          rw [lhVal_zero] at h
          exact h.symm
        rw [hwall, hrep, hz, add_zero]
    -- Case 2: `0 < z := logend η`
    have hzp : 0 < logend η := pos_iff_ne_zero.2 hz0
    have hη0 : η ≠ 0 := by
      intro h
      rw [h, logend, if_pos rfl] at hz0
      exact hz0 rfl
    let z := logend η
    let η₀ := (lastSplit η).1
    have hsp := lastSplit_spec hη0
    have hη_split : η = η₀ + (ω : O) ^ z := by
      change η = (lastSplit η).1 + (ω : O) ^ logend η
      rw [opow_logend hη0]
      exact hsp.1
    have hη₀_lt : η₀ < η := by
      rw [hη_split]
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    let a : O := ε_ η
    let u : O := a * ω
    let v : O := a * (ω + 1)
    by_contra! hbad
    change v + lhVal z < lhVal a at hbad
    -- Build the tail seed `Y_tail` for `lhVal z`
    have hz_lt_a : z < a := (logend_le_self η).trans_lt (lt_eps_of_lt_unit hη)
    have hA_z : z < A := hz_lt_a.trans aa
    obtain ⟨Y_tail, hY_tail_B, hY_tail_rank⟩ :=
      canonical_positive_seed_rank_le hR (lhVal_mem hA_z)
    -- Build the pre-anchor seed `Y_pre` for `lhVal (ε_ η₀)` (empty if `η₀ = 0`)
    have hpre_seed : ∃ Y_pre : Finset O,
        (∀ q ∈ Y_pre, 0 < q ∧ q < a) ∧
        (0 < η₀ → ∀ f : O → O, SeedMap R Y_pre f → (∀ q ∈ Y_pre, 0 < f q) →
          ∀ t : O, (∀ q ∈ Y_pre, f q ≤ t) → lhVal (ε_ η₀) ≤ t) := by
      by_cases hη₀_zero : η₀ = 0
      · exact ⟨∅, by simp, fun hp => absurd hη₀_zero hp.ne'⟩
      · have hεη₀_lt_a : ε_ η₀ < a := (veblen_right_strictMono 1) hη₀_lt
        have hA_pre : ε_ η₀ < A := hεη₀_lt_a.trans aa
        have hlh_pre_lt : lhVal (ε_ η₀) < a :=
          (lhVal_lt_kappaVal_of_lt hR hεη₀_lt_a aa).trans_eq ka
        obtain ⟨Y_pre, hB, hRank⟩ := canonical_positive_seed_rank_le hR (lhVal_mem hA_pre)
        exact ⟨Y_pre, fun q hq => ⟨(hB q hq).1, (hB q hq).2.trans_lt hlh_pre_lt⟩,
          fun _ => hRank⟩
    obtain ⟨Y_pre, hY_pre_B, hY_pre_rank⟩ := hpre_seed
    -- Step 2a: realize the finite configuration inside `[a, lhVal a)`
    have huv : u < v := (Ordinal.isNormal_mul_right a1.pos).strictMono (lt_add_one ω)
    have h2_uv : R 2 u v := by
      simpa only [u, v, ka] using native_pair_at_mu_omega hR aa ep μa
    have hR1_u_all : ∀ y, u ≤ y → y ≤ lhVal a → R 1 u y := by
      intro y huy hyl
      have hv_eq : nuVal R a ω = u := by
        simpa only [u, ka] using native_nu_omega_exact hR aa ep μa
      have hν := nuVal_mem_nuSet hR a1 aa ai (ξ := ω) μa.ge
      have hlh1 := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aa ai hν.1 hν.2.1 hν.2.2
      rw [hv_eq] at hlh1
      exact (laws hR).between hlh1.1 huy hyl
    have ha_le_u : a ≤ u := Ordinal.le_mul_left a omega0_pos
    have hu_lt_lh : u < lhVal a := huv.trans (le_self_add.trans_lt hbad)
    have hv_lt_lh : v < lhVal a := le_self_add.trans_lt hbad
    have hlhz_lt_a : lhVal z < a := (lhVal_lt_kappaVal_of_lt hR hz_lt_a aa).trans_eq ka
    -- Reflect `Z = {u, v} ∪ (u + Y_pre) ∪ (v + Y_tail)` strictly below `a` via `R 1 a (lhVal a)`
    let Z : Finset O := ({u, v} ∪ Y_pre.image (fun q => u + q)) ∪ Y_tail.image (fun p => v + p)
    have hZ_band : ∀ y ∈ Z, a ≤ y ∧ y < lhVal a := by
      intro y hy
      rcases Finset.mem_union.1 hy with hy1 | hy2
      · rcases Finset.mem_union.1 hy1 with hy0 | hy_pre
        · rcases Finset.mem_insert.1 hy0 with rfl | hy0'
          · exact ⟨ha_le_u, hu_lt_lh⟩
          · rw [Finset.mem_singleton.1 hy0']
            exact ⟨ha_le_u.trans huv.le, hv_lt_lh⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy_pre
          have hqB := hY_pre_B q hq
          have huq_lt_v : u + q < v := by
            change a * ω + q < a * (ω + 1)
            rw [mul_add_one]
            exact (add_lt_add_iff_left _).2 hqB.2
          exact ⟨ha_le_u.trans le_self_add, huq_lt_v.trans hv_lt_lh⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy2
        have hpB := hY_tail_B p hp
        exact ⟨ha_le_u.trans (huv.le.trans le_self_add),
          ((add_le_add_iff_left v).2 hpB.2).trans_lt hbad⟩
    have hpull : nativePull R (kappaVal R a) (lhVal a) (fun _ _ => True) := by
      have hclause := ((RnCoreConverse313.clauses hR (lhVal_lt_coreBound aa) (kappaVal R a)).1).1
        (kappaVal_spec hR aa).2.1.1
      exact nativePull_iff.2 ((DotWilkenHeightPure.pull_one_first hclause.1).2 hclause.2)
    have hZ_band' : ∀ y ∈ Z, kappaVal R a ≤ y ∧ y < lhVal a := by
      intro y hy
      have h := hZ_band y hy
      exact ⟨ka.symm ▸ h.1, h.2⟩
    obtain ⟨g, ⟨hgc, _⟩, _, hg_hi, _⟩ := hpull ∅ Z (by simp) hZ_band'
    simp only [Finset.empty_union] at hgc
    have huZ : u ∈ Z := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have hvZ : v ∈ Z := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hpreZ {q : O} (hq : q ∈ Y_pre) : u + q ∈ Z :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have htailZ {p : O} (hp : p ∈ Y_tail) : v + p ∈ Z :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have hSeed_pre_at_u : SeedMap R Y_pre (fun q => u + q) := by
      refine ⟨fun x _ y _ h => (add_lt_add_iff_left u).2 h, ?_, ?_⟩
      · intro x hx y hy hxy hr
        have h := (smallInterval_recurrence hR a1 aa ai ω x y (hY_pre_B x hx).1 hxy.le
          ((hY_pre_B y hy).2.le.trans_eq ka.symm)).1.2 hr
        simpa only [u, ka] using h
      · intro x hx y hy hxy hr
        have h := (smallInterval_recurrence hR a1 aa ai ω x y (hY_pre_B x hx).1 hxy.le
          ((hY_pre_B y hy).2.le.trans_eq ka.symm)).2.2 hr
        simpa only [u, ka] using h
    have hSeed_tail_at_v : SeedMap R Y_tail (fun p => v + p) := by
      refine ⟨fun x _ y _ h => (add_lt_add_iff_left v).2 h, ?_, ?_⟩
      · intro x hx y hy hxy hr
        have h := (smallInterval_recurrence hR a1 aa ai (ω + 1) x y (hY_tail_B x hx).1 hxy.le
          (((hY_tail_B y hy).2.trans_lt hlhz_lt_a).le.trans_eq ka.symm)).1.2 hr
        simpa only [v, ka] using h
      · intro x hx y hy hxy hr
        have h := (smallInterval_recurrence hR a1 aa ai (ω + 1) x y (hY_tail_B x hx).1 hxy.le
          (((hY_tail_B y hy).2.trans_lt hlhz_lt_a).le.trans_eq ka.symm)).2.2 hr
        simpa only [v, ka] using h
    -- Step 2b: `g u < a` witnesses `HasFirstBandSeed`
    have hgu_lt_a : g u < a := (hg_hi u huZ).trans_eq ka
    have hgu_wit : HasFirstBandSeed R Y_pre Y_tail (g u) := by
      refine ⟨g v, fun q => g (u + q), fun p => g (v + p),
        hgc.1 u huZ v hvZ huv, hgc.2.2 u huZ v hvZ h2_uv, ?_, ?_, ?_, ?_⟩
      · intro q hq
        have hqB := hY_pre_B q hq
        have huq_lt_v : u + q < v := by
          change a * ω + q < a * (ω + 1)
          rw [mul_add_one]
          exact (add_lt_add_iff_left _).2 hqB.2
        exact ⟨hgc.1 u huZ (u + q) (hpreZ hq) (lt_add_of_pos_right u hqB.1),
          hgc.1 (u + q) (hpreZ hq) v hvZ huq_lt_v⟩
      · exact seedMap_comp hSeed_pre_at_u
          (fun x hx y hy h => hgc.1 _ (hpreZ hx) _ (hpreZ hy) h)
          (fun x hx y hy _ hr => hgc.2.1 _ (hpreZ hx) _ (hpreZ hy) hr)
          (fun x hx y hy _ hr => hgc.2.2 _ (hpreZ hx) _ (hpreZ hy) hr)
      · intro p hp
        have hpB := hY_tail_B p hp
        have hv_lt_vp : v < v + p := lt_add_of_pos_right v hpB.1
        have hvp_le_lh : v + p ≤ lhVal a := (((add_le_add_iff_left v).2 hpB.2).trans hbad.le)
        exact ⟨hgc.1 v hvZ (v + p) (htailZ hp) hv_lt_vp,
          hgc.2.1 u huZ (v + p) (htailZ hp) (hR1_u_all (v + p) (huv.le.trans hv_lt_vp.le) hvp_le_lh)⟩
      · exact seedMap_comp hSeed_tail_at_v
          (fun x hx y hy h => hgc.1 _ (htailZ hx) _ (htailZ hy) h)
          (fun x hx y hy _ hr => hgc.2.1 _ (htailZ hx) _ (htailZ hy) hr)
          (fun x hx y hy _ hr => hgc.2.2 _ (htailZ hx) _ (htailZ hy) hr)
    -- Step 2c: take the minimal `u₀` realizing `HasFirstBandSeed`
    let S : Set O := {w : O | HasFirstBandSeed R Y_pre Y_tail w}
    let u₀ : O := sInf S
    have hLeast : IsLeast S u₀ := isLeast_csInf ⟨g u, hgu_wit⟩
    have hu₀_lt_a : u₀ < a := (hLeast.2 hgu_wit).trans_lt hgu_lt_a
    obtain ⟨v', f_pre, f_tail, hu₀v', h2', hpreB', hpreM', htailB', htailM'⟩ := hLeast.1
    let b : O := kIndex u₀
    have hb_lt_a : b < a := (lt_kappaVal_iff_kIndex_lt hR aa).1 (ka.symm ▸ hu₀_lt_a)
    have hbA : b < A := hb_lt_a.trans aa
    have hu₀_comp : u₀ ∈ RnCarlsonRecurrence.CompI R b :=
      (kIndex_eq_iff_mem_compI hR hbA).1 rfl
    have hR1_kb_u₀ : R 1 (kappaVal R b) u₀ :=
      (laws hR).between (kappaVal_spec hR hbA).2.1.1 hu₀_comp.1 hu₀_comp.2
    have hv'_le_lhb : v' ≤ lhVal b :=
      (kappaVal_spec hR hbA).2.1.2 ((laws hR).trans hR1_kb_u₀ (rows2_rows1 hR h2'))
    have htail_le_lhb (p : O) (hp : p ∈ Y_tail) : f_tail p ≤ lhVal b :=
      (kappaVal_spec hR hbA).2.1.2 ((laws hR).trans hR1_kb_u₀ (htailB' p hp).2)
    have hb_pos : 0 < b := by
      by_contra! hb0
      have hb0' : b = 0 := nonpos_iff_eq_zero.1 hb0
      rw [hb0', lhVal_zero] at hv'_le_lhb
      exact (zero_le.trans_lt hu₀v').not_ge hv'_le_lhb
    -- Eliminate `u₀ = kappaVal R b` globally via `not_rowTwo_of_min1`
    have hkb_lt_u₀ : kappaVal R b < u₀ := by
      refine hu₀_comp.1.lt_of_ne fun heq => ?_
      exact RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
        (kappaVal_spec hR hbA).1 (heq ▸ hu₀v') (heq ▸ h2')
    -- Case A: `b` is NOT an epsilon number → shift down by `kappaVal R b`
    by_cases hEb : IsEps b
    swap
    · have hlhb_lt : lhVal b < kappaVal R b + kappaVal R b := by
        by_contra! hge
        have hRdouble : R 1 (kappaVal R b) (kappaVal R b + kappaVal R b) :=
          (laws hR).between (kappaVal_spec hR hbA).2.1.1 le_self_add hge
        exact hEb ((kappaVal_rowOne_double_iff_epsilon hR hb_pos hbA).1 hRdouble)
      have hu''_lt : u₀ - kappaVal R b < u₀ := by
        have hlt_kb : u₀ - kappaVal R b < kappaVal R b := by
          rw [← add_lt_add_iff_left (kappaVal R b), Ordinal.add_sub_cancel_of_le hkb_lt_u₀.le]
          exact hu₀_comp.2.trans_lt hlhb_lt
        exact hlt_kb.trans hkb_lt_u₀
      have hshift := hasFirstBandSeed_shift_down_min1 hR (kappaVal_spec hR hbA).1 hkb_lt_u₀ hLeast.1
      exact hu''_lt.not_ge (hLeast.2 hshift)
    -- Case B: `b` IS an epsilon number (`b = ε_ γ` with `γ < η`)
    have hb_unit : b < unit := hb_lt_a.trans ea
    obtain ⟨γ, hγu, hγeq⟩ := exists_index_lt_unit_of_isEps hb_unit hEb
    have hγη : γ < η := (veblen_right_strictMono 1).lt_iff_lt.1 (hγeq.trans_lt hb_lt_a)
    have hkb : kappaVal R b = b := kappa_fixed_below_first_veblen hR hb_unit.le hEb
    have hμb : muVal R b = ω := native_mu_eq_omega_below_phi_two hR hb_unit hEb
    obtain ⟨b1, bi⟩ := admissible_epsilon hEb
    have hlhb_eq : lhVal b = b * (ω + 1) + lhVal (logend γ) := by
      rw [← hγeq]; exact ih γ hγη hγu
    have hlhb_lt_next : lhVal b < b * (ω + 2) := by
      simpa only [hkb] using (terminal_wall_omega_bounds hR hbA hEb hμb).2
    -- Decompose `u₀` inside `blockJBar R b ξ`
    obtain ⟨ξ, hξμ, hu₀_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hu₀_comp
    let q := slot (nuVal R b ξ) (kappaVal R b) u₀
    let r := rem (nuVal R b ξ) (kappaVal R b) u₀
    have hr_lt : r < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
    have hu₀_addr : address R b ξ q r = u₀ := slot_split (in_bar_lower hu₀_bar)
    have hq_lt_b : q < b := by
      have hqb_le : b * q ≤ lhVal b := by
        have h1 : kappaVal R b * q ≤ address R b ξ q r :=
          le_add_self.trans le_self_add
        rw [hkb, hu₀_addr] at h1
        exact h1.trans hu₀_comp.2
      have hq_lt_w2 : q < ω + 2 :=
        (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hqb_le.trans_lt hlhb_lt_next)
      have hw2_lt_b : ω + 2 < b := by
        have hlim := NativeMuFirstLevel.eps_limit hEb b1.pos
        have hw_lt : (ω : O) < b := (omega0_le_of_opow_self hEb).lt_of_ne fun heq => by
          have h1 : (ω : O) ^ (ω : O) = ω := by
            have := hEb; rw [← heq] at this; exact this
          have h2 : (ω : O) < (ω : O) ^ (ω : O) := by
            simpa only [opow_one] using (Ordinal.isNormal_opow one_lt_omega0).strictMono one_lt_omega0
          exact h2.ne h1.symm
        exact hlim.add_one_lt (hlim.add_one_lt hw_lt) |> fun h => by
          simpa only [add_assoc, one_add_one_eq_two] using h
      exact hq_lt_w2.trans hw2_lt_b
    -- Subcase B1: `0 < r` → shift down by `grid := nuVal R b ξ + kappaVal R b * q`
    by_cases hr0 : r = 0
    swap
    · have hrp : 0 < r := pos_iff_ne_zero.2 hr0
      have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b :=
        ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb⟩
      obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hv'_comp
      let sv := slot (nuVal R b ζv) (kappaVal R b) v'
      let tv := rem (nuVal R b ζv) (kappaVal R b) v'
      have htv_lt : tv < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
      have hv'_addr : address R b ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
      have hsame_v := non_initial_row1_same_address_cell hR hbA hEb hξμ hζvμ hq_lt_b hr_lt htv_lt
        (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
        (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
      let grid := nuVal R b ξ + kappaVal R b * q
      have hgrid_u : grid + r = u₀ := hu₀_addr
      have hgrid_v : grid + tv = v' := by
        have := hv'_addr
        rw [← hsame_v.1, ← hsame_v.2] at this
        exact this
      have hsame_tail (p : O) (hp : p ∈ Y_tail) :
          ∃ tp < kappaVal R b, grid + tp = f_tail p := by
        have hcomp : f_tail p ∈ RnCarlsonRecurrence.CompI R b :=
          ⟨hu₀_comp.1.trans (hu₀v'.trans (htailB' p hp).1).le, htail_le_lhb p hp⟩
        obtain ⟨ζp, hζpμ, hp_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hcomp
        let sp := slot (nuVal R b ζp) (kappaVal R b) (f_tail p)
        let tp := rem (nuVal R b ζp) (kappaVal R b) (f_tail p)
        have htp_lt : tp < kappaVal R b :=
          rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
        have hp_addr : address R b ζp sp tp = f_tail p := slot_split (in_bar_lower hp_bar)
        have hsame := non_initial_row1_same_address_cell hR hbA hEb hξμ hζpμ hq_lt_b hr_lt htp_lt
          (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hp_addr.symm ▸ hp_bar)
          (hu₀_addr.symm ▸ hp_addr.symm ▸ (htailB' p hp).2)
        refine ⟨tp, htp_lt, ?_⟩
        rw [← hsame.1, ← hsame.2] at hp_addr
        exact hp_addr
      have hsub_grid {x : O} (hx : grid < x) (hx_lt : x < grid + kappaVal R b) :
          grid + (x - grid) = x ∧ 0 < x - grid ∧ x - grid < kappaVal R b := by
        have heq := Ordinal.add_sub_cancel_of_le hx.le
        refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_, (add_lt_add_iff_left grid).1 (heq.trans_lt hx_lt)⟩
        rw [hz, add_zero] at heq
        exact hx.ne heq
      have hgrid_lt_u₀ : grid < u₀ := hgrid_u ▸ lt_add_of_pos_right grid hrp
      have hv'_lt_cell : v' < grid + kappaVal R b := hgrid_v ▸ (add_lt_add_iff_left grid).2 htv_lt
      have htail_lt_cell (p : O) (hp : p ∈ Y_tail) : f_tail p < grid + kappaVal R b := by
        obtain ⟨tp, htp, heq⟩ := hsame_tail p hp
        exact heq ▸ (add_lt_add_iff_left grid).2 htp
      have hlt_g {x y : O} (hx : grid < x) (hxy : x < y) : x - grid < y - grid := by
        rw [← add_lt_add_iff_left grid, Ordinal.add_sub_cancel_of_le hx.le,
          Ordinal.add_sub_cancel_of_le (hx.trans hxy).le]
        exact hxy
      have hR1_g {x y : O} (hx : grid < x) (hy : y < grid + kappaVal R b) (hxy : x < y)
          (hr : R 1 x y) : R 1 (x - grid) (y - grid) := by
        have sx := hsub_grid hx (hxy.trans hy)
        have sy := hsub_grid (hx.trans hxy) hy
        have h := (positive_residue_rows (q := q) hR hbA hEb hξμ sx.2.1 (hlt_g hx hxy).le
          sy.2.2.le).1.1
        change R 1 (grid + (x - grid)) (grid + (y - grid)) → R 1 (x - grid) (y - grid) at h
        rw [sx.1, sy.1] at h
        exact h hr
      have hR2_g {x y : O} (hx : grid < x) (hy : y < grid + kappaVal R b) (hxy : x < y)
          (hr : R 2 x y) : R 2 (x - grid) (y - grid) := by
        have sx := hsub_grid hx (hxy.trans hy)
        have sy := hsub_grid (hx.trans hxy) hy
        have h := (positive_residue_rows (q := q) hR hbA hEb hξμ sx.2.1 (hlt_g hx hxy).le
          sy.2.2.le).2.1
        change R 2 (grid + (x - grid)) (grid + (y - grid)) → R 2 (x - grid) (y - grid) at h
        rw [sx.1, sy.1] at h
        exact h hr
      have hW_r : HasFirstBandSeed R Y_pre Y_tail r := by
        have hr_eq : u₀ - grid = r := by rw [← hgrid_u, Ordinal.add_sub_cancel]
        rw [← hr_eq]
        refine ⟨v' - grid, fun q' => f_pre q' - grid, fun p => f_tail p - grid,
          hlt_g hgrid_lt_u₀ hu₀v', hR2_g hgrid_lt_u₀ hv'_lt_cell hu₀v' h2', ?_, ?_, ?_, ?_⟩
        · intro q' hq'
          exact ⟨hlt_g hgrid_lt_u₀ (hpreB' q' hq').1,
            hlt_g (hgrid_lt_u₀.trans (hpreB' q' hq').1) (hpreB' q' hq').2⟩
        · exact seedMap_comp (g := fun x => x - grid) hpreM'
            (fun x hx _ _ h => hlt_g (hgrid_lt_u₀.trans (hpreB' x hx).1) h)
            (fun x hx y hy h hr => hR1_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
              ((hpreB' y hy).2.trans hv'_lt_cell) h hr)
            (fun x hx y hy h hr => hR2_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
              ((hpreB' y hy).2.trans hv'_lt_cell) h hr)
        · intro p hp
          exact ⟨hlt_g (hgrid_lt_u₀.trans hu₀v') (htailB' p hp).1,
            hR1_g hgrid_lt_u₀ (htail_lt_cell p hp) (hu₀v'.trans (htailB' p hp).1) (htailB' p hp).2⟩
        · exact seedMap_comp (g := fun x => x - grid) htailM'
            (fun x hx _ _ h => hlt_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1) h)
            (fun x hx y hy h hr => hR1_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1)
              (htail_lt_cell y hy) h hr)
            (fun x hx y hy h hr => hR2_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1)
              (htail_lt_cell y hy) h hr)
      have hr_lt_u₀ : r < u₀ := hr_lt.trans_le hu₀_comp.1
      exact hr_lt_u₀.not_ge (hLeast.2 hW_r)
    -- Subcase B2: `r = 0` and `0 < q` → impossible since `R 2 u₀ v'` forces `kappaVal R b ∣ v'`
    by_cases hq0 : q = 0
    swap
    · have hqp : 0 < q := pos_iff_ne_zero.2 hq0
      have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b :=
        ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb⟩
      obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hv'_comp
      let sv := slot (nuVal R b ζv) (kappaVal R b) v'
      let tv := rem (nuVal R b ζv) (kappaVal R b) v'
      have htv_lt : tv < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
      have hv'_addr : address R b ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
      have hsame_v := non_initial_row1_same_address_cell hR hbA hEb hξμ hζvμ hq_lt_b hr_lt htv_lt
        (Or.inl hqp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
        (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
      have hdvd_u₀ : kappaVal R b ∣ u₀ := by
        rw [← hu₀_addr, address, hr0, add_zero]
        exact address_grid_dvd hR hbA hEb hξμ q
      have hdvd_v' : kappaVal R b ∣ v' := dvd_of_rowTwo_dvd hR b1 hbA bi hdvd_u₀ h2'
      have htv0 : tv = 0 := by
        by_contra hnz
        have hgrid_dvd := address_grid_dvd hR hbA hEb hζvμ sv
        have hkp := zero_lt_one.trans (native_kappa_gt_one hR hbA hEb)
        have hlt1 : nuVal R b ζv + kappaVal R b * sv < v' :=
          hv'_addr ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.2 hnz)
        have hlt2 : v' < nuVal R b ζv + kappaVal R b * sv + kappaVal R b :=
          hv'_addr ▸ (add_lt_add_iff_left _).2 htv_lt
        exact no_dvd_in_cell hkp hgrid_dvd hlt1 hlt2 hdvd_v'
      have heq : u₀ = v' := by
        rw [← hu₀_addr, ← hv'_addr, hsame_v.1, hsame_v.2, hr0, htv0]
      exact hu₀v'.ne heq
    -- Subcase B3: `r = 0` and `q = 0` → `u₀ = nuVal R b ξ`, must have `ξ = ω`
    have hu₀_eq_nu : u₀ = nuVal R b ξ := by
      simpa only [address, hq0, hr0, mul_zero, add_zero] using hu₀_addr.symm
    have hξω : ξ = ω := by
      refine (hμb ▸ hξμ).antisymm (le_of_not_gt fun hlt => ?_)
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
      have hlh2_self : lh2 R (nuVal R b (n : O)) = nuVal R b (n : O) := by
        cases n with
        | zero => simpa only [Nat.cast_zero, nuVal_zero hR b1 hbA bi] using lh2_nuVal_zero hR b1 hbA bi
        | succ m =>
          simpa only [Nat.cast_succ] using
            lh2_nuVal_succ_eq_self hR b1 hbA bi (hμb.symm ▸ Ordinal.natCast_lt_omega0 m)
      have hlh2_spec := isLhK_two_lh2_of_mem_compI hR hbA (hu₀_eq_nu ▸ hu₀_comp)
      rw [hlh2_self, ← hu₀_eq_nu] at hlh2_spec
      exact hu₀v'.not_ge (hlh2_spec.2 v' h2')
    subst hξω
    have hu₀_val : u₀ = b * ω := by
      rw [hu₀_eq_nu, native_nu_omega_exact hR hbA hEb hμb, hkb]
    -- Pin `v' = b * (ω + 1)`
    have hv'_val : v' = b * (ω + 1) := by
      have hdvd_v' : b ∣ v' := by
        rw [← hkb]
        have h2nu : R 2 (nuVal R b ω) v' := hu₀_eq_nu ▸ h2'
        exact ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 hbA bi hμb.ge).1 h2nu).2
      obtain ⟨k, hk⟩ := hdvd_v'
      have hk_gt : ω < k := by
        rw [hu₀_val, hk] at hu₀v'
        exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 hu₀v'
      have hk_lt : k < ω + 2 := by
        have hlt := hv'_le_lhb.trans_lt hlhb_lt_next
        rw [hk] at hlt
        exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 hlt
      have hk_eq : k = ω + 1 :=
        le_antisymm (Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk_lt))
          (Order.add_one_le_of_lt hk_gt)
      rw [hk, hk_eq]
    -- Deduce `logend γ < z` using `Y_pre`
    have hlogend_lt : logend γ < z := by
      by_cases hη₀_zero : η₀ = 0
      · rw [hη₀_zero, zero_add] at hη_split
        exact logend_lt_of_lt_opow hzp (hη_split ▸ hγη)
      · have hη₀_pos : 0 < η₀ := pos_iff_ne_zero.2 hη₀_zero
        let g_pre : O → O := fun q => f_pre q - b * ω
        have hg_pre_eq (q : O) (hq : q ∈ Y_pre) : b * ω + g_pre q = f_pre q :=
          Ordinal.add_sub_cancel_of_le (hu₀_val ▸ (hpreB' q hq).1.le)
        have hg_pre_pos (q : O) (hq : q ∈ Y_pre) : 0 < g_pre q :=
          pos_iff_ne_zero.2 fun hz => by
            have heq := hg_pre_eq q hq
            rw [hz, add_zero] at heq
            exact (hu₀_val ▸ (hpreB' q hq).1).ne heq
        have hg_pre_lt (q : O) (hq : q ∈ Y_pre) : g_pre q < b := by
          have hlt := (hpreB' q hq).2
          rw [hv'_val, mul_add_one, ← hg_pre_eq q hq] at hlt
          exact (add_lt_add_iff_left _).1 hlt
        have hg_pre_seed : SeedMap R Y_pre g_pre := by
          refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy hr => ?_, fun x hx y hy hxy hr => ?_⟩
          · rw [← add_lt_add_iff_left (b * ω), hg_pre_eq x hx, hg_pre_eq y hy]
            exact hpreM'.1 x hx y hy hxy
          · have hlt : g_pre x < g_pre y := by
              rw [← add_lt_add_iff_left (b * ω), hg_pre_eq x hx, hg_pre_eq y hy]
              exact hpreM'.1 x hx y hy hxy
            have h := (smallInterval_recurrence hR b1 hbA bi ω (g_pre x) (g_pre y)
              (hg_pre_pos x hx) hlt.le ((hg_pre_lt y hy).le.trans_eq hkb.symm)).1.1
            rw [hkb, hg_pre_eq x hx, hg_pre_eq y hy] at h
            exact h (hpreM'.2.1 x hx y hy hxy hr)
          · have hlt : g_pre x < g_pre y := by
              rw [← add_lt_add_iff_left (b * ω), hg_pre_eq x hx, hg_pre_eq y hy]
              exact hpreM'.1 x hx y hy hxy
            have h := (smallInterval_recurrence hR b1 hbA bi ω (g_pre x) (g_pre y)
              (hg_pre_pos x hx) hlt.le ((hg_pre_lt y hy).le.trans_eq hkb.symm)).2.1
            rw [hkb, hg_pre_eq x hx, hg_pre_eq y hy] at h
            exact h (hpreM'.2.2 x hx y hy hxy hr)
        let t_pre := Y_pre.sup g_pre
        have ht_pre_lt_b : t_pre < b := (Finset.sup_lt_iff b1.pos).2 hg_pre_lt
        have hlh_le_t : lhVal (ε_ η₀) ≤ t_pre :=
          hY_pre_rank hη₀_pos g_pre hg_pre_seed hg_pre_pos t_pre
            (fun q hq => Finset.le_sup (f := g_pre) hq)
        have hε_lt_b : ε_ η₀ < b := by
          have hε_le_lh : ε_ η₀ ≤ lhVal (ε_ η₀) := by
            have hA0 : ε_ η₀ < A := ((veblen_right_strictMono 1) hη₀_lt).trans aa
            exact (le_kappaVal hR hA0).trans (kappaVal_le_lhVal hR hA0)
          exact hε_le_lh.trans_lt (hlh_le_t.trans_lt ht_pre_lt_b)
        have hη₀_lt_γ : η₀ < γ := by
          rw [← hγeq] at hε_lt_b
          exact (veblen_right_strictMono 1).lt_iff_lt.1 hε_lt_b
        exact logend_lt_of_between_lastSplit hη0 hη₀_lt_γ hγη
    -- Deduce `lhVal z ≤ lhVal (logend γ)` using `Y_tail` — contradiction!
    let g_tail : O → O := fun p => f_tail p - b * (ω + 1)
    have hg_tail_eq (p : O) (hp : p ∈ Y_tail) : b * (ω + 1) + g_tail p = f_tail p :=
      Ordinal.add_sub_cancel_of_le (hv'_val ▸ (htailB' p hp).1.le)
    have hg_tail_pos (p : O) (hp : p ∈ Y_tail) : 0 < g_tail p :=
      pos_iff_ne_zero.2 fun hz => by
        have heq := hg_tail_eq p hp
        rw [hz, add_zero] at heq
        exact (hv'_val ▸ (htailB' p hp).1).ne heq
    have hg_tail_le (p : O) (hp : p ∈ Y_tail) : g_tail p ≤ lhVal (logend γ) := by
      have hle := htail_le_lhb p hp
      rw [hlhb_eq, ← hg_tail_eq p hp] at hle
      exact (add_le_add_iff_left _).1 hle
    have hlh_logγ_lt_b : lhVal (logend γ) < b := by
      have hlt : logend γ < b := (logend_le_self γ).trans_lt (hγeq ▸ lt_eps_of_lt_unit hγu)
      exact (lhVal_lt_kappaVal_of_lt hR hlt hbA).trans_eq hkb
    have hg_tail_seed : SeedMap R Y_tail g_tail := by
      refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy hr => ?_, fun x hx y hy hxy hr => ?_⟩
      · rw [← add_lt_add_iff_left (b * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
        exact htailM'.1 x hx y hy hxy
      · have hlt : g_tail x < g_tail y := by
          rw [← add_lt_add_iff_left (b * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
          exact htailM'.1 x hx y hy hxy
        have h := (smallInterval_recurrence hR b1 hbA bi (ω + 1) (g_tail x) (g_tail y)
          (hg_tail_pos x hx) hlt.le
          (((hg_tail_le y hy).trans_lt hlh_logγ_lt_b).le.trans_eq hkb.symm)).1.1
        rw [hkb, hg_tail_eq x hx, hg_tail_eq y hy] at h
        exact h (htailM'.2.1 x hx y hy hxy hr)
      · have hlt : g_tail x < g_tail y := by
          rw [← add_lt_add_iff_left (b * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
          exact htailM'.1 x hx y hy hxy
        have h := (smallInterval_recurrence hR b1 hbA bi (ω + 1) (g_tail x) (g_tail y)
          (hg_tail_pos x hx) hlt.le
          (((hg_tail_le y hy).trans_lt hlh_logγ_lt_b).le.trans_eq hkb.symm)).2.1
        rw [hkb, hg_tail_eq x hx, hg_tail_eq y hy] at h
        exact h (htailM'.2.2 x hx y hy hxy hr)
    have hcontra : lhVal z ≤ lhVal (logend γ) :=
      hY_tail_rank g_tail hg_tail_seed hg_tail_pos (lhVal (logend γ)) hg_tail_le
    have hstrict : lhVal (logend γ) < lhVal z :=
      (lhVal_lt_kappaVal_of_lt hR hlogend_lt hA_z).trans_le (kappaVal_le_lhVal hR hA_z)
    exact hstrict.not_ge hcontra

/-! ### Section 4: Unconditional full-segment agreement below `φ(2, 0)` -/

/-- **Unconditional full-segment agreement across the entire first Veblen band `< φ(2, 0)`**:
for EVERY ordinal `x < φ(2, 0)` (every principal and non-principal ordinal alike),
`kappaVal R x = fixedOps.kappa [] x` and `ExactWall x` (`lhVal x = (trackingPair [] x).total`). -/
theorem below_phi_two_unconditional {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ x < unit, kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  intro x
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    intro hxu
    have hStep : ∀ b ≤ x, b ≤ unit →
        (∀ y < b, kappaVal R y = fixedOps.kappa [] y ∧ ExactWall y) := by
      intro b hbx _ y hyb
      exact ih y (hyb.trans_le hbx) ((hyb.trans_le hbx).trans hxu)
    -- Apply the global reduction on `[0, x + 1)` (using `x + 1 ≤ unit` since `unit` is a limit)
    have hlim : IsSuccLimit unit :=
      NativeMuFirstLevel.eps_limit unit_exponential_fixed
        (one_lt_of_eps unit_exponential_fixed).pos
    have hx1_le : x + 1 ≤ unit := (hlim.add_one_lt hxu).le
    have hx1_Γ : x + 1 ≤ Γ₀ := hx1_le.trans first_veblen_lt_gamma.le
    refine (all_walls_below_gamma0_iff_limit_eps hR hx1_Γ).2
      (fun α hα hαE _ => ?_) x (lt_add_one x)
    have hαu : α < unit := hα.trans_le hx1_le
    obtain ⟨η, hηu, rfl⟩ := exists_index_lt_unit_of_isEps hαu hαE
    have hlog_lt : logend η < ε_ η := (logend_le_self η).trans_lt (lt_eps_of_lt_unit hηu)
    have hlog_le_x : logend η < x := by
      have hα_le_x : ε_ η ≤ x := Order.lt_add_one_iff.1 hα
      exact hlog_lt.trans_le hα_le_x
    have hIH_log : ExactWall (logend η) := (ih (logend η) hlog_le_x (hlog_le_x.trans hxu)).2
    unfold ExactWall at hIH_log ⊢
    rw [first_band_native_wall_exact hR η hηu, first_band_repaired_wall_reduction hηu, hIH_log]

/-- **Unconditional full 5-way agreement at every epsilon ordinal below `φ(2, 0)`**:
for every `η < φ(2, 0)`, `ε_ η` satisfies exact agreement on `κ`, `μ`, full `ν`, `ExactWall`,
and terminal `lh2`. -/
theorem first_band_full_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (hη : η < unit) :
    kappaVal R (ε_ η) = fixedOps.kappa [] (ε_ η) ∧
    muVal R (ε_ η) = muBase 1 (ε_ η) ∧
    (∀ j ≤ muVal R (ε_ η), nuVal R (ε_ η) j = fixedOps.nu [ε_ η] j) ∧
    ExactWall (ε_ η) ∧
    lh2 R (nuVal R (ε_ η) (muVal R (ε_ η))) = ε_ η * (ω + 1) := by
  have ea : ε_ η < unit := eps_lt_unit hη
  have ep : (ω : O) ^ (ε_ η) = ε_ η := omega0_opow_epsilon _
  have aa : ε_ η < A := ea.trans first_veblen_lt_answer
  have ka : kappaVal R (ε_ η) = ε_ η := kappa_fixed_below_first_veblen hR ea.le ep
  have hseg := below_phi_two_unconditional hR (ε_ η) ea
  have hmu : muVal R (ε_ η) = muBase 1 (ε_ η) :=
    pure_mu_bridge_below_phi_two hR ea ep
  have hnu : ∀ j ≤ muVal R (ε_ η), nuVal R (ε_ η) j = fixedOps.nu [ε_ η] j := by
    intro j hj
    exact native_repaired_nu_entire_common_domain hR aa ep (ea.le.trans unit_lt_towerID_one.le) ka j hj (hmu ▸ hj)
  exact ⟨hseg.1, hmu, hnu, hseg.2, first_band_native_lh2 hR hη⟩

/-- **Unconditional `WilkenLocation.Agreement` at every epsilon ordinal below `φ(2, 0)`**. -/
theorem first_band_agreement_wilken {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (hη : η < unit) :
    Agreement R (ε_ η) := by
  obtain ⟨hK, hM, hN, hW, _⟩ := first_band_full_agreement hR hη
  exact ⟨hK, hM, hN, hW⟩

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOmegaSqPlusOmega : NONote :=
  ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd (.oadd .zero 1 .zero) 1 .zero), by decide⟩
private def nOmegaSqPlusOmegaEnd : NONote :=
  ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero)), by decide⟩

private def nPowOmegaPlusOmegaSq : NONote :=
  ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 (.oadd (.oadd .zero 2 .zero) 1 .zero), by decide⟩
private def nPowOmegaPlusOmegaSqEnd : NONote :=
  ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1
    (.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero)), by decide⟩

private def nOmegaCube : NONote :=
  ⟨.oadd (.oadd .zero 3 .zero) 1 .zero, by decide⟩
private def nOmegaCubeEnd : NONote :=
  ⟨.oadd (.oadd .zero 3 .zero) 1 (.oadd .zero 3 .zero), by decide⟩

/-- `< ε₀` kernel check: `endpoint (ω ^ 2 + ω) = ω ^ 2 + ω + 1` (matches `logend (ω^2 + ω) = 1`, `lhVal 1 = 1`). -/
theorem r1_omega_sq_plus_omega :
    endpoint nOmegaSqPlusOmega.val = nOmegaSqPlusOmegaEnd.val ∧
    intervalCheck nOmegaSqPlusOmega nOmegaSqPlusOmegaEnd = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ ω + ω ^ 2) = ω ^ ω + ω ^ 2 + 2` (matches `logend = 2`, `lhVal 2 = 2`). -/
theorem r1_pow_omega_plus_omega_sq :
    endpoint nPowOmegaPlusOmegaSq.val = nPowOmegaPlusOmegaSqEnd.val ∧
    intervalCheck nPowOmegaPlusOmegaSq nPowOmegaPlusOmegaSqEnd = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ 3) = ω ^ 3 + 3`. -/
theorem r1_omega_cube :
    endpoint nOmegaCube.val = nOmegaCubeEnd.val ∧
    intervalCheck nOmegaCube nOmegaCubeEnd = true := by decide

end R1CalculatorChecks

end
end LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls

#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.opow_logend_dvd
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.logend_lt_of_between_lastSplit
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.logend_lt_of_lt_opow
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.lhVal_succ_eq
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.exists_index_lt_unit_of_isEps
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.first_band_native_wall_lower_of_dvd
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.first_band_native_wall_lower
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.first_band_native_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.below_phi_two_unconditional
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.first_band_full_agreement
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.first_band_agreement_wilken
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.r1_omega_sq_plus_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.r1_pow_omega_plus_omega_sq
#print axioms LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls.r1_omega_cube
