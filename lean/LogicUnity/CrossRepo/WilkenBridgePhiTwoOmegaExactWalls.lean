import LogicUnity.CrossRepo.WilkenBridgeNestedForkGapMu
import LogicUnity.CrossRepo.WilkenBridgePhiOneExactWalls
import R1Calculator

/-!
# WILKEN-BRIDGE: Unconditional Exact Native & Repaired Walls Across Every Gap `(φ(2, k), φ(2, k + 1))`,
Full Agreement Below `φ(2, ω)`, All-Ordinals Frontier `ε_(φ(2, ω) + ω)`, and 4-Way Equivalence at `ε_(φ(n + 1, ω) + ω)`

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`:

1. **Exact repaired and native terminal walls across EVERY finite gap `(φ(2, k), φ(2, k + 1))`
   (`k : ℕ`) (`Sections 1–3`):**
   - `nat_gap_repaired_wall_reduction`: for all `k : ℕ` and `φ(2, k) < ξ < φ(2, k + 1)`,
     `zetaDeg stdΩ (ε_ ξ) = logend ξ` and
     `(trackingPair [] (ε_ ξ)).total = ε_ ξ * (ω + 1) + (trackingPair [] (logend ξ)).total`.
   - `nat_gap_native_wall_lower_of_dvd`, `nat_gap_native_wall_lower`, and `nat_gap_native_wall_exact`:
     for all `k : ℕ` and `φ(2, k) < ξ < φ(2, k + 1)`,
     `lhVal (ε_ ξ) = ε_ ξ * (ω + 1) + lhVal (logend ξ)`.

2. **Unconditional all-ordinals agreement below `φ(2, ω)` and full 5-way agreement at every
   epsilon `< φ(2, ω)` (`Section 4`):**
   - `below_phi_two_omega_unconditional`: for EVERY ordinal `x < φ(2, ω)` (principal and
     non-principal alike), `kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x`.
   - `nat_gap_native_lh2`, `nat_gap_full_agreement`, and `nat_gap_agreement_wilken`:
     full 5-way agreement (`κ`, `μ`, full `ν`, `ExactWall`, terminal `lh2`, `Agreement`) at every
     epsilon in `(φ(2, k), φ(2, k + 1))` (and `all_eps_below_phi_two_omega_agreement` for every
     epsilon `< φ(2, ω)`).
   - `exactWall_and_kappa_below_eps_phi_two_omega_plus_omega`: raises the unconditional
     all-ordinals `kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x` frontier from
     `ε_(φ(2, 1) + ω)` to `ε_(φ(2, ω) + ω)`.

3. **Unconditional 4-way equivalence at `ε_(φ(n + 1, ω) + ω)` (`n ≥ 1`) and sharpened cutoffs
   lifted to `ε_(φ(2, ω) + ω)` (`Section 5`):**
   - `veblen_omega_plus_omega_four_way_equivalence` & `phi_two_omega_plus_omega_four_way_equivalence`:
     at `e := ε_(φ(n + 1, ω) + ω)`,
     `muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1 ↔ ExactWall e ↔ Agreement R e`.
   - Sharpened cutoffs lifted from `ε_(φ(2, 1) + ω)` to `ε_(φ(2, ω) + ω)`:
     `postBranch_agreement_of_residuals_below_phi_two_omega_plus_omega`,
     `postTransfiniteLandmark_agreement_of_logend_below_phi_two_omega_plus_omega`,
     `through_second_iff_nonweak_limit_eps_ge_phi_two_omega_plus_omega`, and
     `postBand_below_eps_phi_two_omega_plus_omega_agreement`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 6`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open RnSerialCalibration (rows2_rows1)
open RnCanonicalValueLimit
open RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open DotWilkenHeight
open DotWilkenBridgeFiniteVeblenUpper (forkBase)
open DotWilkenBridgeOmegaTerminal (native_nu_omega_exact terminal_wall_omega_bounds
  native_pair_at_mu_omega)
open DotWilkenBridgeOmegaCopy (omegaTail omega_tail_succ_of_cofinal_copy)
open DotWilkenBridgeBlockFold DotWilkenBridgeCellFold
open DotWilkenBridgeNativeCellFold (in_bar_lower address_grid_dvd positive_residue_rows)
open DotWilkenBridgeNativePairFold (non_initial_row1_same_address_cell)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeWeakCycleOrder (WeakCycle)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgeSquareThreshold (lhVal_lt_kappa_mul_base_of_mu_le)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open NativeMuFirstLevel (nuWidth_zero nuWidth_last_power)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local
  isSuccLimit_gamma0_local veblenShift isVeblenFixAddNat le_veblenShift
  theta_std_two_zero_veblen theta_std_two_one_Omega1 gamma0_lt_stdΩ_one)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (shifted_veblen_repaired_global_wall_exact
  all_eps_below_gamma0_bridge)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_add_one)
open WilkenBridgeFiniteVeblenBands (veblen_lt_forkBase_succ_of_lt wilken_lambda_at_shifted_veblen
  wilken_lambda_at_succ_shifted_veblen finite_band_mu_exact)
open WilkenBridgeNestedForkGapMu (finite_band_nat_full_agreement finite_band_omega_full_agreement
  below_phi_two_omega_nonfixed_mu_eq_omega)
open WilkenBridgePhiOneExactWalls (eps_fixed_add_omega_eq_postEps
  postEps_omega_native_wall_of_mu_omega)
open WilkenBridgeVeblenGapMuWalls (phi21 below_phi_two_one_unconditional)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd logend_lt_of_between_lastSplit
  below_phi_two_unconditional lhVal_succ_eq)
open WilkenBridgeSuccEpsAndE4Walls (nextEps_full_repaired_comparison)
open WilkenBridgePostFixedVeblenBand (postEps postPhiTwo)
open WilkenBridgePostLandmarkFirstBandNativeWalls (postBand_exactWall_iff_logend)
open WilkenBridgeNonEpsWallReduction (all_walls_below_gamma0_iff_limit_eps)
open WilkenBridgeNonEpsilonReduction (through_second_iff_nonweak_limit_eps)
open WilkenBridgePostDiagonalTransfiniteWalls (postTransfiniteLandmark)
open WilkenLocation (ExactWall Agreement second postBranch post_eq_V interior_of_residuals)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: Basic `φ(2, k)` / `φ(2, ω)` Arithmetic & Gap-`μ` Helpers -/

/-- Shorthand for `φ(2, k)` (`k : ℕ`). -/
abbrev phi2Nat (k : ℕ) : O := veblen 2 (k : O)

/-- Shorthand for `φ(2, ω)`. -/
abbrev phi2Omega : O := veblen 2 ω

private theorem gamma0_lt_towerID_one_local : (Γ₀ : O) < towerID 1 :=
  DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸
    DotWilkenBridgeBHOArithmeticDonors.donor_lt_BHO 2

private theorem gamma0_add_lt {x y : O} (hx : x < Γ₀) (hy : y < Γ₀) : x + y < Γ₀ := by
  have hE : IsEps (Γ₀ : O) :=
    WilkenBridgeRelativeGammaZero.relGammaZero_one_eq_gamma0 ▸
      (WilkenBridgeRelativeGammaZero.relGammaZero_spec (τ := 1) (.inl rfl)).1
  exact principal_of_eps hE hx hy

private theorem veblen_isEps_of_ge_one {α β : O} (hα : 1 ≤ α) : IsEps (veblen α β) := by
  have hmem : veblen α β ∈ Set.range (veblen 1) := by
    rcases hα.eq_or_lt with rfl | hgt
    · exact ⟨β, rfl⟩
    · exact ⟨veblen α β, veblen_veblen_of_lt hgt β⟩
  obtain ⟨ξ, hξ⟩ := hmem
  rw [← hξ, HeightThetaGammaZero.veblen_one_eq_epsilon]
  exact omega0_opow_epsilon ξ

private theorem eps_succ_eq_nextEps_local (ξ : O) : ε_ (ξ + 1) = nextEps (ε_ ξ) := by
  have h1 : ε_ ξ < ε_ (ξ + 1) := by
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact veblen_right_strictMono 1 (lt_add_one ξ)
  refine le_antisymm ?_ (nextEps_le_of_lt_eps h1 (omega0_opow_epsilon _))
  have hE : IsEps (nextEps (ε_ ξ)) := nextEps_isEps (ε_ ξ)
  have hm : nextEps (ε_ ξ) ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    have eb : b = 0 := Order.lt_one_iff.mp hb
    subst b
    simpa [veblen_zero] using (show (ω : O) ^ nextEps (ε_ ξ) = nextEps (ε_ ξ) from hE)
  obtain ⟨η, hη⟩ := hm
  rw [HeightThetaGammaZero.veblen_one_eq_epsilon] at hη
  have hξη : ξ < η := by
    have hlt : ε_ ξ < ε_ η := hη.symm ▸ lt_nextEps (ε_ ξ)
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon, ← HeightThetaGammaZero.veblen_one_eq_epsilon] at hlt
    exact (veblen_right_strictMono 1).lt_iff_lt.1 hlt
  rw [← hη, ← HeightThetaGammaZero.veblen_one_eq_epsilon, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
  exact (veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt hξη)

theorem phi2Nat_epsilon_fixed (k : ℕ) : ε_ (phi2Nat k) = phi2Nat k := by
  rw [← HeightThetaGammaZero.veblen_one_eq_epsilon]
  exact veblen_veblen_of_lt one_lt_two (k : O)

theorem phi2Omega_epsilon_fixed : ε_ phi2Omega = phi2Omega := by
  rw [← HeightThetaGammaZero.veblen_one_eq_epsilon]
  exact veblen_veblen_of_lt one_lt_two ω

theorem phi2Nat_isEps (k : ℕ) : IsEps (phi2Nat k) :=
  veblen_isEps_of_ge_one (show (1 : O) ≤ 2 by norm_num)

theorem phi2Omega_isEps : IsEps phi2Omega :=
  veblen_isEps_of_ge_one (show (1 : O) ≤ 2 by norm_num)

theorem phi2Nat_lt_phi2Omega (k : ℕ) : phi2Nat k < phi2Omega :=
  veblen_right_strictMono 2 (natCast_lt_omega0 k)

theorem phi2Omega_lt_gamma0 : phi2Omega < Γ₀ :=
  veblen_lt_gamma0_of_lt (show (2 : O) < Γ₀ from (natCast_lt_omega0 2).trans omega0_lt_gamma0_local)
    omega0_lt_gamma0_local

theorem phi2Omega_lt_answer : phi2Omega < A :=
  phi2Omega_lt_gamma0.trans RnGammaZero.gamma0_lt_canonicalAnswer

theorem phi2Omega_lt_towerID_one : phi2Omega < towerID 1 :=
  phi2Omega_lt_gamma0.trans gamma0_lt_towerID_one_local

theorem phi2Nat_lt_gamma0 (k : ℕ) : phi2Nat k < Γ₀ :=
  (phi2Nat_lt_phi2Omega k).trans phi2Omega_lt_gamma0

theorem phi2Nat_lt_answer (k : ℕ) : phi2Nat k < A :=
  (phi2Nat_lt_phi2Omega k).trans phi2Omega_lt_answer

theorem phi2Nat_lt_towerID_one (k : ℕ) : phi2Nat k < towerID 1 :=
  (phi2Nat_lt_phi2Omega k).trans phi2Omega_lt_towerID_one

theorem eps_between_phi2Nat {k : ℕ} {ξ : O}
    (hlo : phi2Nat k < ξ) (hhi : ξ < phi2Nat (k + 1)) :
    phi2Nat k < ε_ ξ ∧ ε_ ξ < phi2Nat (k + 1) := by
  refine ⟨?_, ?_⟩
  · rw [← phi2Nat_epsilon_fixed k, ← HeightThetaGammaZero.veblen_one_eq_epsilon,
      ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact veblen_right_strictMono 1 hlo
  · rw [← phi2Nat_epsilon_fixed (k + 1), ← HeightThetaGammaZero.veblen_one_eq_epsilon,
      ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact veblen_right_strictMono 1 hhi

theorem lt_eps_of_between_phi2Nat {k : ℕ} {ξ : O}
    (hlo : phi2Nat k < ξ) (hhi : ξ < phi2Nat (k + 1)) : ξ < ε_ ξ := by
  have hle : ξ ≤ ε_ ξ := by
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact (veblen_right_strictMono 1).id_le ξ
  refine hle.lt_of_ne fun heq => ?_
  have hmem : ξ ∈ Set.range (deriv (veblen 1)) := by
    rw [mem_range_deriv (isNormal_veblen 1)]
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon] at heq
    exact heq.symm
  obtain ⟨δ, hδ⟩ := hmem
  have hveb2 : veblen 2 δ = ξ := by
    rw [show (2 : O) = 1 + 1 by norm_num, veblen_add_one]
    exact hδ
  have hδ_gt : (k : O) < δ :=
    (veblen_right_strictMono 2).lt_iff_lt.1 (hveb2.symm ▸ hlo)
  have hδ_lt : δ < ((k + 1 : ℕ) : O) :=
    (veblen_right_strictMono 2).lt_iff_lt.1 (hveb2.symm ▸ hhi)
  have hle' : ((k + 1 : ℕ) : O) ≤ δ := by
    rw [Nat.cast_succ]
    exact Order.add_one_le_of_lt hδ_gt
  exact hδ_lt.not_ge hle'

theorem exists_index_between_phi2Nat {k : ℕ} {a : O}
    (hlo : phi2Nat k < a) (hhi : a < phi2Nat (k + 1)) (ep : IsEps a) :
    ∃ ξ : O, phi2Nat k < ξ ∧ ξ < phi2Nat (k + 1) ∧ ε_ ξ = a := by
  have hm : a ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    have eb : b = 0 := Order.lt_one_iff.mp hb
    subst b
    simpa [veblen_zero] using (show (ω : O) ^ a = a from ep)
  obtain ⟨ξ, hξ⟩ := hm
  rw [HeightThetaGammaZero.veblen_one_eq_epsilon] at hξ
  refine ⟨ξ, ?_, ?_, hξ⟩
  · have h : ε_ (phi2Nat k) < ε_ ξ := by rw [phi2Nat_epsilon_fixed, hξ]; exact hlo
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon, ← HeightThetaGammaZero.veblen_one_eq_epsilon] at h
    exact (veblen_right_strictMono 1).lt_iff_lt.1 h
  · have h : ε_ ξ < ε_ (phi2Nat (k + 1)) := by rw [phi2Nat_epsilon_fixed, hξ]; exact hhi
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon, ← HeightThetaGammaZero.veblen_one_eq_epsilon] at h
    exact (veblen_right_strictMono 1).lt_iff_lt.1 h

theorem not_mem_range_veblen_two_of_between {k : ℕ} {a : O}
    (hlo : phi2Nat k < a) (hhi : a < phi2Nat (k + 1)) :
    a ∉ Set.range (veblen 2) := by
  rintro ⟨δ, rfl⟩
  have hgt : (k : O) < δ := (veblen_right_strictMono 2).lt_iff_lt.1 hlo
  have hlt : δ < ((k + 1 : ℕ) : O) := (veblen_right_strictMono 2).lt_iff_lt.1 hhi
  exact hlt.not_ge (by rw [Nat.cast_succ]; exact Order.add_one_le_of_lt hgt)

theorem nat_gap_mu_eq_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    {k : ℕ} {a : O} (hlo : phi2Nat k < a) (hhi : a < phi2Nat (k + 1)) (ep : IsEps a) :
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muVal R a = ω ∧
    muVal R a = muBase 1 a ∧
    ∀ ξ ≤ ω, nuVal R a ξ = fixedOps.nu [a] ξ :=
  below_phi_two_omega_nonfixed_mu_eq_omega hR
    (hhi.trans (phi2Nat_lt_phi2Omega (k + 1))) ep
    (not_mem_range_veblen_two_of_between hlo hhi)

private theorem exists_nat_bracket_below_phi2Omega {β : O}
    (hge : phi2Nat 0 ≤ β) (hhi : β < phi2Omega) :
    ∃ k : ℕ, phi2Nat k ≤ β ∧ β < phi2Nat (k + 1) := by
  have hex : ∃ k : ℕ, β < phi2Nat k := by
    change β < veblen 2 ω at hhi
    rw [(isNormal_veblen 2).apply_of_isSuccLimit isSuccLimit_omega0, Ordinal.lt_iSup_iff] at hhi
    obtain ⟨⟨x, hx⟩, hbx⟩ := hhi
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hx
    exact ⟨k, hbx⟩
  let m := Nat.find hex
  have hm : β < phi2Nat m := Nat.find_spec hex
  cases hm0 : m with
  | zero =>
    rw [hm0] at hm
    exact absurd hge hm.not_ge
  | succ k =>
    have hmin : ¬ (β < phi2Nat k) := Nat.find_min hex (by omega)
    exact ⟨k, not_lt.1 hmin, hm0 ▸ hm⟩

/-! ### Section 2: Exact Repaired Wall Reduction Across Every Gap `(φ(2, k), φ(2, k + 1))` -/

/-- Helper: for any `j < Γ₀`, `thetaLim stdΩ 0 (stdΩ 1 + j) = veblen 1 (veblenShift 1 j)`. -/
private theorem thetaLim_stdΩ_one_add_eq {j : O} (hjΓ : j < Γ₀) :
    thetaLim stdΩ 0 (stdΩ 1 + j) = veblen 1 (veblenShift 1 j) := by
  have h1Γ : (1 : O) < Γ₀ := one_lt_omega0.trans omega0_lt_gamma0_local
  have L := stdLadder
  have sq : bigTheta stdΩ 2 2 1 = stdΩ 1 * stdΩ 1 := by
    rw [bigTheta_top (Ω := stdΩ) (n := 2) (k := 2) (j := 1) (by omega)]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [theta_zero (by omega) L, theta_std_two_one_Omega1]
  have h1_lt : (1 : O) < stdΩ 1 := L.one_lt 0
  have hjΩ : j < stdΩ 1 := hjΓ.trans gamma0_lt_stdΩ_one
  have hd2 : stdΩ 1 * 1 + j < thetaSup stdΩ 2 1 := by
    rw [mul_one]
    have h2 : stdΩ 1 + j < stdΩ 1 * 2 := by
      rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 hjΩ
    have h3 : stdΩ 1 * 2 < stdΩ 1 * stdΩ 1 :=
      (Ordinal.isNormal_mul_right (L.pos 1)).strictMono
        ((natCast_lt_omega0 2).trans ((opow_one (ω : O)).symm.trans_lt
          ((Ordinal.isNormal_opow one_lt_omega0).strictMono h1_lt |>.trans_eq
            (Wilken2021W22Witness.omega_hi_eps L 0))))
    exact (h2.trans h3).trans (sq ▸ lt_thetaSup (n := 2) (j := 1) L (by decide) 2)
  have h1 := thetaLim_eq L (by decide) hd2
  rw [mul_one] at h1
  rw [h1]
  have h2 := theta_std_two_zero_veblen 1 h1Γ j hjΩ
  simpa only [mul_one] using h2

private theorem veblenShift_one_le_add_one (j : O) : veblenShift 1 j ≤ j + 1 := by
  unfold veblenShift
  split_ifs
  · exact le_rfl
  · exact (lt_add_one j).le

/-- **Exact repaired global wall reduction across every finite gap `(φ(2, k), φ(2, k + 1))` (`k : ℕ`)**:
for every `ξ` with `φ(2, k) < ξ < φ(2, k + 1)`,
`zetaDeg stdΩ (ε_ ξ) = logend ξ` and
`(trackingPair [] (ε_ ξ)).total = ε_ ξ * (ω + 1) + (trackingPair [] (logend ξ)).total`. -/
theorem nat_gap_repaired_wall_reduction {k : ℕ} {ξ : O}
    (hlo : phi2Nat k < ξ) (hhi : ξ < phi2Nat (k + 1)) :
    zetaDeg stdΩ (ε_ ξ) = logend ξ ∧
    (trackingPair [] (ε_ ξ)).total =
      ε_ ξ * (ω + 1) + (trackingPair [] (logend ξ)).total := by
  have h1Γ : (1 : O) < Γ₀ := one_lt_omega0.trans omega0_lt_gamma0_local
  have ⟨_, ea_hi⟩ := eps_between_phi2Nat hlo hhi
  have eaΓ : ε_ ξ < Γ₀ := ea_hi.trans (phi2Nat_lt_gamma0 (k + 1))
  have hlast1 : lastExp (1 : O) = 0 := by
    simpa only [zero_add] using lastExp_add_one 0
  have hzero_tot : (trackingPair [] (0 : O)).total = 0 := by
    have h := WilkenLocation.zero_wall
    unfold ExactWall at h
    rw [lhVal_zero] at h
    exact h.symm
  -- Find `t` with `veblenShift 1 t = ξ`
  have ht_ex : ∃ t : O, veblenShift 1 t = ξ ∧
      (∀ m : ℕ, ξ = phi2Nat k + ((m + 1 : ℕ) : O) → t = phi2Nat k + (m : O)) ∧
      (phi2Nat k + ω ≤ ξ → t = ξ) := by
    by_cases hfin : ξ < phi2Nat k + ω
    · have hdiff : ξ - phi2Nat k < ω := by
        have hsum : phi2Nat k + (ξ - phi2Nat k) = ξ := Ordinal.add_sub_cancel_of_le hlo.le
        exact (add_lt_add_iff_left (phi2Nat k)).1 (hsum.symm ▸ hfin)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiff
      have hsum : phi2Nat k + (n : O) = ξ := by
        rw [← hn, Ordinal.add_sub_cancel_of_le hlo.le]
      cases n with
      | zero =>
        exact absurd (by simpa using hsum) hlo.ne
      | succ m =>
        refine ⟨phi2Nat k + (m : O), ?_, ?_, ?_⟩
        · have hfix : isVeblenFixAddNat 1 (phi2Nat k + (m : O)) :=
            ⟨phi2Nat k, veblen_veblen_of_lt one_lt_two (k : O), m, rfl⟩
          unfold veblenShift
          rw [if_pos hfix, add_assoc, ← Nat.cast_succ, hsum]
        · intro m' hm'
          have hmm' : ((m + 1 : ℕ) : O) = ((m' + 1 : ℕ) : O) :=
            add_left_cancel (hsum.trans hm')
          have : m = m' := by
            have : m + 1 = m' + 1 := Nat.cast_injective hmm'
            omega
          rw [this]
        · intro hge; exact absurd (hfin.trans_le hge) (lt_irrefl _)
    · push Not at hfin
      have hnofix : ¬ isVeblenFixAddNat 1 ξ := by
        rintro ⟨f, hf, m, hfm⟩
        have hmem : f ∈ Set.range (deriv (veblen 1)) := by
          rw [mem_range_deriv (isNormal_veblen 1)]; exact hf
        obtain ⟨δ, hδ⟩ := hmem
        have hveb2 : veblen 2 δ = f := by
          rw [show (2 : O) = 1 + 1 by norm_num, veblen_add_one]; exact hδ
        rcases le_or_gt δ (k : O) with hδle | hδgt
        · have hf_le : f ≤ phi2Nat k := hveb2 ▸ (veblen_right_strictMono 2).monotone hδle
          have hlt : ξ < phi2Nat k + ω := by
            rw [hfm]
            exact (add_le_add hf_le le_rfl).trans_lt
              ((add_lt_add_iff_left (phi2Nat k)).2 (natCast_lt_omega0 m))
          exact hlt.not_ge hfin
        · have hphi_le : phi2Nat (k + 1) ≤ f :=
            hveb2 ▸ (veblen_right_strictMono 2).monotone
              (by rw [Nat.cast_succ]; exact Order.add_one_le_of_lt hδgt)
          exact hhi.not_ge (hphi_le.trans (hfm ▸ le_self_add))
      refine ⟨ξ, ?_, ?_, fun _ => rfl⟩
      · unfold veblenShift; rw [if_neg hnofix]
      · intro m hm
        have hlt : ξ < phi2Nat k + ω :=
          hm ▸ (add_lt_add_iff_left (phi2Nat k)).2 (natCast_lt_omega0 (m + 1))
        exact absurd (hlt.trans_le hfin) (lt_irrefl _)
  obtain ⟨t, ht_sh, ht_fin, ht_inf⟩ := ht_ex
  have ha_eq : veblen 1 (veblenShift 1 t) = ε_ ξ := by
    rw [ht_sh, HeightThetaGammaZero.veblen_one_eq_epsilon]
  have heg : veblen 1 (veblenShift 1 t) < Γ₀ := ha_eq.symm ▸ eaΓ
  -- Compute `zetaDeg stdΩ (ε_ ξ) = logend ξ`
  have hzeta : zetaDeg stdΩ (ε_ ξ) = logend ξ := by
    obtain ⟨_, _, hD, hE, _⟩ := wilken_lambda_at_shifted_veblen zero_lt_one h1Γ heg
    rw [ha_eq] at hD hE
    by_cases hfin : ξ < phi2Nat k + ω
    · have hdiff : ξ - phi2Nat k < ω := by
        have hsum : phi2Nat k + (ξ - phi2Nat k) = ξ := Ordinal.add_sub_cancel_of_le hlo.le
        exact (add_lt_add_iff_left (phi2Nat k)).1 (hsum.symm ▸ hfin)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiff
      have hsum : phi2Nat k + (n : O) = ξ := by
        rw [← hn, Ordinal.add_sub_cancel_of_le hlo.le]
      cases n with
      | zero => exact absurd (by simpa using hsum) hlo.ne
      | succ m =>
        have hlog0 : logend ξ = 0 := by
          rw [← hsum, Nat.cast_succ, ← add_assoc]
          exact logend_add_one _
        rw [hlog0]
        have htm : t = phi2Nat k + (m : O) := ht_fin m hsum.symm
        cases m with
        | zero =>
          have ht_pk : t = phi2Nat k := by simpa using htm
          change (if IsSupPt stdΩ (argD stdΩ (ε_ ξ)) (argE stdΩ (ε_ ξ)) then 0 else
            logend (argE stdΩ (ε_ ξ))) = 0
          rw [hD, mul_one, hE, ht_pk]
          have hsup : IsSupPt stdΩ (stdΩ 1) (phi2Nat k) := by
            intro j hj
            have hjΓ : j < Γ₀ := hj.trans (phi2Nat_lt_gamma0 k)
            rw [thetaLim_stdΩ_one_add_eq hjΓ, HeightThetaGammaZero.veblen_one_eq_epsilon]
            have hpk_lim : IsSuccLimit (phi2Nat k) :=
              NativeMuFirstLevel.eps_limit (phi2Nat_isEps k) (one_lt_of_eps (phi2Nat_isEps k)).pos
            have hsh_lt : veblenShift 1 j < phi2Nat k :=
              (veblenShift_one_le_add_one j).trans_lt (hpk_lim.add_one_lt hj)
            exact ((((veblen_right_strictMono 1) hsh_lt).trans_eq
              (by rw [HeightThetaGammaZero.veblen_one_eq_epsilon]; exact phi2Nat_epsilon_fixed k)).le)
          rw [if_pos hsup]
        | succ m' =>
          have ht_succ : t = (phi2Nat k + (m' : O)) + 1 := by
            rw [htm, Nat.cast_succ, add_assoc]
          have h1 := (wilken_lambda_at_succ_shifted_veblen zero_lt_one h1Γ
            (ht_succ ▸ heg)).1
          rw [← ht_succ, ha_eq] at h1
          exact h1
    · push Not at hfin
      have ht_eq : t = ξ := ht_inf hfin
      change (if IsSupPt stdΩ (argD stdΩ (ε_ ξ)) (argE stdΩ (ε_ ξ)) then 0 else
        logend (argE stdΩ (ε_ ξ))) = logend ξ
      rw [hD, mul_one, hE, ht_eq]
      rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with rfl | ⟨γ, rfl⟩ | hξlim
      · exact absurd hlo (not_lt_of_ge zero_le)
      · rw [Order.succ_eq_add_one, logend_add_one γ]
        split_ifs <;> rfl
      · have hnsup : ¬ IsSupPt stdΩ (stdΩ 1) ξ := by
          intro hsup
          have hle_j : ∀ j < ξ, ε_ j ≤ ξ := by
            intro j hj
            have hjΓ : j < Γ₀ := hj.trans (hhi.trans (phi2Nat_lt_gamma0 (k + 1)))
            have hstep : ε_ j ≤ thetaLim stdΩ 0 (stdΩ 1 + j) := by
              rw [thetaLim_stdΩ_one_add_eq hjΓ, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
              exact (veblen_right_strictMono 1).monotone (le_veblenShift 1 j)
            exact hstep.trans (hsup j hj)
          have hε_le : ε_ ξ ≤ ξ := by
            change veblen 1 ξ ≤ ξ
            rw [(isNormal_veblen 1).apply_of_isSuccLimit hξlim]
            exact Ordinal.iSup_le fun j => hle_j j.1 j.2
          exact (lt_eps_of_between_phi2Nat hlo hhi).not_ge hε_le
        rw [if_neg hnsup]
  refine ⟨hzeta, ?_⟩
  have hwall := shifted_veblen_repaired_global_wall_exact zero_lt_one h1Γ heg
  dsimp only at hwall
  rw [ha_eq, opow_one, mul_one, hlast1, hzero_tot, add_zero, hzeta, ← mul_add_one] at hwall
  exact hwall

/-! ### Section 3: Exact Native Terminal Wall Recursion Across Every Gap `(φ(2, k), φ(2, k + 1))` -/

private theorem dvd_pos_le_local {w η : O} (hη : 0 < η) (hd : w ∣ η) : w ≤ η := by
  obtain ⟨q, hq⟩ := hd
  have hqp : 0 < q := by
    by_contra! hq0
    rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
    exact hη.ne' hq
  exact hq ▸ Ordinal.le_mul_left w hqp

/-- **Uniform native terminal wall lower bound across every gap `(φ(2, k), φ(2, k + 1))` by
index divisibility**: for every `k : ℕ`, `j < φ(2, k + 1)`, and `φ(2, k) < ξ < φ(2, k + 1)` with
`ω ^ j ∣ ξ`, `omegaTail R (ε_ ξ) (lhVal j) ≤ lhVal (ε_ ξ)`. -/
theorem nat_gap_native_wall_lower_of_dvd {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    ∀ j < phi2Nat (k + 1), ∀ ξ : O, phi2Nat k < ξ → ξ < phi2Nat (k + 1) → (ω : O) ^ j ∣ ξ →
      omegaTail R (ε_ ξ) (lhVal j) ≤ lhVal (ε_ ξ) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro _ ξ hlo hhi _
    have ⟨ea_lo, ea_hi⟩ := eps_between_phi2Nat hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans (phi2Nat_lt_answer (k + 1))
    have μa : muVal R (ε_ ξ) = ω := (nat_gap_mu_eq_omega hR ea_lo ea_hi ep).2.2.1
    simpa only [omegaTail, lhVal_zero, add_zero] using
      (terminal_wall_omega_bounds hR aa ep μa).1
  | add_one j ih =>
    intro hj1 ξ hlo hhi hdvd
    have hj : j < phi2Nat (k + 1) := (lt_add_one j).trans hj1
    have ⟨ea_lo, ea_hi⟩ := eps_between_phi2Nat hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans (phi2Nat_lt_answer (k + 1))
    have hsec := nat_gap_mu_eq_omega hR ea_lo ea_hi ep
    have μa : muVal R (ε_ ξ) = ω := hsec.2.2.1
    have hξp : 0 < ξ := (one_lt_of_eps (phi2Nat_isEps k)).pos.trans hlo
    have hdvd_j : (ω : O) ^ j ∣ ξ := dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd
    have reach : omegaTail R (ε_ ξ) (lhVal j) ≤ lhVal (ε_ ξ) := ih hj ξ hlo hhi hdvd_j
    have j_lt_ξ : j < ξ :=
      (lt_add_one j).trans_le ((right_le_opow (j + 1) one_lt_omega0).trans (dvd_pos_le_local hξp hdvd))
    have j_lt_a : j < ε_ ξ := j_lt_ξ.trans (lt_eps_of_between_phi2Nat hlo hhi)
    have lhj_lt_k : lhVal j < kappaVal R (ε_ ξ) := lhVal_lt_kappaVal_of_lt hR j_lt_a aa
    have hξ_lim : IsSuccLimit ξ := by
      have hω_dvd : (ω : O) ∣ ξ := by
        simpa only [opow_one] using
          dvd_trans (opow_dvd_opow_of_le (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j)))) hdvd
      obtain ⟨q, hq⟩ := hω_dvd
      have hqp : 0 < q := by
        by_contra! hq0
        rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
        exact hξp.ne' hq
      rw [hq]
      exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hqp
    have cof : ∀ z < ε_ ξ, ∃ β, z < β ∧ β < ε_ ξ ∧ (ω : O) ^ β = β ∧ muVal R β = ω ∧
        omegaTail R β (lhVal j) ≤ lhVal β := by
      intro z hz
      have hsup : ε_ ξ = ⨆ δ : Set.Iio ξ, ε_ δ.1 := by
        simpa only [HeightThetaGammaZero.veblen_one_eq_epsilon] using
          (isNormal_veblen 1).apply_of_isSuccLimit hξ_lim
      rw [hsup] at hz
      obtain ⟨⟨δ, hδξ⟩, hzδ⟩ := (Ordinal.lt_iSup_iff).1 hz
      let δ' : O := max δ (phi2Nat k)
      have hδ'_lt : δ' < ξ := max_lt hδξ hlo
      obtain ⟨γ, hδ'γ, hγξ, hγdvd⟩ := cofinal_opow_dvd hξp hdvd δ' hδ'_lt
      have hγlo : phi2Nat k < γ := (le_max_right δ (phi2Nat k)).trans_lt hδ'γ
      have hγhi : γ < phi2Nat (k + 1) := hγξ.trans hhi
      have ⟨eγ_lo, eγ_hi⟩ := eps_between_phi2Nat hγlo hγhi
      have epγ : IsEps (ε_ γ) := omega0_opow_epsilon _
      have hδγ : δ < γ := (le_max_left δ (phi2Nat k)).trans_lt hδ'γ
      refine ⟨ε_ γ, hzδ.trans ((veblen_right_strictMono 1) hδγ),
        (veblen_right_strictMono 1) hγξ, epγ,
        (nat_gap_mu_eq_omega hR eγ_lo eγ_hi epγ).2.2.1, ih hj γ hγlo hγhi hγdvd⟩
    have bc : omegaTail R (ε_ ξ) (lhVal j) + 1 < coreBound :=
      (HeightCoreThetaDichotomy.coreBound_isSuccLimit).add_one_lt
        (reach.trans_lt (lhVal_lt_coreBound aa))
    have hR1 : R 1 (kappaVal R (ε_ ξ)) (omegaTail R (ε_ ξ) (lhVal j) + 1) :=
      omega_tail_succ_of_cofinal_copy hR aa ep μa lhj_lt_k reach cof bc
    have hle : omegaTail R (ε_ ξ) (lhVal j) + 1 ≤ lhVal (ε_ ξ) :=
      (kappaVal_spec hR aa).2.1.2 hR1
    rw [lhVal_succ_eq hR (hj1.trans (phi2Nat_lt_answer (k + 1)))]
    simpa only [omegaTail, add_assoc] using hle
  | limit j hjlim ih =>
    intro hjhi ξ hlo hhi hdvd
    have ⟨ea_lo, ea_hi⟩ := eps_between_phi2Nat hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans (phi2Nat_lt_answer (k + 1))
    have jA : j < A := hjhi.trans (phi2Nat_lt_answer (k + 1))
    obtain ⟨a1, ai⟩ := admissible_epsilon ep
    have hξp : 0 < ξ := (one_lt_of_eps (phi2Nat_isEps k)).pos.trans hlo
    have j_le_ξ : j ≤ ξ :=
      (right_le_opow j one_lt_omega0).trans (dvd_pos_le_local hξp hdvd)
    have j_lt_a : j < ε_ ξ := j_le_ξ.trans_lt (lt_eps_of_between_phi2Nat hlo hhi)
    have hreach_k : omegaTail R (ε_ ξ) (kappaVal R j) ≤ lhVal (ε_ ξ) := by
      by_contra! hlt
      have hbase : kappaVal R (ε_ ξ) * (ω + 1) ≤ lhVal (ε_ ξ) :=
        (terminal_wall_omega_bounds hR aa ep
          (nat_gap_mu_eq_omega hR ea_lo ea_hi ep).2.2.1).1
      let y := lhVal (ε_ ξ) - kappaVal R (ε_ ξ) * (ω + 1)
      have hxy : kappaVal R (ε_ ξ) * (ω + 1) + y = lhVal (ε_ ξ) :=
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
      have htdvd : (ω : O) ^ (kIndex y + 1) ∣ ξ := dvd_trans (opow_dvd_opow_of_le ht1.le) hdvd
      have hstep := ih (kIndex y + 1) ht1 (ht1.trans hjhi) ξ hlo hhi htdvd
      exact lt_irrefl _ ((hxy.symm ▸ (add_lt_add_iff_left _).2 hy_lt_succ).trans_le hstep)
    have hkj_pos : 0 < kappaVal R j := hjlim.pos.trans_le (le_kappaVal hR jA)
    have hkj_le_lhj : kappaVal R j ≤ lhVal j := kappaVal_le_lhVal hR jA
    have hlhj_le_ka : lhVal j ≤ kappaVal R (ε_ ξ) :=
      (lhVal_lt_kappaVal_of_lt hR j_lt_a aa).le
    have hRj : R 1 (kappaVal R j) (lhVal j) := (kappaVal_spec hR jA).2.1.1
    have hRlift : R 1 (omegaTail R (ε_ ξ) (kappaVal R j)) (omegaTail R (ε_ ξ) (lhVal j)) :=
      (smallInterval_recurrence hR a1 aa ai (ω + 1) (kappaVal R j) (lhVal j)
        hkj_pos hkj_le_lhj hlhj_le_ka).1.2 hRj
    have hka_le_w : kappaVal R (ε_ ξ) ≤ omegaTail R (ε_ ξ) (kappaVal R j) :=
      (Ordinal.le_mul_left _ (omega0_pos.trans (lt_add_one _))).trans le_self_add
    have hRbase : R 1 (kappaVal R (ε_ ξ)) (omegaTail R (ε_ ξ) (kappaVal R j)) :=
      (laws hR).between (kappaVal_spec hR aa).2.1.1 hka_le_w hreach_k
    exact (kappaVal_spec hR aa).2.1.2 ((laws hR).trans hRbase hRlift)

/-- **Uniform native terminal wall lower bound across every gap `(φ(2, k), φ(2, k + 1))`**:
for every `k : ℕ` and `φ(2, k) < ξ < φ(2, k + 1)`,
`ε_ ξ * (ω + 1) + lhVal (logend ξ) ≤ lhVal (ε_ ξ)`. -/
theorem nat_gap_native_wall_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {k : ℕ} {ξ : O} (hlo : phi2Nat k < ξ) (hhi : ξ < phi2Nat (k + 1)) :
    ε_ ξ * (ω + 1) + lhVal (logend ξ) ≤ lhVal (ε_ ξ) := by
  have ⟨ea_lo, ea_hi⟩ := eps_between_phi2Nat hlo hhi
  have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
  have hsec := nat_gap_mu_eq_omega hR ea_lo ea_hi ep
  have ka : kappaVal R (ε_ ξ) = ε_ ξ := hsec.1.trans hsec.2.1
  have hξ0 : ξ ≠ 0 := ((one_lt_of_eps (phi2Nat_isEps k)).pos.trans hlo).ne'
  have hstep := nat_gap_native_wall_lower_of_dvd hR k (logend ξ)
    ((logend_le_self ξ).trans_lt hhi) ξ hlo hhi (opow_logend_dvd hξ0)
  simpa only [omegaTail, ka] using hstep

private theorem canonical_positive_seed_rank_le_local {R : Rows} (hR : presents (· ≤ 2) false R)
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

private def HasGapSeed (R : Rows) (Y_pre Y_tail : Finset O) (u' : O) : Prop :=
  ∃ v' : O, ∃ f_pre f_tail : O → O,
    u' < v' ∧ R 2 u' v' ∧
    (∀ q ∈ Y_pre, u' < f_pre q ∧ f_pre q < v') ∧ SeedMap R Y_pre f_pre ∧
    (∀ p ∈ Y_tail, v' < f_tail p ∧ R 1 u' (f_tail p)) ∧ SeedMap R Y_tail f_tail

private theorem seedMap_comp_local {R : Rows} {Y : Finset O} {f g : O → O}
    (hf : SeedMap R Y f)
    (hg_lt : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → g (f x) < g (f y))
    (hg1 : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → R 1 (f x) (f y) → R 1 (g (f x)) (g (f y)))
    (hg2 : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → R 2 (f x) (f y) → R 2 (g (f x)) (g (f y))) :
    SeedMap R Y (fun x => g (f x)) :=
  ⟨fun x hx y hy hxy => hg_lt x hx y hy (hf.1 x hx y hy hxy),
   fun x hx y hy hxy hr => hg1 x hx y hy (hf.1 x hx y hy hxy) (hf.2.1 x hx y hy hxy hr),
   fun x hx y hy hxy hr => hg2 x hx y hy (hf.1 x hx y hy hxy) (hf.2.2 x hx y hy hxy hr)⟩

private theorem hasGapSeed_shift_down_min1 {R : Rows} (hR : presents (· ≤ 2) false R)
    {Y_pre Y_tail : Finset O} {κ u' : O} (hMin : Min1 (R 1) κ)
    (hκu : κ < u') (hW : HasGapSeed R Y_pre Y_tail u') :
    HasGapSeed R Y_pre Y_tail (u' - κ) := by
  obtain ⟨v', f_pre, f_tail, huv, h2, hpreB, hpreM, htailB, htailM⟩ := hW
  have hsub (x : O) (hx : κ < x) : κ + (x - κ) = x ∧ 0 < x - κ := by
    have heq := Ordinal.add_sub_cancel_of_le hx.le
    refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_⟩
    rw [hz, add_zero] at heq
    exact hx.ne heq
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
  · exact seedMap_comp_local (g := fun x => x - κ) hpreM
      (fun x hx _ _ h => hlt_sub (hκu.trans (hpreB x hx).1) h)
      (fun x hx _ _ h hr => hR1_sub (hκu.trans (hpreB x hx).1) h hr)
      (fun x hx _ _ h hr => hR2_sub (hκu.trans (hpreB x hx).1) h hr)
  · intro p hp
    exact ⟨hlt_sub (hκu.trans huv) (htailB p hp).1,
      hR1_sub hκu (huv.trans (htailB p hp).1) (htailB p hp).2⟩
  · exact seedMap_comp_local (g := fun x => x - κ) htailM
      (fun x hx _ _ h => hlt_sub ((hκu.trans huv).trans (htailB x hx).1) h)
      (fun x hx _ _ h hr => hR1_sub ((hκu.trans huv).trans (htailB x hx).1) h hr)
      (fun x hx _ _ h hr => hR2_sub ((hκu.trans huv).trans (htailB x hx).1) h hr)

private theorem muBase_phi2Nat (m : ℕ) : muBase 1 (phi2Nat m) = (ω : O) ^ (2 : O) := by
  have hnofix : ¬ isVeblenFixAddNat 2 (m : O) := by
    rintro ⟨f, hf, r, hfr⟩
    have hmem : f ∈ Set.range (deriv (veblen 2)) := by
      rw [mem_range_deriv (isNormal_veblen 2)]; exact hf
    obtain ⟨δ, hδ⟩ := hmem
    have hf_ge : (ω : O) ≤ f := by
      have h3 : veblen 3 δ = f := by
        rw [show (3 : O) = 2 + 1 by norm_num, veblen_add_one]; exact hδ
      rw [← h3]
      exact omega0_le_of_opow_self (veblen_isEps_of_ge_one (show (1 : O) ≤ 3 by norm_num))
    exact (natCast_lt_omega0 m).not_ge (hf_ge.trans (hfr ▸ le_self_add))
  have hsh : veblenShift 2 (m : O) = (m : O) := by
    unfold veblenShift; rw [if_neg hnofix]
  have hlt : veblen 2 (veblenShift 2 (m : O)) < Γ₀ := by
    rw [hsh]; exact phi2Nat_lt_gamma0 m
  have h := DotWilkenBridgeBelowGamma.wilken_mu_at_shifted_veblen zero_lt_two
    ((natCast_lt_omega0 2).trans omega0_lt_gamma0_local) hlt
  rw [hsh] at h
  exact h

/-- At every `φ(2, m)` (`m : ℕ`), every block `ξ < ω ^ 2` satisfies
`nuVal R (φ(2, m)) (ξ + 1) ≤ nuVal R (φ(2, m)) ξ + φ(2, m) * 2`. -/
private theorem phi2Nat_nuVal_succ_le_add_two {R : Rows} (hR : presents (· ≤ 2) false R)
    (m : ℕ) {ξ : O} (hξ : ξ < (ω : O) ^ (2 : O)) :
    nuVal R (phi2Nat m) (ξ + 1) ≤ nuVal R (phi2Nat m) ξ + phi2Nat m * 2 := by
  have bA : phi2Nat m < A := phi2Nat_lt_answer m
  have bE : IsEps (phi2Nat m) := phi2Nat_isEps m
  have bΓ : phi2Nat m < Γ₀ := phi2Nat_lt_gamma0 m
  have hphi := finite_band_nat_full_agreement hR 1 le_rfl m
  dsimp only at hphi
  rw [show ((1 + 1 : ℕ) : O) = 2 by norm_num] at hphi
  have hkb : kappaVal R (phi2Nat m) = phi2Nat m :=
    (all_eps_below_gamma0_bridge hR bΓ bE).1.trans (all_eps_below_gamma0_bridge hR bΓ bE).2.1
  have hμb : muVal R (phi2Nat m) = (ω : O) ^ (2 : O) :=
    hphi.2.1.trans (muBase_phi2Nat m)
  have hξμ : ξ < muVal R (phi2Nat m) := hμb.symm ▸ hξ
  have hend := nuWidth_endpoint hR bA bE hξμ
  rw [← hend]
  apply add_le_add_right
  rcases eq_zero_or_pos ξ with rfl | hξp
  · rw [nuWidth_zero hR bA bE, hkb]
    simpa only [mul_one] using mul_le_mul_right (show (1 : O) ≤ 2 by norm_num) (phi2Nat m)
  · obtain ⟨r, hr_le, hr_eq⟩ := nuWidth_last_power hR bA bE hξp hξμ
    rw [hr_eq]
    have hr_lt : r < 2 := (opow_lt_opow_iff_right one_lt_omega0).1 (hr_le.trans_lt hξ)
    have hr_le1 : r ≤ 1 := Order.lt_add_one_iff.1 (by simpa only [one_add_one_eq_two] using hr_lt)
    rcases eq_zero_or_pos r with rfl | hrp
    · rw [opow_zero]
      have h1lt : (1 : O) < muVal R (phi2Nat m) := hμb.symm ▸
        ((opow_zero (ω : O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 zero_lt_two))
      have h0lt : (0 : O) < muVal R (phi2Nat m) := zero_lt_one.trans h1lt
      have h1eq : nuWidth R (phi2Nat m) 1 = phi2Nat m := by
        have h1 := nuWidth_endpoint hR bA bE h1lt
        obtain ⟨b1, bi⟩ := admissible_epsilon bE
        have h2 := nuVal_succ_eq_lh2_add_kappa hR b1 bA bi h1lt
        have h3 := lh2_nuVal_succ_eq_self hR b1 bA bi h0lt
        rw [zero_add] at h3
        rw [h3, hkb] at h2
        exact add_left_cancel (h1.trans h2)
      rw [h1eq]
      simpa only [mul_one] using mul_le_mul_right (show (1 : O) ≤ 2 by norm_num) (phi2Nat m)
    · have hr1 : r = 1 := le_antisymm hr_le1 (Order.one_le_iff_pos.2 hrp)
      rw [hr1, opow_one]
      have hω_lt : (ω : O) ^ (1 : O) < muVal R (phi2Nat m) := by
        rw [hμb]
        exact (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_two
      have h1_lt_u : (1 : O) < phi2Nat m := one_lt_of_eps bE
      have W := powerCap_below_base hR bA bE h1_lt_u hω_lt
      have I : powerWidthIdx R (phi2Nat m) 1 = 1 + 1 := mul_left_cancel₀ h1_lt_u.pos.ne' W
      have hmul := powerWidthIdx_mul hR bA bE hω_lt
      rw [opow_one] at hmul
      rw [← hmul, I, one_add_one_eq_two, hkb]

/-- **Exact native terminal wall recursion across EVERY finite gap `(φ(2, k), φ(2, k + 1))` (`k : ℕ`)**:
for every `k : ℕ` and every `ξ` with `φ(2, k) < ξ < φ(2, k + 1)`,
`lhVal (ε_ ξ) = ε_ ξ * (ω + 1) + lhVal (logend ξ)`. -/
theorem nat_gap_native_wall_exact {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    ∀ ξ : O, phi2Nat k < ξ → ξ < phi2Nat (k + 1) →
      lhVal (ε_ ξ) = ε_ ξ * (ω + 1) + lhVal (logend ξ) := by
  intro ξ
  induction ξ using Ordinal.lt_wf.induction with
  | h ξ ih =>
    intro hlo hhi
    apply le_antisymm _ (nat_gap_native_wall_lower hR hlo hhi)
    have ⟨ea_lo, ea_hi⟩ := eps_between_phi2Nat hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans (phi2Nat_lt_answer (k + 1))
    have hsec := nat_gap_mu_eq_omega hR ea_lo ea_hi ep
    have ka : kappaVal R (ε_ ξ) = ε_ ξ := hsec.1.trans hsec.2.1
    have μa : muVal R (ε_ ξ) = ω := hsec.2.2.1
    obtain ⟨a1, ai⟩ := admissible_epsilon ep
    have hξ0 : ξ ≠ 0 := ((one_lt_of_eps (phi2Nat_isEps k)).pos.trans hlo).ne'
    -- Case 1: `logend ξ = 0` (`ξ` is a successor)
    by_cases hz0 : logend ξ = 0
    · rw [hz0, lhVal_zero, add_zero]
      have h1 : (lastSplit ξ).2 = 1 :=
        (logend_eq_zero_iff.1 hz0).resolve_left hξ0
      have hsp := lastSplit_spec hξ0
      let ξ_pre := (lastSplit ξ).1
      have hξ_succ : ξ = ξ_pre + 1 := by
        change ξ = (lastSplit ξ).1 + 1; rw [← h1]; exact hsp.1
      have heq : ε_ ξ = nextEps (ε_ ξ_pre) := by
        rw [hξ_succ, eps_succ_eq_nextEps_local]
      have hpre_lt : ξ_pre < phi2Nat (k + 1) := (hξ_succ ▸ lt_add_one ξ_pre).trans hhi
      have hcH : ε_ ξ_pre < towerID 1 :=
        (((veblen_right_strictMono 1) hpre_lt).trans_eq (phi2Nat_epsilon_fixed (k + 1))).trans
          (phi2Nat_lt_towerID_one (k + 1))
      have hcmp := nextEps_full_repaired_comparison hR hcH
      have hwall : lhVal (ε_ ξ) = (trackingPair [] (ε_ ξ)).total := by
        rw [heq]; exact hcmp.2.2.2.2.2.1
      have hrep := (nat_gap_repaired_wall_reduction hlo hhi).2
      rw [hz0] at hrep
      have hz : (trackingPair [] 0).total = 0 := by
        have h := WilkenLocation.zero_wall
        unfold ExactWall at h
        rw [lhVal_zero] at h
        exact h.symm
      rw [hwall, hrep, hz, add_zero]
    -- Case 2: `0 < z := logend ξ`
    have hzp : 0 < logend ξ := pos_iff_ne_zero.2 hz0
    let z := logend ξ
    let η₀ := max (lastSplit ξ).1 (phi2Nat k)
    have hsp := lastSplit_spec hξ0
    have hξ_split : ξ = (lastSplit ξ).1 + (ω : O) ^ z := by
      change ξ = (lastSplit ξ).1 + (ω : O) ^ logend ξ
      rw [opow_logend hξ0]
      exact hsp.1
    have hlast_lt : (lastSplit ξ).1 < ξ := by
      conv_rhs => rw [hξ_split]
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    have hη₀_lt : η₀ < ξ := max_lt hlast_lt hlo
    have hη₀_ge_pk : phi2Nat k ≤ η₀ := le_max_right _ _
    let a : O := ε_ ξ
    let u : O := a * ω
    let v : O := a * (ω + 1)
    by_contra! hbad
    change v + lhVal z < lhVal a at hbad
    -- Build the tail seed `Y_tail` for `lhVal z` (necessarily nonempty since `z > 0`)
    have hz_lt_a : z < a := (logend_le_self ξ).trans_lt (lt_eps_of_between_phi2Nat hlo hhi)
    have hA_z : z < A := hz_lt_a.trans aa
    obtain ⟨Y_tail, hY_tail_B, hY_tail_rank⟩ :=
      canonical_positive_seed_rank_le_local hR (lhVal_mem hA_z)
    have hY_tail_ne : Y_tail.Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have hle0 : lhVal z ≤ 0 := hY_tail_rank (fun _ => 0)
        ⟨by simp [hmt], by simp [hmt], by simp [hmt]⟩ (by simp [hmt]) 0 (by simp [hmt])
      have hlh_pos : 0 < lhVal z :=
        hzp.trans_le ((le_kappaVal hR hA_z).trans (kappaVal_le_lhVal hR hA_z))
      exact hlh_pos.not_ge hle0
    -- Build the pre-anchor seed `Y_pre` for `lhVal (ε_ η₀)` (always positive since `η₀ ≥ φ(2, k)`)
    have hεη₀_lt_a : ε_ η₀ < a := veblen_right_strictMono 1 hη₀_lt
    have hA_pre : ε_ η₀ < A := hεη₀_lt_a.trans aa
    have hlh_pre_lt : lhVal (ε_ η₀) < a :=
      (lhVal_lt_kappaVal_of_lt hR hεη₀_lt_a aa).trans_eq ka
    obtain ⟨Y_pre, hY_pre_B0, hY_pre_rank⟩ :=
      canonical_positive_seed_rank_le_local hR (lhVal_mem hA_pre)
    have hY_pre_B : ∀ q ∈ Y_pre, 0 < q ∧ q < a :=
      fun q hq => ⟨(hY_pre_B0 q hq).1, (hY_pre_B0 q hq).2.trans_lt hlh_pre_lt⟩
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
    let Z : Finset O := ({u, v} ∪ Y_pre.image (fun q => u + q)) ∪ Y_tail.image (fun p => v + p)
    have hZ_band : ∀ y ∈ Z, kappaVal R a ≤ y ∧ y < lhVal a := by
      intro y hy
      rw [ka]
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
    obtain ⟨g, ⟨hgc, _⟩, _, hg_hi, _⟩ := hpull ∅ Z (by simp) hZ_band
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
    have hgu_lt_a : g u < a := (hg_hi u huZ).trans_eq ka
    have hgu_wit : HasGapSeed R Y_pre Y_tail (g u) := by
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
      · exact seedMap_comp_local hSeed_pre_at_u
          (fun x hx y hy h => hgc.1 _ (hpreZ hx) _ (hpreZ hy) h)
          (fun x hx y hy _ hr => hgc.2.1 _ (hpreZ hx) _ (hpreZ hy) hr)
          (fun x hx y hy _ hr => hgc.2.2 _ (hpreZ hx) _ (hpreZ hy) hr)
      · intro p hp
        have hpB := hY_tail_B p hp
        have hv_lt_vp : v < v + p := lt_add_of_pos_right v hpB.1
        have hvp_le_lh : v + p ≤ lhVal a := ((add_le_add_iff_left v).2 hpB.2).trans hbad.le
        exact ⟨hgc.1 v hvZ (v + p) (htailZ hp) hv_lt_vp,
          hgc.2.1 u huZ (v + p) (htailZ hp) (hR1_u_all (v + p) (huv.le.trans hv_lt_vp.le) hvp_le_lh)⟩
      · exact seedMap_comp_local hSeed_tail_at_v
          (fun x hx y hy h => hgc.1 _ (htailZ hx) _ (htailZ hy) h)
          (fun x hx y hy _ hr => hgc.2.1 _ (htailZ hx) _ (htailZ hy) hr)
          (fun x hx y hy _ hr => hgc.2.2 _ (htailZ hx) _ (htailZ hy) hr)
    -- Step 2b: take minimal `u₀` realizing `HasGapSeed`
    let S : Set O := {w : O | HasGapSeed R Y_pre Y_tail w}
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
    have hkb_lt_u₀ : kappaVal R b < u₀ := by
      refine hu₀_comp.1.lt_of_ne fun heq => ?_
      exact RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
        (kappaVal_spec hR hbA).1 (heq ▸ hu₀v') (heq ▸ h2')
    -- Eliminate non-epsilon `b`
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
      exact hu''_lt.not_ge (hLeast.2 (hasGapSeed_shift_down_min1 hR (kappaVal_spec hR hbA).1 hkb_lt_u₀ hLeast.1))
    -- Now `b` is an epsilon `< a < phi2Nat (k + 1) < Γ₀`
    have hbΓ : b < Γ₀ := (hb_lt_a.trans ea_hi).trans (phi2Nat_lt_gamma0 (k + 1))
    have hkb : kappaVal R b = b :=
      (all_eps_below_gamma0_bridge hR hbΓ hEb).1.trans (all_eps_below_gamma0_bridge hR hbΓ hEb).2.1
    obtain ⟨b1, bi⟩ := admissible_epsilon hEb
    have hlhb_lt_bb : lhVal b < b * b := by
      have hsmall := (all_eps_below_gamma0_bridge hR hbΓ hEb).2.2.2.1
      have hwall := lhVal_lt_kappa_mul_base_of_mu_le hR hbA hEb hsmall.le
      rwa [hkb] at hwall
    -- Decompose `u₀` inside `blockJBar R b ξ_b`
    obtain ⟨ξ_b, hξ_bμ, hu₀_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hu₀_comp
    let q := slot (nuVal R b ξ_b) (kappaVal R b) u₀
    let r := rem (nuVal R b ξ_b) (kappaVal R b) u₀
    have hr_lt : r < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
    have hu₀_addr : address R b ξ_b q r = u₀ := slot_split (in_bar_lower hu₀_bar)
    have hq_lt_b : q < b := by
      have hqb_le : b * q ≤ lhVal b := by
        have h1 : kappaVal R b * q ≤ address R b ξ_b q r := le_add_self.trans le_self_add
        rw [hkb, hu₀_addr] at h1
        exact h1.trans hu₀_comp.2
      exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hqb_le.trans_lt hlhb_lt_bb)
    -- Subcase B1: `0 < r` → shift down by `grid`
    by_cases hr0 : r = 0
    swap
    · have hrp : 0 < r := pos_iff_ne_zero.2 hr0
      have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b := ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb⟩
      obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hv'_comp
      let sv := slot (nuVal R b ζv) (kappaVal R b) v'
      let tv := rem (nuVal R b ζv) (kappaVal R b) v'
      have htv_lt : tv < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
      have hv'_addr : address R b ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
      have hsame_v := non_initial_row1_same_address_cell hR hbA hEb hξ_bμ hζvμ hq_lt_b hr_lt htv_lt
        (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
        (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
      let grid := nuVal R b ξ_b + kappaVal R b * q
      have hgrid_u : grid + r = u₀ := hu₀_addr
      have hgrid_v : grid + tv = v' := by
        have := hv'_addr; rw [← hsame_v.1, ← hsame_v.2] at this; exact this
      have hsame_tail (p : O) (hp : p ∈ Y_tail) :
          ∃ tp < kappaVal R b, grid + tp = f_tail p := by
        have hcomp : f_tail p ∈ RnCarlsonRecurrence.CompI R b :=
          ⟨hu₀_comp.1.trans (hu₀v'.trans (htailB' p hp).1).le, htail_le_lhb p hp⟩
        obtain ⟨ζp, hζpμ, hp_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hcomp
        let sp := slot (nuVal R b ζp) (kappaVal R b) (f_tail p)
        let tp := rem (nuVal R b ζp) (kappaVal R b) (f_tail p)
        have htp_lt : tp < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
        have hp_addr : address R b ζp sp tp = f_tail p := slot_split (in_bar_lower hp_bar)
        have hsame := non_initial_row1_same_address_cell hR hbA hEb hξ_bμ hζpμ hq_lt_b hr_lt htp_lt
          (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hp_addr.symm ▸ hp_bar)
          (hu₀_addr.symm ▸ hp_addr.symm ▸ (htailB' p hp).2)
        refine ⟨tp, htp_lt, ?_⟩
        rw [← hsame.1, ← hsame.2] at hp_addr; exact hp_addr
      have hsub_grid {x : O} (hx : grid < x) (hx_lt : x < grid + kappaVal R b) :
          grid + (x - grid) = x ∧ 0 < x - grid ∧ x - grid < kappaVal R b := by
        have heq := Ordinal.add_sub_cancel_of_le hx.le
        refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_, (add_lt_add_iff_left grid).1 (heq.trans_lt hx_lt)⟩
        rw [hz, add_zero] at heq; exact hx.ne heq
      have hgrid_lt_u₀ : grid < u₀ := hgrid_u ▸ lt_add_of_pos_right grid hrp
      have hv'_lt_cell : v' < grid + kappaVal R b := hgrid_v ▸ (add_lt_add_iff_left grid).2 htv_lt
      have htail_lt_cell (p : O) (hp : p ∈ Y_tail) : f_tail p < grid + kappaVal R b := by
        obtain ⟨tp, htp, heq⟩ := hsame_tail p hp; exact heq ▸ (add_lt_add_iff_left grid).2 htp
      have hlt_g {x y : O} (hx : grid < x) (hxy : x < y) : x - grid < y - grid := by
        rw [← add_lt_add_iff_left grid, Ordinal.add_sub_cancel_of_le hx.le,
          Ordinal.add_sub_cancel_of_le (hx.trans hxy).le]; exact hxy
      have hR1_g {x y : O} (hx : grid < x) (hy : y < grid + kappaVal R b) (hxy : x < y)
          (hr : R 1 x y) : R 1 (x - grid) (y - grid) := by
        have sx := hsub_grid hx (hxy.trans hy)
        have sy := hsub_grid (hx.trans hxy) hy
        have h := (positive_residue_rows (q := q) hR hbA hEb hξ_bμ sx.2.1 (hlt_g hx hxy).le
          sy.2.2.le).1.1
        change R 1 (grid + (x - grid)) (grid + (y - grid)) → R 1 (x - grid) (y - grid) at h
        rw [sx.1, sy.1] at h; exact h hr
      have hR2_g {x y : O} (hx : grid < x) (hy : y < grid + kappaVal R b) (hxy : x < y)
          (hr : R 2 x y) : R 2 (x - grid) (y - grid) := by
        have sx := hsub_grid hx (hxy.trans hy)
        have sy := hsub_grid (hx.trans hxy) hy
        have h := (positive_residue_rows (q := q) hR hbA hEb hξ_bμ sx.2.1 (hlt_g hx hxy).le
          sy.2.2.le).2.1
        change R 2 (grid + (x - grid)) (grid + (y - grid)) → R 2 (x - grid) (y - grid) at h
        rw [sx.1, sy.1] at h; exact h hr
      have hW_r : HasGapSeed R Y_pre Y_tail r := by
        have hr_eq : u₀ - grid = r := by rw [← hgrid_u, Ordinal.add_sub_cancel]
        rw [← hr_eq]
        refine ⟨v' - grid, fun q' => f_pre q' - grid, fun p => f_tail p - grid,
          hlt_g hgrid_lt_u₀ hu₀v', hR2_g hgrid_lt_u₀ hv'_lt_cell hu₀v' h2', ?_, ?_, ?_, ?_⟩
        · intro q' hq'
          exact ⟨hlt_g hgrid_lt_u₀ (hpreB' q' hq').1,
            hlt_g (hgrid_lt_u₀.trans (hpreB' q' hq').1) (hpreB' q' hq').2⟩
        · exact seedMap_comp_local (g := fun x => x - grid) hpreM'
            (fun x hx _ _ h => hlt_g (hgrid_lt_u₀.trans (hpreB' x hx).1) h)
            (fun x hx y hy h hr => hR1_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
              ((hpreB' y hy).2.trans hv'_lt_cell) h hr)
            (fun x hx y hy h hr => hR2_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
              ((hpreB' y hy).2.trans hv'_lt_cell) h hr)
        · intro p hp
          exact ⟨hlt_g (hgrid_lt_u₀.trans hu₀v') (htailB' p hp).1,
            hR1_g hgrid_lt_u₀ (htail_lt_cell p hp) (hu₀v'.trans (htailB' p hp).1) (htailB' p hp).2⟩
        · exact seedMap_comp_local (g := fun x => x - grid) htailM'
            (fun x hx _ _ h => hlt_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1) h)
            (fun x hx y hy h hr => hR1_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1)
              (htail_lt_cell y hy) h hr)
            (fun x hx y hy h hr => hR2_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1)
              (htail_lt_cell y hy) h hr)
      exact (hr_lt.trans_le hu₀_comp.1).not_ge (hLeast.2 hW_r)
    -- Subcase B2: `r = 0` and `0 < q` → impossible
    by_cases hq0 : q = 0
    swap
    · have hqp : 0 < q := pos_iff_ne_zero.2 hq0
      have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b := ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb⟩
      obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hv'_comp
      let sv := slot (nuVal R b ζv) (kappaVal R b) v'
      let tv := rem (nuVal R b ζv) (kappaVal R b) v'
      have htv_lt : tv < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
      have hv'_addr : address R b ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
      have hsame_v := non_initial_row1_same_address_cell hR hbA hEb hξ_bμ hζvμ hq_lt_b hr_lt htv_lt
        (Or.inl hqp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
        (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
      have hdvd_u₀ : kappaVal R b ∣ u₀ := by
        rw [← hu₀_addr, address, hr0, add_zero]
        exact address_grid_dvd hR hbA hEb hξ_bμ q
      have hdvd_v' : kappaVal R b ∣ v' := dvd_of_rowTwo_dvd hR b1 hbA bi hdvd_u₀ h2'
      have htv0 : tv = 0 := by
        by_contra hnz
        have hgrid_dvd := address_grid_dvd hR hbA hEb hζvμ sv
        have hkp := zero_lt_one.trans (native_kappa_gt_one hR hbA hEb)
        exact no_dvd_in_cell hkp hgrid_dvd
          (hv'_addr ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.2 hnz))
          (hv'_addr ▸ (add_lt_add_iff_left _).2 htv_lt) hdvd_v'
      exact hu₀v'.ne (by rw [← hu₀_addr, ← hv'_addr, hsame_v.1, hsame_v.2, hr0, htv0])
    -- Subcase B3: `r = 0` and `q = 0` → `u₀ = nuVal R b ξ_b`
    have hu₀_eq_nu : u₀ = nuVal R b ξ_b := by
      simpa only [address, hq0, hr0, mul_zero, add_zero] using hu₀_addr.symm
    -- Helper: whenever `v' = u₀ + b`, `Y_pre` inside `(u₀, u₀ + b)` forces `ε_ η₀ < b`
    have hpre_forces_lt : v' = u₀ + b → ε_ η₀ < b := by
      intro hv'_add
      let g_pre : O → O := fun q' => f_pre q' - u₀
      have hg_eq (q' : O) (hq' : q' ∈ Y_pre) : u₀ + g_pre q' = f_pre q' :=
        Ordinal.add_sub_cancel_of_le (hpreB' q' hq').1.le
      have hg_pos (q' : O) (hq' : q' ∈ Y_pre) : 0 < g_pre q' :=
        pos_iff_ne_zero.2 fun hz => by
          have heq := hg_eq q' hq'; rw [hz, add_zero] at heq; exact (hpreB' q' hq').1.ne heq
      have hg_lt (q' : O) (hq' : q' ∈ Y_pre) : g_pre q' < b := by
        have hlt := (hpreB' q' hq').2
        rw [hv'_add, ← hg_eq q' hq'] at hlt
        exact (add_lt_add_iff_left u₀).1 hlt
      have hg_seed : SeedMap R Y_pre g_pre := by
        refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy hr => ?_, fun x hx y hy hxy hr => ?_⟩
        · rw [← add_lt_add_iff_left u₀, hg_eq x hx, hg_eq y hy]; exact hpreM'.1 x hx y hy hxy
        · have hlt : g_pre x < g_pre y := by
            rw [← add_lt_add_iff_left u₀, hg_eq x hx, hg_eq y hy]; exact hpreM'.1 x hx y hy hxy
          have h := (positive_residue_rows (q := 0) hR hbA hEb hξ_bμ (hg_pos x hx) hlt.le
            ((hg_lt y hy).le.trans_eq hkb.symm)).1.1
          change R 1 (nuVal R b ξ_b + kappaVal R b * 0 + g_pre x) (nuVal R b ξ_b + kappaVal R b * 0 + g_pre y) →
            R 1 (g_pre x) (g_pre y) at h
          rw [mul_zero, add_zero, ← hu₀_eq_nu, hg_eq x hx, hg_eq y hy] at h
          exact h (hpreM'.2.1 x hx y hy hxy hr)
        · have hlt : g_pre x < g_pre y := by
            rw [← add_lt_add_iff_left u₀, hg_eq x hx, hg_eq y hy]; exact hpreM'.1 x hx y hy hxy
          have h := (positive_residue_rows (q := 0) hR hbA hEb hξ_bμ (hg_pos x hx) hlt.le
            ((hg_lt y hy).le.trans_eq hkb.symm)).2.1
          change R 2 (nuVal R b ξ_b + kappaVal R b * 0 + g_pre x) (nuVal R b ξ_b + kappaVal R b * 0 + g_pre y) →
            R 2 (g_pre x) (g_pre y) at h
          rw [mul_zero, add_zero, ← hu₀_eq_nu, hg_eq x hx, hg_eq y hy] at h
          exact h (hpreM'.2.2 x hx y hy hxy hr)
      let t_pre := Y_pre.sup g_pre
      have ht_pre_lt_b : t_pre < b := (Finset.sup_lt_iff b1.pos).2 hg_lt
      have hlh_le_t : lhVal (ε_ η₀) ≤ t_pre :=
        hY_pre_rank g_pre hg_seed hg_pos t_pre (fun q' hq' => Finset.le_sup (f := g_pre) hq')
      exact ((le_kappaVal hR hA_pre).trans (kappaVal_le_lhVal hR hA_pre)).trans_lt
        (hlh_le_t.trans_lt ht_pre_lt_b)
    -- Split on `b ≤ phi2Nat k` vs `phi2Nat k < b`
    rcases le_or_gt b (phi2Nat k) with hb_le_pk | hb_gt_pk
    · by_cases hbfix : b ∈ Set.range (veblen 2)
      · -- `b = phi2Nat m` for some `m ≤ k`: `v' = u₀ + b`, forcing `phi2Nat k ≤ ε_ η₀ < b ≤ phi2Nat k`
        obtain ⟨δ, hδ⟩ := hbfix
        have hδ_lt_ω : δ < ω := by
          have hδ_le_k : δ ≤ (k : O) :=
            (veblen_right_strictMono 2).le_iff_le.1 (hδ.symm ▸ hb_le_pk)
          exact hδ_le_k.trans_lt (natCast_lt_omega0 k)
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hδ_lt_ω
        have hb_eq_pm : b = phi2Nat m := hδ.symm
        have hphi := finite_band_nat_full_agreement hR 1 le_rfl m
        dsimp only at hphi
        rw [show ((1 + 1 : ℕ) : O) = 2 by norm_num] at hphi
        have hμb : muVal R b = (ω : O) ^ (2 : O) := by
          rw [hb_eq_pm]; exact hphi.2.1.trans (muBase_phi2Nat m)
        have hbar_v' := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 hbA bi hξ_bμ).1 (hu₀_eq_nu ▸ h2')
        have hdvd_v' : b ∣ v' := hkb ▸ hbar_v'.2
        have hv'_lt_add2 : v' < u₀ + b * 2 := by
          rcases (hμb ▸ hξ_bμ).lt_or_eq with hlt | heq
          · have hv'_lt_succ : v' < nuVal R b (ξ_b + 1) := by
              have hb' := hbar_v'.1
              unfold blockJBar at hb'
              rw [if_pos (hμb.symm ▸ hlt)] at hb'
              exact hb'.2
            have hstep : nuVal R b (ξ_b + 1) ≤ nuVal R b ξ_b + b * 2 := by
              rw [hb_eq_pm]; exact phi2Nat_nuVal_succ_le_add_two hR m hlt
            exact hv'_lt_succ.trans_le (hu₀_eq_nu ▸ hstep)
          · subst heq
            have hu₀_val : u₀ = b * (ω : O) ^ (2 : O) := by
              have hnu := nuVal_power_exact_of_small hR hbA hEb
                ((all_eps_below_gamma0_bridge hR hbΓ hEb).2.2.2.1) zero_lt_two hμb.ge
              rw [hkb] at hnu
              exact hu₀_eq_nu.trans hnu
            have hlhb : lhVal b = b * (ω : O) ^ (2 : O) + b * 2 := by
              rw [hb_eq_pm]; exact hphi.2.2.2.2.1
            obtain ⟨p₀, hp₀⟩ := hY_tail_ne
            have hv'_lt_lh : v' < lhVal b := (htailB' p₀ hp₀).1.trans_le (htail_le_lhb p₀ hp₀)
            rw [hlhb, ← hu₀_val] at hv'_lt_lh
            exact hv'_lt_lh
        have hdvd_u₀ : b ∣ u₀ := by
          rw [← hkb, hu₀_eq_nu]
          exact (nuVal_mem_nuSet hR b1 hbA bi hξ_bμ).2.1
        obtain ⟨k1, hk1⟩ := hdvd_u₀
        obtain ⟨k2, hk2⟩ := hdvd_v'
        have hk1_lt : k1 < k2 :=
          (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hk1 ▸ hk2 ▸ hu₀v')
        have hk2_lt : k2 < k1 + 2 := by
          have h : b * k2 < b * (k1 + 2) := by
            rw [mul_add, ← hk1, ← hk2]; exact hv'_lt_add2
          exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 h
        have hk2_eq : k2 = k1 + 1 := le_antisymm
          (Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk2_lt))
          (Order.add_one_le_of_lt hk1_lt)
        have hv'_add : v' = u₀ + b := by rw [hk2, hk2_eq, mul_add_one, ← hk1]
        have hε_lt_b : ε_ η₀ < b := hpre_forces_lt hv'_add
        have hpk_le_ε : phi2Nat k ≤ ε_ η₀ :=
          phi2Nat_epsilon_fixed k ▸ (veblen_right_strictMono 1).monotone hη₀_ge_pk
        exact hb_le_pk.not_gt (hpk_le_ε.trans_lt hε_lt_b)
      · -- `b ≤ phi2Nat k` and `b ∉ range (veblen 2)`: `muVal R b = ω`, forcing `phi2Nat k ≤ ε_ η₀ < b ≤ phi2Nat k`
        have hb_lt_ω2 : b < phi2Omega := hb_le_pk.trans_lt (phi2Nat_lt_phi2Omega k)
        have hμb : muVal R b = ω :=
          (below_phi_two_omega_nonfixed_mu_eq_omega hR hb_lt_ω2 hEb hbfix).2.2.1
        have hξω : ξ_b = ω := by
          refine (hμb ▸ hξ_bμ).antisymm (le_of_not_gt fun hlt => ?_)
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
        have hu₀_val : u₀ = b * ω := by rw [hu₀_eq_nu, native_nu_omega_exact hR hbA hEb hμb, hkb]
        have hlhb_lt_next : lhVal b < b * (ω + 2) := by
          simpa only [hkb] using (terminal_wall_omega_bounds hR hbA hEb hμb).2
        have hdvd_v' : b ∣ v' := by
          rw [← hkb]
          exact ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 hbA bi hμb.ge).1 (hu₀_eq_nu ▸ h2')).2
        obtain ⟨k', hk'⟩ := hdvd_v'
        have hk'_gt : ω < k' :=
          (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hu₀_val ▸ hk' ▸ hu₀v')
        have hk'_lt : k' < ω + 2 :=
          (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1
            (hk' ▸ hv'_le_lhb.trans_lt hlhb_lt_next)
        have hk'_eq : k' = ω + 1 := le_antisymm
          (Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk'_lt))
          (Order.add_one_le_of_lt hk'_gt)
        have hv'_add : v' = u₀ + b := by rw [hk', hk'_eq, mul_add_one, hu₀_val]
        have hε_lt_b : ε_ η₀ < b := hpre_forces_lt hv'_add
        have hpk_le_ε : phi2Nat k ≤ ε_ η₀ :=
          phi2Nat_epsilon_fixed k ▸ (veblen_right_strictMono 1).monotone hη₀_ge_pk
        exact hb_le_pk.not_gt (hpk_le_ε.trans_lt hε_lt_b)
    · -- `phi2Nat k < b < a < phi2Nat (k + 1)`: `b = ε_ γ` with `phi2Nat k < γ < ξ`, `muVal R b = ω`
      have hb_hi : b < phi2Nat (k + 1) := hb_lt_a.trans ea_hi
      obtain ⟨γ, hγlo, hγhi, hγeq⟩ := exists_index_between_phi2Nat hb_gt_pk hb_hi hEb
      have hγξ : γ < ξ := (veblen_right_strictMono 1).lt_iff_lt.1 (hγeq.trans_lt hb_lt_a)
      have hμb : muVal R b = ω := (nat_gap_mu_eq_omega hR hb_gt_pk hb_hi hEb).2.2.1
      have hlhb_eq : lhVal b = b * (ω + 1) + lhVal (logend γ) := by
        rw [← hγeq]; exact ih γ hγξ hγlo hγhi
      have hlhb_lt_next : lhVal b < b * (ω + 2) := by
        simpa only [hkb] using (terminal_wall_omega_bounds hR hbA hEb hμb).2
      have hξω : ξ_b = ω := by
        refine (hμb ▸ hξ_bμ).antisymm (le_of_not_gt fun hlt => ?_)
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
      have hu₀_val : u₀ = b * ω := by rw [hu₀_eq_nu, native_nu_omega_exact hR hbA hEb hμb, hkb]
      have hdvd_v' : b ∣ v' := by
        rw [← hkb]
        exact ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 hbA bi hμb.ge).1 (hu₀_eq_nu ▸ h2')).2
      obtain ⟨k', hk'⟩ := hdvd_v'
      have hk'_gt : ω < k' :=
        (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hu₀_val ▸ hk' ▸ hu₀v')
      have hk'_lt : k' < ω + 2 :=
        (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1
          (hk' ▸ hv'_le_lhb.trans_lt hlhb_lt_next)
      have hk'_eq : k' = ω + 1 := le_antisymm
        (Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk'_lt))
        (Order.add_one_le_of_lt hk'_gt)
      have hv'_val : v' = b * (ω + 1) := by rw [hk', hk'_eq]
      have hv'_add : v' = u₀ + b := by rw [hv'_val, mul_add_one, hu₀_val]
      have hε_lt_b : ε_ η₀ < b := hpre_forces_lt hv'_add
      have hη₀_lt_γ : η₀ < γ :=
        (veblen_right_strictMono 1).lt_iff_lt.1 (by
          rw [HeightThetaGammaZero.veblen_one_eq_epsilon, HeightThetaGammaZero.veblen_one_eq_epsilon, hγeq]
          exact hε_lt_b)
      have hlogend_lt : logend γ < z :=
        logend_lt_of_between_lastSplit hξ0 ((le_max_left _ _).trans_lt hη₀_lt_γ) hγξ
      -- Deduce `lhVal z ≤ lhVal (logend γ)` using `Y_tail` — contradiction!
      let g_tail : O → O := fun p => f_tail p - b * (ω + 1)
      have hg_tail_eq (p : O) (hp : p ∈ Y_tail) : b * (ω + 1) + g_tail p = f_tail p :=
        Ordinal.add_sub_cancel_of_le (hv'_val ▸ (htailB' p hp).1.le)
      have hg_tail_pos (p : O) (hp : p ∈ Y_tail) : 0 < g_tail p :=
        pos_iff_ne_zero.2 fun hz => by
          have heq := hg_tail_eq p hp; rw [hz, add_zero] at heq; exact (hv'_val ▸ (htailB' p hp).1).ne heq
      have hg_tail_le (p : O) (hp : p ∈ Y_tail) : g_tail p ≤ lhVal (logend γ) := by
        have hle := htail_le_lhb p hp
        rw [hlhb_eq, ← hg_tail_eq p hp] at hle
        exact (add_le_add_iff_left _).1 hle
      have hlh_logγ_lt_b : lhVal (logend γ) < b := by
        have hlt : logend γ < b :=
          (logend_le_self γ).trans_lt (hγeq ▸ lt_eps_of_between_phi2Nat hγlo hγhi)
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

/-! ### Section 4: All-Ordinals Agreement Below `φ(2, ω)` & Frontier `ε_(φ(2, ω) + ω)` -/

/-- **Unconditional all-ordinals agreement below `φ(2, ω)`**:
for EVERY ordinal `x < φ(2, ω)` (every principal and non-principal ordinal alike),
`kappaVal R x = fixedOps.kappa [] x` and `ExactWall x` (`lhVal x = (trackingPair [] x).total`). -/
theorem below_phi_two_omega_unconditional {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ x < phi2Omega, kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  intro x
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    intro hx
    have hlim : IsSuccLimit phi2Omega :=
      NativeMuFirstLevel.eps_limit phi2Omega_isEps (one_lt_of_eps phi2Omega_isEps).pos
    have hx1_le : x + 1 ≤ phi2Omega := (hlim.add_one_lt hx).le
    have hx1_Γ : x + 1 ≤ Γ₀ := hx1_le.trans phi2Omega_lt_gamma0.le
    refine (all_walls_below_gamma0_iff_limit_eps hR hx1_Γ).2
      (fun α hα hαE _ => ?_) x (lt_add_one x)
    have hα_lt : α < phi2Omega := hα.trans_le hx1_le
    rcases lt_or_ge α (phi2Nat 0) with hlt | hge
    · exact (below_phi_two_unconditional hR α hlt).2
    · obtain ⟨k, hlo, hhi⟩ := exists_nat_bracket_below_phi2Omega hge hα_lt
      rcases hlo.eq_or_lt with rfl | hstrict
      · have hphi := finite_band_nat_full_agreement hR 1 le_rfl k
        dsimp only at hphi
        rw [show ((1 + 1 : ℕ) : O) = 2 by norm_num] at hphi
        exact hphi.2.2.2.1
      · obtain ⟨ξ, hξlo, hξhi, rfl⟩ := exists_index_between_phi2Nat hstrict hhi hαE
        have hlog_lt : logend ξ < ε_ ξ :=
          (logend_le_self ξ).trans_lt (lt_eps_of_between_phi2Nat hξlo hξhi)
        have hlog_lt_x : logend ξ < x := hlog_lt.trans_le (Order.lt_add_one_iff.1 hα)
        have hIH_log : ExactWall (logend ξ) := (ih (logend ξ) hlog_lt_x (hlog_lt_x.trans hx)).2
        unfold ExactWall at hIH_log ⊢
        rw [nat_gap_native_wall_exact hR k ξ hξlo hξhi,
          (nat_gap_repaired_wall_reduction hξlo hξhi).2, hIH_log]

/-- Exact native `lh2` at the terminal `ν`-block on every gap `(φ(2, k), φ(2, k + 1))`. -/
theorem nat_gap_native_lh2 {R : Rows} (hR : presents (· ≤ 2) false R)
    {k : ℕ} {ξ : O} (hlo : phi2Nat k < ξ) (hhi : ξ < phi2Nat (k + 1)) :
    lh2 R (nuVal R (ε_ ξ) (muVal R (ε_ ξ))) = ε_ ξ * (ω + 1) := by
  have ⟨ea_lo, ea_hi⟩ := eps_between_phi2Nat hlo hhi
  have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
  have aa : ε_ ξ < A := ea_hi.trans (phi2Nat_lt_answer (k + 1))
  have hsec := nat_gap_mu_eq_omega hR ea_lo ea_hi ep
  have ka : kappaVal R (ε_ ξ) = ε_ ξ := hsec.1.trans hsec.2.1
  have μa : muVal R (ε_ ξ) = ω := hsec.2.2.1
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have hnu : nuVal R (ε_ ξ) ω = ε_ ξ * ω := by
    have h := native_nu_omega_exact hR aa ep μa
    rwa [ka] at h
  have hN := nuVal_mem_nuSet hR a1 aa ai (ξ := ω) μa.ge
  have hlh2_spec := isLhK_two_lh2_of_mem_compI hR aa hN.1
  have h2_pair : R 2 (nuVal R (ε_ ξ) ω) (ε_ ξ * (ω + 1)) := by
    rw [hnu]
    simpa only [ka] using native_pair_at_mu_omega hR aa ep μa
  rw [μa]
  apply le_antisymm
  · have hbar := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai μa.ge).1 hlh2_spec.1
    have hdvd : ε_ ξ ∣ lh2 R (nuVal R (ε_ ξ) ω) := by
      simpa only [ka] using hbar.2
    obtain ⟨m, hm⟩ := hdvd
    have hlt_next : lhVal (ε_ ξ) < ε_ ξ * (ω + 2) := by
      simpa only [ka] using (terminal_wall_omega_bounds hR aa ep μa).2
    have hle_lh : lh2 R (nuVal R (ε_ ξ) ω) ≤ lhVal (ε_ ξ) :=
      (nuVal_le_lh2_le_lhVal hR a1 aa ai (ξ := ω) μa.ge).2.1
    have hm_lt : m < ω + 2 :=
      (Ordinal.isNormal_mul_right a1.pos).strictMono.lt_iff_lt.1 (hm ▸ hle_lh.trans_lt hlt_next)
    have hm_le : m ≤ ω + 1 :=
      Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hm_lt)
    rw [hm]
    exact mul_le_mul_right hm_le (ε_ ξ)
  · exact hlh2_spec.2 _ h2_pair

/-- **Unconditional full 5-way agreement at every epsilon ordinal in `(φ(2, k), φ(2, k + 1))`**. -/
theorem nat_gap_full_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    {k : ℕ} {ξ : O} (hlo : phi2Nat k < ξ) (hhi : ξ < phi2Nat (k + 1)) :
    kappaVal R (ε_ ξ) = fixedOps.kappa [] (ε_ ξ) ∧
    muVal R (ε_ ξ) = muBase 1 (ε_ ξ) ∧
    (∀ j ≤ muVal R (ε_ ξ), nuVal R (ε_ ξ) j = fixedOps.nu [ε_ ξ] j) ∧
    ExactWall (ε_ ξ) ∧
    lh2 R (nuVal R (ε_ ξ) (muVal R (ε_ ξ))) = ε_ ξ * (ω + 1) := by
  have ⟨ea_lo, ea_hi⟩ := eps_between_phi2Nat hlo hhi
  have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
  have hsec := nat_gap_mu_eq_omega hR ea_lo ea_hi ep
  have hseg := below_phi_two_omega_unconditional hR (ε_ ξ) (ea_hi.trans (phi2Nat_lt_phi2Omega (k + 1)))
  refine ⟨hseg.1, hsec.2.2.2.1, ?_, hseg.2, nat_gap_native_lh2 hR hlo hhi⟩
  intro j hj
  exact hsec.2.2.2.2 j (hsec.2.2.1 ▸ hj)

/-- **Unconditional `WilkenLocation.Agreement` at every epsilon ordinal in `(φ(2, k), φ(2, k + 1))`**. -/
theorem nat_gap_agreement_wilken {R : Rows} (hR : presents (· ≤ 2) false R)
    {k : ℕ} {ξ : O} (hlo : phi2Nat k < ξ) (hhi : ξ < phi2Nat (k + 1)) :
    Agreement R (ε_ ξ) := by
  obtain ⟨hK, hM, hN, hW, _⟩ := nat_gap_full_agreement hR hlo hhi
  exact ⟨hK, hM, hN, hW⟩

/-- **Unconditional `WilkenLocation.Agreement` at EVERY epsilon ordinal `a ≤ φ(2, ω)`**:
unifies `< φ(2, 0)`, every `φ(2, k)`, every gap `(φ(2, k), φ(2, k + 1))`, and `φ(2, ω)` itself. -/
theorem all_eps_le_phi_two_omega_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ha : a ≤ phi2Omega) (ep : IsEps a) :
    Agreement R a := by
  rcases ha.eq_or_lt with rfl | hlt_ω
  · have h := finite_band_omega_full_agreement hR 1 le_rfl
    dsimp only at h
    rw [show ((1 + 1 : ℕ) : O) = 2 by norm_num] at h
    exact h.2.2.2.2.2.2
  · rcases lt_or_ge a (phi2Nat 0) with hlt0 | hge0
    · have hBridge := all_eps_below_gamma0_bridge hR (hlt_ω.trans phi2Omega_lt_gamma0) ep
      have hsec := below_phi_two_omega_nonfixed_mu_eq_omega hR hlt_ω ep (by
        rintro ⟨δ, rfl⟩
        exact hlt0.not_ge ((veblen_right_strictMono 2).monotone zero_le))
      have hW := (below_phi_two_unconditional hR a hlt0).2
      refine ⟨hBridge.1, hsec.2.2.2.1, ?_, hW⟩
      intro j hj
      exact hsec.2.2.2.2 j (hsec.2.2.1 ▸ hj)
    · obtain ⟨k, hlo, hhi⟩ := exists_nat_bracket_below_phi2Omega hge0 hlt_ω
      rcases hlo.eq_or_lt with rfl | hstrict
      · have h := finite_band_nat_full_agreement hR 1 le_rfl k
        dsimp only at h
        rw [show ((1 + 1 : ℕ) : O) = 2 by norm_num] at h
        exact h.2.2.2.2.2.2
      · obtain ⟨ξ, hξlo, hξhi, rfl⟩ := exists_index_between_phi2Nat hstrict hhi ep
        exact nat_gap_agreement_wilken hR hξlo hξhi

/-- For every `k : ℕ`, `ε_(φ(2, ω) + k) = nextEps^[k] φ(2, ω)`. -/
theorem eps_phi_two_omega_add_nat_eq_nextEps (k : ℕ) :
    ε_ (phi2Omega + (k : O)) = nextEps^[k] phi2Omega := by
  induction k with
  | zero => simp [phi2Omega_epsilon_fixed]
  | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, eps_succ_eq_nextEps_local, ih, Function.iterate_succ_apply']

/-- **Unconditional all-ordinals `ExactWall` and `κ`-agreement below `ε_(φ(2, ω) + ω)`**:
raises the unconditional all-ordinals frontier from `ε_(φ(2, 1) + ω)` to `ε_(φ(2, ω) + ω)`
(covering every ordinal `< φ(2, ω)`, `φ(2, ω)` itself, every successor epsilon
`ε_(φ(2, ω) + k + 1)`, and all non-principal ordinals below `ε_(φ(2, ω) + ω)`). -/
theorem exactWall_and_kappa_below_eps_phi_two_omega_plus_omega {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    ∀ x < ε_ (phi2Omega + ω), kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  have hbound_lt_gamma0 : ε_ (phi2Omega + ω) < Γ₀ :=
    veblen_lt_gamma0_of_lt (one_lt_omega0.trans omega0_lt_gamma0_local)
      (gamma0_add_lt phi2Omega_lt_gamma0 omega0_lt_gamma0_local)
  rw [all_walls_below_gamma0_iff_limit_eps hR hbound_lt_gamma0.le]
  intro a ha ep hlim
  rcases lt_trichotomy a phi2Omega with hlt | rfl | hgt
  · exact (below_phi_two_omega_unconditional hR a hlt).2
  · have h := finite_band_omega_full_agreement hR 1 le_rfl
    dsimp only at h
    rw [show ((1 + 1 : ℕ) : O) = 2 by norm_num] at h
    exact h.2.2.2.1
  · exfalso
    have hm : a ∈ Set.range (veblen 1) := by
      rw [mem_range_veblen one_ne_zero]
      intro b hb
      have eb : b = 0 := Order.lt_one_iff.mp hb
      subst b
      simpa [veblen_zero] using (show (ω : O) ^ a = a from ep)
    obtain ⟨ξ, hξ⟩ := hm
    rw [HeightThetaGammaZero.veblen_one_eq_epsilon] at hξ
    have hξ_gt : phi2Omega < ξ := by
      rw [← phi2Omega_epsilon_fixed, ← hξ] at hgt
      exact (veblen_right_strictMono 1).lt_iff_lt.1 hgt
    have hξ_lt : ξ < phi2Omega + ω := by
      rw [← hξ] at ha
      exact (veblen_right_strictMono 1).lt_iff_lt.1 ha
    let d := ξ - phi2Omega
    have hpd : phi2Omega + d = ξ := Ordinal.add_sub_cancel_of_le hξ_gt.le
    have hdp : 0 < d := pos_iff_ne_zero.2 fun hz => by
      rw [hz, add_zero] at hpd; exact hξ_gt.ne hpd
    have hdω : d < ω := by
      rw [← add_lt_add_iff_left phi2Omega, hpd]; exact hξ_lt
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hdω
    cases k with
    | zero => exact hdp.ne' (by simpa using hk)
    | succ m =>
        have hξ_eq : ξ = phi2Omega + (m : O) + 1 := by
          rw [← hpd, hk, Nat.cast_succ, add_assoc]
        have ha_eq : a = nextEps (ε_ (phi2Omega + (m : O))) := by
          rw [← hξ, hξ_eq, eps_succ_eq_nextEps_local]
        exact hlim (ε_ (phi2Omega + (m : O))) ha_eq

/-! ### Section 5: 4-Way Equivalence at `ε_(φ(n + 1, ω) + ω)` & Sharpened Cutoffs at `ε_(φ(2, ω) + ω)` -/

private theorem isSuccLimit_add_omega0 (b : O) : IsSuccLimit (b + ω) := by
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_of_lt (lt_add_of_pos_right b omega0_pos), fun y hy => ?_⟩
  have hlt : Order.succ y < b + ω := by
    rcases lt_or_ge y b with hyb | hby
    · exact (Order.succ_le_of_lt hyb).trans_lt (lt_add_of_pos_right b omega0_pos)
    · let d := y - b
      have hbd : b + d = y := Ordinal.add_sub_cancel_of_le hby
      have hdω : d < ω := by rw [← add_lt_add_iff_left b, hbd]; exact hy.lt
      rw [Order.succ_eq_add_one, ← hbd, add_assoc]
      exact (add_lt_add_iff_left b).2 (isSuccLimit_omega0.add_one_lt hdω)
  exact hlt.ne hy.succ_eq

/-- **Unconditional 4-way equivalence at `ε_(φ(n + 1, ω) + ω)` for EVERY `n ≥ 1`**:
at `e := ε_(φ(n + 1, ω) + ω)`, the four conditions
- `muVal R e = ω`,
- `lhVal e = e * (ω + 1) + 1`,
- `ExactWall e`, and
- `Agreement R e`
are unconditionally equivalent in pure `R₂`. -/
theorem veblen_omega_plus_omega_four_way_equivalence {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) (hn : 1 ≤ n) :
    let b := veblen ((n + 1 : ℕ) : O) ω
    let e := ε_ (b + ω)
    (muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1) ∧
    (lhVal e = e * (ω + 1) + 1 ↔ ExactWall e) ∧
    (ExactWall e ↔ Agreement R e) := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let b : O := veblen m ω
  let e : O := ε_ (b + ω)
  have hm_ge2 : (2 : O) ≤ m := by
    change ((2 : ℕ) : O) ≤ ((n + 1 : ℕ) : O)
    exact_mod_cast Nat.succ_le_succ hn
  have hm_gt1 : (1 : O) < m := one_lt_two.trans_le hm_ge2
  have hbFix : ε_ b = b := by
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact veblen_veblen_of_lt hm_gt1 ω
  have hbE : IsEps b := veblen_isEps_of_ge_one (one_le_two.trans hm_ge2)
  have hbΓ : b < Γ₀ :=
    veblen_lt_gamma0_of_lt ((natCast_lt_omega0 (n + 1)).trans omega0_lt_gamma0_local)
      omega0_lt_gamma0_local
  have hbBHO : b < towerID 1 := hbΓ.trans gamma0_lt_towerID_one_local
  have he_eq : e = postEps b ω := eps_fixed_add_omega_eq_postEps hbFix
  have heE : IsEps e := omega0_opow_epsilon (b + ω)
  have heΓ : e < Γ₀ :=
    veblen_lt_gamma0_of_lt (one_lt_omega0.trans omega0_lt_gamma0_local)
      (gamma0_add_lt hbΓ omega0_lt_gamma0_local)
  have heBHO : e < towerID 1 := heΓ.trans gamma0_lt_towerID_one_local
  have hsh : veblenShift 1 (b + ω) = b + ω := by
    unfold veblenShift
    rw [if_neg]
    rintro ⟨f, hf, k, hfk⟩
    cases k with
    | zero =>
      rw [Nat.cast_zero, add_zero] at hfk
      have hfE : IsEps f := by
        have hm1 : f ∈ Set.range (veblen 1) := ⟨f, hf⟩
        obtain ⟨ξ, hξ⟩ := hm1
        rw [← hξ, HeightThetaGammaZero.veblen_one_eq_epsilon]
        exact omega0_opow_epsilon ξ
      have hb_lt_f : b < f := hfk ▸ lt_add_of_pos_right b omega0_pos
      have hω_lt_f : ω < f :=
        hfk ▸ (omega0_le_of_opow_self hbE).trans_lt (lt_add_of_pos_right b omega0_pos)
      exact (lt_irrefl f) (hfk ▸ principal_of_eps hfE hb_lt_f hω_lt_f)
    | succ r =>
      have hsucc : b + ω = Order.succ (f + (r : O)) := by
        rw [hfk, Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
      have hlim := isSuccLimit_add_omega0 b
      rw [hsucc] at hlim
      exact Order.not_isSuccLimit_succ _ hlim
  have he_shΓ : veblen 1 (veblenShift 1 (b + ω)) < Γ₀ := by
    rw [hsh, HeightThetaGammaZero.veblen_one_eq_epsilon]; exact heΓ
  have hMuBase : muBase 1 e = ω := by
    have h := DotWilkenBridgeBelowGamma.wilken_mu_at_shifted_veblen zero_lt_one
      (one_lt_omega0.trans omega0_lt_gamma0_local) he_shΓ
    rw [hsh, HeightThetaGammaZero.veblen_one_eq_epsilon, opow_one] at h
    exact h
  have hlog_bω : logend (b + ω) = 1 := by
    have hdvd : (ω : O) ∣ b := by
      have hP : IsPrincipal (· + ·) b := principal_of_eps hbE
      have hωb : (ω : O) ≤ b := omega0_le_of_opow_self hbE
      exact principal_dvd_of_le isPrincipal_add_omega0 omega0_ne_zero hP
        (one_lt_of_eps hbE).pos.ne' hωb
    have hsp : IsLastSplit b ω (b + ω) := ⟨rfl, isPrincipal_add_omega0, omega0_ne_zero, hdvd⟩
    have hne : b + ω ≠ 0 := (omega0_pos.trans_le le_add_self).ne'
    unfold logend
    rw [if_neg hne, lastSplit_eq hsp]
    nth_rw 2 [← opow_one (ω : O)]
    exact log_opow one_lt_omega0 1
  have hzeta_e : zetaDeg stdΩ e = 1 := by
    obtain ⟨hT0, _, hD, hE, _⟩ :=
      wilken_lambda_at_shifted_veblen zero_lt_one (one_lt_omega0.trans omega0_lt_gamma0_local) he_shΓ
    rw [hsh, HeightThetaGammaZero.veblen_one_eq_epsilon] at hT0 hD hE
    rw [zetaDeg_eq stdLadder hT0, hD, hE, if_pos, hlog_bω]
    have hlt1 : b < b + ω := lt_add_of_pos_right b omega0_pos
    have hE1 : IsEps (ε_ (b + 1)) := omega0_opow_epsilon (b + 1)
    have hlt2 : b + ω < ε_ (b + 1) := by
      have hω_lt_e1 : (ω : O) < ε_ (b + 1) :=
        (omega0_le_of_opow_self hE1).lt_of_ne fun heq => by
          have h1 : (ω : O) ^ (ω : O) = ω := by rw [← heq] at hE1; exact hE1
          have h2 : (ω : O) < (ω : O) ^ (ω : O) := by
            simpa only [opow_one] using (Ordinal.isNormal_opow one_lt_omega0).strictMono one_lt_omega0
          exact h2.ne h1.symm
      have hb_lt_e1 : b < ε_ (b + 1) := by
        calc b = ε_ b := hbFix.symm
          _ = veblen 1 b := (HeightThetaGammaZero.veblen_one_eq_epsilon b).symm
          _ < veblen 1 (b + 1) := veblen_right_strictMono 1 (lt_add_one b)
          _ = ε_ (b + 1) := HeightThetaGammaZero.veblen_one_eq_epsilon (b + 1)
      exact (principal_of_eps hE1) hb_lt_e1 hω_lt_e1
    have hshb : veblenShift 1 b = b + 1 := by
      unfold veblenShift
      rw [if_pos ⟨b, by rw [← HeightThetaGammaZero.veblen_one_eq_epsilon] at hbFix; exact hbFix,
        0, by simp⟩]
    have he1Γ : veblen 1 (veblenShift 1 b) < Γ₀ := by
      rw [hshb, HeightThetaGammaZero.veblen_one_eq_epsilon]
      exact veblen_lt_gamma0_of_lt (one_lt_omega0.trans omega0_lt_gamma0_local)
        (isSuccLimit_gamma0_local.add_one_lt hbΓ)
    obtain ⟨hT0_1, harg_1, _, _, _⟩ :=
      wilken_lambda_at_shifted_veblen zero_lt_one (one_lt_omega0.trans omega0_lt_gamma0_local) he1Γ
    rw [hshb, HeightThetaGammaZero.veblen_one_eq_epsilon] at hT0_1 harg_1
    have hth1 : thetaLim stdΩ 0 (stdΩ 1 * 1 + b) = ε_ (b + 1) := by
      rw [← harg_1]; exact (IsTheta0.spec stdLadder hT0_1).2.2
    have hmem : thetaLim stdΩ 0 (stdΩ 1 * 1 + b) ≤ supBelow stdΩ (stdΩ 1 * 1) (b + ω) := by
      unfold supBelow
      exact le_csSup Ordinal.bddAbove_of_small ⟨b, hlt1, rfl⟩
    exact hlt2.trans_le (hth1 ▸ hmem)
  have hRep : (trackingPair [] e).total = e * (ω + 1) + 1 := by
    have hW := shifted_veblen_repaired_global_wall_exact zero_lt_one
      (one_lt_omega0.trans omega0_lt_gamma0_local) he_shΓ
    dsimp only at hW
    rw [hsh, HeightThetaGammaZero.veblen_one_eq_epsilon, opow_one, mul_one, ← mul_add_one,
      hzeta_e] at hW
    have hlast1 : lastExp (1 : O) = 0 := by
      simpa only [zero_add] using lastExp_add_one 0
    have h0 : (trackingPair [] (0 : O)).total = 0 := by
      have h := (below_phi_two_omega_unconditional hR 0 (one_lt_of_eps phi2Omega_isEps).pos).2
      unfold ExactWall at h; rw [← h, lhVal_zero]
    have h1 : (trackingPair [] (1 : O)).total = 1 := by
      have h := (below_phi_two_omega_unconditional hR 1 (one_lt_of_eps phi2Omega_isEps)).2
      unfold ExactWall at h
      have hlh1 : lhVal (1 : O) = 1 := by
        simpa only [zero_add, lhVal_zero] using
          lhVal_succ_eq hR (j := 0) (by simpa using (one_lt_of_eps phi2Omega_isEps).trans phi2Omega_lt_answer)
      rw [← h, hlh1]
    rw [hlast1, h0, add_zero, h1] at hW
    exact hW
  have hBridge := all_eps_below_gamma0_bridge hR heΓ heE
  have h1 : muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1 := by
    constructor
    · intro hμe
      rw [he_eq] at hμe ⊢
      exact postEps_omega_native_wall_of_mu_omega hR hbE hbBHO (he_eq ▸ heBHO) hμe
    · intro hlhe
      have hlow : (ω : O) ≤ muVal R e := hMuBase ▸ hBridge.2.2.1
      refine le_antisymm (le_of_not_gt fun hgt => ?_) hlow
      have hlt : (trackingPair [] e).total < lhVal e := hBridge.2.2.2.2.2 (hMuBase.symm ▸ hgt)
      rw [hRep, hlhe] at hlt
      exact lt_irrefl _ hlt
  have h2 : lhVal e = e * (ω + 1) + 1 ↔ ExactWall e := by
    unfold ExactWall; rw [hRep]
  have h3 : ExactWall e ↔ Agreement R e := by
    constructor
    · intro hW
      have hμe : muVal R e = ω := h1.2 (h2.2 hW)
      refine ⟨hBridge.1, hμe.trans hMuBase.symm, ?_, hW⟩
      intro ξ hξ
      exact hBridge.2.2.2.2.1 ξ (hMuBase.symm ▸ hμe ▸ hξ)
    · intro hA; exact hA.2.2.2
  exact ⟨h1, h2, h3⟩

/-- Concrete specialization at the new all-ordinals frontier `ε_(φ(2, ω) + ω)`. -/
theorem phi_two_omega_plus_omega_four_way_equivalence {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := ε_ (phi2Omega + ω)
    (muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1) ∧
    (lhVal e = e * (ω + 1) + 1 ↔ ExactWall e) ∧
    (ExactWall e ↔ Agreement R e) := by
  have h := veblen_omega_plus_omega_four_way_equivalence hR 1 le_rfl
  dsimp only at h
  have h2 : ((1 + 1 : ℕ) : O) = 2 := by norm_num
  simpa only [phi2Omega, h2] using h

/-- Unconditional full 5-way `Agreement R` on every `postBranch δ i < second` (`i < postBranch δ i`)
whose residuals `logend δ` and `logend i` lie below `ε_(φ(2, ω) + ω)`. -/
theorem postBranch_agreement_of_residuals_below_phi_two_omega_plus_omega {R : Rows}
    (hR : presents (· ≤ 2) false R)
    {δ i : O} (B : postBranch δ i < second) (I : i < postBranch δ i)
    (hδ : logend δ < ε_ (phi2Omega + ω)) (hi : logend i < ε_ (phi2Omega + ω)) :
    Agreement R (postBranch δ i) :=
  interior_of_residuals hR B I
    (exactWall_and_kappa_below_eps_phi_two_omega_plus_omega hR _ hδ).2
    (exactWall_and_kappa_below_eps_phi_two_omega_plus_omega hR _ hi).2

/-- Unconditional full 5-way `Agreement R` at every transfinite post-diagonal landmark
`postTransfiniteLandmark δ = φ(ω + 1, δ, 0)` with `δ < second` and `logend δ < ε_(φ(2, ω) + ω)`. -/
theorem postTransfiniteLandmark_agreement_of_logend_below_phi_two_omega_plus_omega {R : Rows}
    (hR : presents (· ≤ 2) false R)
    {δ : O} (D : δ < second) (hδ : logend δ < ε_ (phi2Omega + ω)) :
    Agreement R (postTransfiniteLandmark δ) := by
  rw [postTransfiniteLandmark, ← post_eq_V]
  have B : postBranch δ 0 < second := WilkenLocation.landmark_lt D
  have h0 : (0 : O) < postBranch δ 0 := (one_lt_of_eps (WilkenLocation.post_eps δ 0)).pos
  have hlog0 : logend (0 : O) < ε_ (phi2Omega + ω) := by
    rw [show logend (0 : O) = 0 by simp [logend]]
    exact (one_lt_of_eps (omega0_opow_epsilon (phi2Omega + ω))).pos
  exact postBranch_agreement_of_residuals_below_phi_two_omega_plus_omega hR B h0 hδ hlog0

/-- **Sharpened `through_second` Reduction:**
`(∀ a ≤ second, ExactWall a)` holds if and only if `ExactWall a` holds for every **non-weak limit
epsilon** `a` in `[ε_(φ(2, ω) + ω), second)`. -/
theorem through_second_iff_nonweak_limit_eps_ge_phi_two_omega_plus_omega {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    (∀ a ≤ second, ExactWall a) ↔
      ∀ a < second, ¬ WeakCycle R a → IsEps a → (∀ b < a, nextEps b ≠ a) →
        ε_ (phi2Omega + ω) ≤ a → ExactWall a := by
  rw [through_second_iff_nonweak_limit_eps hR]
  refine ⟨fun H a ha hnw heps hlim hge => H a ha heps hnw ?_ hlim,
    fun H a ha heps hnw _ hlim => ?_⟩
  · have hlt : veblen 1 0 < a := by
      have h0 : (0 : O) < phi2Omega + ω := (one_lt_of_eps phi2Omega_isEps).pos.trans_le le_self_add
      have h1 : veblen 1 0 < ε_ (phi2Omega + ω) := by
        rw [HeightThetaGammaZero.veblen_one_eq_epsilon]
        exact veblen_right_strictMono 1 h0
      exact h1.trans_le hge
    exact hlt.ne'
  · rcases lt_or_ge a (ε_ (phi2Omega + ω)) with hlt | hge
    · exact (exactWall_and_kappa_below_eps_phi_two_omega_plus_omega hR a hlt).2
    · exact H a ha hnw heps hlim hge

/-- **Sharpened post-landmark first-band `logend` discharge (lifted from `η < ε_(φ(2, 1) + ω)` to
`η < ε_(φ(2, ω) + ω)`)**: for any landmark `b < towerID 1` (`IsEps b`, `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`,
covering `Γ₀`, `SVO`, `LVO`) and any `η < ε_(φ(2, ω) + ω)` with `η < postPhiTwo b`,
the band-`μ` hypothesis `∀ ξ ≤ η, muVal R (postEps b ξ) = ω` alone implies both
`ExactWall (postEps b η)` and `Agreement R (postEps b η)`. -/
theorem postBand_below_eps_phi_two_omega_plus_omega_agreement {R : Rows}
    (hR : presents (· ≤ 2) false R)
    {b η : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b)
    (hη_lt : η < ε_ (phi2Omega + ω)) (hηφ : η < postPhiTwo b)
    (hμ : ∀ ξ ≤ η, muVal R (postEps b ξ) = ω) :
    ExactWall (postEps b η) ∧ Agreement R (postEps b η) := by
  have hlog : logend η < ε_ (phi2Omega + ω) := (logend_le_self η).trans_lt hη_lt
  have hWlog : ExactWall (logend η) :=
    (exactWall_and_kappa_below_eps_phi_two_omega_plus_omega hR (logend η) hlog).2
  have hRed := postBand_exactWall_iff_logend hR hbE hbBHO hbArg hηφ hμ
  exact ⟨hRed.1.2 hWlog, hRed.2.2 hWlog⟩

/-! ### Section 6: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks
open R1Calculator

private def n0 : NONote := NONote.ofNat 0
private def n1 : NONote := NONote.ofNat 1
private def n2 : NONote := NONote.ofNat 2
private def n3 : NONote := NONote.ofNat 3
private def nW : NONote := NONote.oadd n1 1 0 ONote.NFBelow.zero
private def nW1 : NONote := nW + n1
private def nW2p : NONote := NONote.oadd n2 1 0 ONote.NFBelow.zero
private def nW2p2 : NONote := nW2p + n2
private def nW3p : NONote := NONote.oadd n3 1 0 ONote.NFBelow.zero
private def nW3p3 : NONote := nW3p + n3
private def nWW : NONote := NONote.oadd nW 1 0 ONote.NFBelow.zero
private def nWW1 : NONote := nWW + nW1

/-- `< ε₀` kernel check: `endpoint 0 = 0`, `endpoint 1 = 1`, `endpoint 2 = 2`. -/
theorem r1calc_small_nat_walls :
    endpoint n0.val = n0.val ∧ endpoint n1.val = n1.val ∧ endpoint n2.val = n2.val := by decide

/-- `< ε₀` kernel check: `endpoint ω = ω + 1` and `intervalCheck ω (ω + 1) = true`. -/
theorem r1calc_omega_wall :
    endpoint nW.val = nW1.val ∧ intervalCheck nW nW1 = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω^2) = ω^2 + 2` and `intervalCheck (ω^2) (ω^2 + 2) = true`. -/
theorem r1calc_omega_sq_wall :
    endpoint nW2p.val = nW2p2.val ∧ intervalCheck nW2p nW2p2 = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω^3) = ω^3 + 3` and `intervalCheck (ω^3) (ω^3 + 3) = true`. -/
theorem r1calc_omega_cube_wall :
    endpoint nW3p.val = nW3p3.val ∧ intervalCheck nW3p nW3p3 = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω^ω) = ω^ω + ω + 1` and `intervalCheck (ω^ω) (ω^ω + ω + 1) = true`. -/
theorem r1calc_omega_pow_omega_wall :
    endpoint nWW.val = nWW1.val ∧ intervalCheck nWW nWW1 = true := by decide

end R1CalculatorChecks

#print axioms nat_gap_mu_eq_omega
#print axioms nat_gap_repaired_wall_reduction
#print axioms nat_gap_native_wall_lower_of_dvd
#print axioms nat_gap_native_wall_lower
#print axioms nat_gap_native_wall_exact
#print axioms below_phi_two_omega_unconditional
#print axioms nat_gap_native_lh2
#print axioms nat_gap_full_agreement
#print axioms nat_gap_agreement_wilken
#print axioms all_eps_le_phi_two_omega_agreement
#print axioms eps_phi_two_omega_add_nat_eq_nextEps
#print axioms exactWall_and_kappa_below_eps_phi_two_omega_plus_omega
#print axioms veblen_omega_plus_omega_four_way_equivalence
#print axioms phi_two_omega_plus_omega_four_way_equivalence
#print axioms postBranch_agreement_of_residuals_below_phi_two_omega_plus_omega
#print axioms postTransfiniteLandmark_agreement_of_logend_below_phi_two_omega_plus_omega
#print axioms through_second_iff_nonweak_limit_eps_ge_phi_two_omega_plus_omega
#print axioms postBand_below_eps_phi_two_omega_plus_omega_agreement
#print axioms r1calc_small_nat_walls
#print axioms r1calc_omega_wall
#print axioms r1calc_omega_sq_wall
#print axioms r1calc_omega_cube_wall
#print axioms r1calc_omega_pow_omega_wall

end
end LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls
