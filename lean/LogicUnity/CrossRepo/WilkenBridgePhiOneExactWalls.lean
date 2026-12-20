import LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls
import LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
import LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls
import LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
import R1Calculator

/-!
# WILKEN-BRIDGE: Unconditional Exact Native Walls & Full Agreement at `φ(n + 1, 1)` (`n ≥ 1`),
All-Ordinals Frontier `ε_(φ(2, 1) + ω)`, Universal `postEps b ω` Native Wall Equivalence,
and Sharpened `through_second` / Post-Landmark Cutoffs

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`:

1. **Unconditional exact native terminal walls, full 5-way agreement, and `nextEps`-orbit
   agreement at `φ(n + 1, 1)` for every `n ≥ 1` (`Section 1`):**
   - `veblen_one_gapMuBound`: discharges `GapMuBound R n (φ(n + 1, 1))` unconditionally for all `n ≥ 1`.
   - `veblen_one_full_agreement`: proves unconditionally for every `n ≥ 1` (covering `φ(2, 1)`,
     `φ(3, 1)`, `φ(4, 1)`, ...):
     `kappaVal R a = fixedOps.kappa [] a = a`, `muVal R a = muBase 1 a = ω ^ (n + 1)`,
     full common-domain `ν`-agreement, `ExactWall a`, `lhVal a = a * ω ^ (n + 1) + a * (n + 1)`,
     `lh2 R (nuVal R a (muVal R a)) = a * ω ^ (n + 1) + a * (n + 1)`, and `Agreement R a`.
   - `phi_two_one_full_agreement`: concrete specialization at `φ(2, 1)`.
   - `veblen_one_nextEps_orbit_agreement`: unconditional `Agreement R (nextEps^[k] (φ(n + 1, 1)))`
     for every `n ≥ 1` and every `k : ℕ`.

2. **All-ordinals `ExactWall ∧ κ`-agreement frontier raised to `ε_(φ(2, 1) + ω)` (`Section 2`):**
   - `exactWall_and_kappa_below_eps_phi_two_one_plus_omega`: for EVERY ordinal `x < ε_(φ(2, 1) + ω)`
     (principal and non-principal alike), `kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x`.

3. **Universal `postEps b ω` native wall & unconditional 4-way equivalence at `ε_(φ(n + 1, 1) + ω)`
   for every `n ≥ 1` (`Section 3`):**
   - `postEps_omega_native_wall_of_mu_omega`: for EVERY epsilon `b < towerID 1` with
     `postEps b ω < towerID 1` (without requiring `b ≥ Γ₀` or `arg0` hypotheses!),
     `muVal R (postEps b ω) = ω → lhVal (postEps b ω) = postEps b ω * (ω + 1) + 1`.
   - `veblen_one_plus_omega_four_way_equivalence`: unconditionally for every `n ≥ 1`, at
     `e := ε_(φ(n + 1, 1) + ω)`,
     `muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1 ↔ ExactWall e ↔ Agreement R e`.
   - `phi_two_one_plus_omega_four_way_equivalence`: concrete specialization at the new all-ordinals
     frontier `ε_(φ(2, 1) + ω)`.

4. **Sharpened downstream cutoffs lifted from `φ(2, 0)` / `ε_(φ(2, 0) + ω)` to `ε_(φ(2, 1) + ω)`
   (`Section 4`):**
   - `postBranch_agreement_of_residuals_below_phi_two_one_omega` &
     `postTransfiniteLandmark_agreement_of_logend_below_phi_two_one_omega`.
   - `through_second_iff_nonweak_limit_eps_ge_phi_two_one_omega`.
   - `postBand_below_eps_phi_two_one_omega_agreement` (lifting the `Γ₀`/`SVO`/`LVO` post-landmark
     first-band unconditional `logend` discharge from `η < φ(2, 0)` to `η < ε_(φ(2, 1) + ω)`).

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 5`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.WilkenBridgePhiOneExactWalls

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
open DotWilkenBridgeOmegaTerminal (native_nu_omega_exact terminal_wall_omega_bounds)
open DotWilkenBridgeOmegaCopy (omegaTail omega_tail_succ_of_cofinal_copy)
open DotWilkenBridgeBlockFold DotWilkenBridgeCellFold
open DotWilkenBridgeNativeCellFold (in_bar_lower address_grid_dvd positive_residue_rows)
open DotWilkenBridgeNativePairFold (non_initial_row1_same_address_cell)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open private canonical_positive_seed_rank_le seedMap_comp from LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls
open DotWilkenBridgeWeakCycleOrder (WeakCycle)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local
  isSuccLimit_gamma0_local veblenShift)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeBHODonorFanTower (below_BHO_epsilon_bridge)
open WilkenBridgeAllEpsBelowGamma0Walls (shifted_veblen_repaired_global_wall_exact
  all_eps_below_gamma0_bridge)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_add_one)
open WilkenBridgeFiniteVeblenBands (veblen_lt_forkBase_succ_of_lt wilken_lambda_at_shifted_veblen)
open WilkenBridgeFiniteVeblenNativeWalls (GapMuBound finite_band_succ_full_agreement_of_gapMu)
open WilkenBridgeVeblenGapMuWalls (gap_mu_agreement_below_veblen_one phi21 unit_lt_phi21
  phi21_lt_gamma0 phi21_lt_answer phi21_epsilon_fixed phi21_isEps below_phi_two_one_unconditional)
open WilkenBridgePostFixedVeblenBand (postEps postPhiTwo postEps_zero postEps_add_one
  postEps_limit postEps_strictMono postEps_isEps lt_postEps postEps_nat
  exists_postEps_eq_of_eps_gt)
open WilkenBridgePostLandmarkFirstBandNativeWalls (nextEps_iter_agreement_below_BHO
  postBand_exactWall_iff_logend)
open WilkenBridgeFirstBandNativeWalls (lhVal_succ_eq)
open WilkenBridgeNonEpsWallReduction (all_walls_below_gamma0_iff_limit_eps)
open WilkenBridgeNonEpsilonReduction (through_second_iff_nonweak_limit_eps)
open WilkenBridgePostDiagonalTransfiniteWalls (postTransfiniteLandmark)
open WilkenLocation (ExactWall Agreement second postBranch post_eq_V interior_of_residuals)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: Unconditional Exact Native Walls & Full Agreement at `φ(n + 1, 1)` (`n ≥ 1`) -/

private theorem gamma0_lt_towerID_one_local : (Γ₀ : O) < towerID 1 :=
  DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸
    DotWilkenBridgeBHOArithmeticDonors.donor_lt_BHO 2

private theorem forkBase_lt_gamma0_local (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt

private theorem veblen_isEps_nat_local (n : ℕ) (t : O) :
    IsEps (veblen ((n + 1 : ℕ) : O) t) :=
  (veblen_zero_apply _).symm.trans
    (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos n) t)

private theorem one_lt_forkBase_succ (n : ℕ) : (1 : O) < forkBase (n + 1) :=
  one_lt_of_eps (veblen_isEps_nat_local (n + 1) 0)

private theorem veblen_one_lt_gamma0 (n : ℕ) :
    veblen ((n + 1 : ℕ) : O) 1 < Γ₀ :=
  (veblen_lt_forkBase_succ_of_lt (one_lt_forkBase_succ n)).trans (forkBase_lt_gamma0_local (n + 1))

private theorem eps_isEps_local (x : O) : IsEps (ε_ x) := by
  have h := veblen_isEps_nat_local 0 x
  simpa only [zero_add, Nat.cast_one, HeightThetaGammaZero.veblen_one_eq_epsilon] using h

private theorem isSuccLimit_add_local (b : O) {ξ : O} (hlim : IsSuccLimit ξ) :
    IsSuccLimit (b + ξ) := by
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_of_lt (lt_add_of_pos_right b hlim.pos), fun y hy => ?_⟩
  have hlt : Order.succ y < b + ξ := by
    rcases lt_or_ge y b with hyb | hby
    · exact (Order.succ_le_of_lt hyb).trans_lt (lt_add_of_pos_right b hlim.pos)
    · let d := y - b
      have hbd : b + d = y := Ordinal.add_sub_cancel_of_le hby
      have hdξ : d < ξ := by rw [← add_lt_add_iff_left b, hbd]; exact hy.lt
      rw [Order.succ_eq_add_one, ← hbd, add_assoc]
      exact (add_lt_add_iff_left b).2 (hlim.add_one_lt hdξ)
  exact hlt.ne hy.succ_eq

private theorem veblen_one_lt_towerID_one (n : ℕ) :
    veblen ((n + 1 : ℕ) : O) 1 < towerID 1 :=
  (veblen_one_lt_gamma0 n).trans gamma0_lt_towerID_one_local

private theorem gamma0_add_lt {x y : O} (hx : x < Γ₀) (hy : y < Γ₀) : x + y < Γ₀ := by
  have hE : IsEps (Γ₀ : O) :=
    WilkenBridgeRelativeGammaZero.relGammaZero_one_eq_gamma0 ▸
      (WilkenBridgeRelativeGammaZero.relGammaZero_spec (τ := 1) (.inl rfl)).1
  exact principal_of_eps hE hx hy

/-- Unconditional `GapMuBound R n (φ(n + 1, 1))` for every `n ≥ 1`. -/
theorem veblen_one_gapMuBound {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    GapMuBound R n (veblen ((n + 1 : ℕ) : O) 1) := fun _ hβ ep hμ =>
  (gap_mu_agreement_below_veblen_one hR n hn hβ ep hμ).2

/-- **Unconditional exact native terminal wall, `ExactWall`, `lh2`, full 5-way agreement, and
`WilkenLocation.Agreement` at `φ(n + 1, 1)` for EVERY `n ≥ 1`** (covering `φ(2, 1)`,
`φ(3, 1)`, `φ(4, 1)`, ...). -/
theorem veblen_one_full_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m 1
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muVal R a = muBase 1 a ∧
    muVal R a = (ω : O) ^ m ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    ExactWall a ∧
    lhVal a = a * (ω : O) ^ m + a * m ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m ∧
    Agreement R a := by
  dsimp only
  have h1 : (0 : O) + 1 < forkBase (n + 1) := by
    rw [zero_add]; exact one_lt_forkBase_succ n
  have hGap : GapMuBound R n (veblen ((n + 1 : ℕ) : O) (0 + 1)) := by
    rw [zero_add]; exact veblen_one_gapMuBound hR n hn
  have hF := finite_band_succ_full_agreement_of_gapMu hR n h1 hGap
  dsimp only at hF
  rw [zero_add] at hF
  have haΓ : veblen ((n + 1 : ℕ) : O) 1 < Γ₀ := veblen_one_lt_gamma0 n
  have hE : IsEps (veblen ((n + 1 : ℕ) : O) 1) := veblen_isEps_nat_local n 1
  have hB := all_eps_below_gamma0_bridge hR haΓ hE
  have hsh : veblenShift ((n + 1 : ℕ) : O) 1 = 1 :=
    WilkenBridgeFiniteVeblenNativeWalls.veblenShift_eq_self_of_lt_forkBase_succ n (one_lt_forkBase_succ n)
  have hMuW : muBase 1 (veblen ((n + 1 : ℕ) : O) 1) = (ω : O) ^ ((n + 1 : ℕ) : O) := by
    have h := DotWilkenBridgeBelowGamma.wilken_mu_at_shifted_veblen
      (by exact_mod_cast Nat.succ_pos n : (0 : O) < ((n + 1 : ℕ) : O))
      ((natCast_lt_omega0 (n + 1)).trans omega0_lt_gamma0_local)
      (by rw [hsh]; exact haΓ)
    rwa [hsh] at h
  exact ⟨hF.1, hB.2.1, hF.2.1, hF.2.1.trans hMuW, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1,
    hF.2.2.2.2.2.1, hF.2.2.2.2.2.2⟩

/-- Concrete specialization of `veblen_one_full_agreement` at `φ(2, 1)`. -/
theorem phi_two_one_full_agreement {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R phi21 = fixedOps.kappa [] phi21 ∧
    fixedOps.kappa [] phi21 = phi21 ∧
    muVal R phi21 = muBase 1 phi21 ∧
    muVal R phi21 = (ω : O) ^ (2 : O) ∧
    (∀ ξ ≤ (ω : O) ^ (2 : O), nuVal R phi21 ξ = fixedOps.nu [phi21] ξ) ∧
    ExactWall phi21 ∧
    lhVal phi21 = phi21 * (ω : O) ^ (2 : O) + phi21 * 2 ∧
    lh2 R (nuVal R phi21 (muVal R phi21)) = phi21 * (ω : O) ^ (2 : O) + phi21 * 2 ∧
    Agreement R phi21 := by
  have h := veblen_one_full_agreement hR 1 le_rfl
  dsimp only at h
  have h2 : ((1 + 1 : ℕ) : O) = 2 := by norm_num
  rw [h2] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  intro ξ hξ
  exact h.2.2.2.2.1 ξ (h.2.2.2.1.symm ▸ hξ)

/-- **Unconditional `Agreement R` and `ExactWall` on the entire `nextEps`-orbit of `φ(n + 1, 1)`**
for every `n ≥ 1` and every `k : ℕ`. -/
theorem veblen_one_nextEps_orbit_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    Agreement R (nextEps^[k] (veblen ((n + 1 : ℕ) : O) 1)) ∧
    ExactWall (nextEps^[k] (veblen ((n + 1 : ℕ) : O) 1)) := by
  cases k with
  | zero =>
      have h := veblen_one_full_agreement hR n hn
      exact ⟨h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.1⟩
  | succ m =>
      rw [← postEps_nat]
      have h := nextEps_iter_agreement_below_BHO hR (veblen_one_lt_towerID_one n) m
      exact ⟨h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.1⟩

/-! ### Section 2: Unconditional All-Ordinals Frontier Raised to `ε_(φ(2, 1) + ω)` -/

private theorem eps_succ_eq_nextEps_local (γ : O) : ε_ (γ + 1) = nextEps (ε_ γ) := by
  apply le_antisymm
  · have hlt : ε_ γ < nextEps (ε_ γ) := lt_nextEps (ε_ γ)
    have hmem : nextEps (ε_ γ) ∈ Set.range (veblen 1) := by
      rw [mem_range_veblen one_ne_zero]
      intro b hb
      have eb : b = 0 := Order.lt_one_iff.mp hb
      subst b
      simpa [veblen_zero] using (show (ω : O) ^ nextEps (ε_ γ) = nextEps (ε_ γ) from nextEps_isEps _)
    obtain ⟨δ, hδ⟩ := hmem
    have hγδ : γ < δ := by
      rw [← HeightThetaGammaZero.veblen_one_eq_epsilon] at hlt
      rw [← hδ] at hlt
      exact (veblen_right_strictMono 1).lt_iff_lt.1 hlt
    rw [← hδ, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact (veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt hγδ)
  · refine nextEps_le_of_lt_eps ?_ (eps_isEps_local (γ + 1))
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact veblen_right_strictMono 1 (lt_add_one γ)

private theorem eps_fixed_add_eq_postEps {b : O} (hfix : ε_ b = b) :
    ∀ η : O, ε_ (b + (1 + η)) = postEps b η := by
  intro η
  refine Ordinal.limitRecOn η ?_ ?_ ?_
  · rw [add_zero, postEps_zero, eps_succ_eq_nextEps_local, hfix]
  · intro ξ ih
    rw [← add_assoc, ← add_assoc, eps_succ_eq_nextEps_local, postEps_add_one]
    have h : ε_ (b + (1 + ξ)) = postEps b ξ := ih
    rw [← add_assoc] at h
    rw [h]
  · intro ξ hlim ih
    rw [postEps_limit b hlim]
    have h1ξ : 1 + ξ = ξ :=
      Ordinal.add_eq_right_iff_mul_omega0_le.2
        (by rw [one_mul]; exact Ordinal.omega0_le_of_isSuccLimit hlim)
    have hlim_bξ : IsSuccLimit (b + ξ) := isSuccLimit_add_local b hlim
    rw [h1ξ, ← HeightThetaGammaZero.veblen_one_eq_epsilon,
      (isNormal_veblen 1).apply_of_isSuccLimit hlim_bξ]
    apply le_antisymm
    · refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
      rcases lt_or_ge x b with hxb | hbx
      · have h0 : b < b + 1 := lt_add_one b
        calc veblen 1 x ≤ veblen 1 (b + 1) := (veblen_right_strictMono 1).monotone (hxb.trans h0).le
          _ = postEps b 0 := by
              rw [HeightThetaGammaZero.veblen_one_eq_epsilon, eps_succ_eq_nextEps_local,
                hfix, postEps_zero]
          _ ≤ ⨆ d : Set.Iio ξ, postEps b d.1 :=
              Ordinal.le_iSup (fun d : Set.Iio ξ => postEps b d.1) ⟨0, hlim.pos⟩
      · let d := x - b
        have hbd : b + d = x := Ordinal.add_sub_cancel_of_le hbx
        have hdξ : d < ξ := by
          rw [← add_lt_add_iff_left b, hbd]; exact hx
        have h1d_lt : 1 + d < ξ := by
          rcases lt_or_ge d ω with hdω | hωd
          · obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hdω
            rw [hk]
            exact (by exact_mod_cast natCast_lt_omega0 (1 + k) : (1 : O) + (k : O) < ω).trans_le
              (Ordinal.omega0_le_of_isSuccLimit hlim)
          · have h1d : 1 + d = d :=
              Ordinal.add_eq_right_iff_mul_omega0_le.2 (by rw [one_mul]; exact hωd)
            rwa [h1d]
        have hle_step : x ≤ b + (1 + d) := by
          rw [← hbd]
          exact add_le_add_right (le_add_left le_rfl) b
        calc veblen 1 x ≤ veblen 1 (b + (1 + d)) := (veblen_right_strictMono 1).monotone hle_step
          _ = postEps b d := by rw [HeightThetaGammaZero.veblen_one_eq_epsilon]; exact ih d hdξ
          _ ≤ ⨆ y : Set.Iio ξ, postEps b y.1 :=
              Ordinal.le_iSup (fun y : Set.Iio ξ => postEps b y.1) ⟨d, hdξ⟩
    · refine Ordinal.iSup_le fun ⟨d, hd⟩ => ?_
      rw [← ih d hd, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
      have h1d_lt : 1 + d < ξ := by
        rcases lt_or_ge d ω with hdω | hωd
        · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hdω
          exact (by exact_mod_cast natCast_lt_omega0 (1 + k) : (1 : O) + (k : O) < ω).trans_le
            (Ordinal.omega0_le_of_isSuccLimit hlim)
        · have h1d : 1 + d = d :=
            Ordinal.add_eq_right_iff_mul_omega0_le.2 (by rw [one_mul]; exact hωd)
          rwa [h1d]
      exact Ordinal.le_iSup (fun y : Set.Iio (b + ξ) => veblen 1 y.1)
        ⟨b + (1 + d), (add_lt_add_iff_left b).2 h1d_lt⟩

/-- For any `ε`-fixed point `b`, `ε_(b + ω) = postEps b ω`. -/
theorem eps_fixed_add_omega_eq_postEps {b : O} (hfix : ε_ b = b) :
    ε_ (b + ω) = postEps b ω := by
  have h := eps_fixed_add_eq_postEps hfix ω
  rwa [Ordinal.one_add_omega0] at h

/-- For every `k : ℕ`, `ε_(φ(2, 1) + k) = nextEps^[k] φ(2, 1)`. -/
theorem eps_phi_two_one_add_nat_eq_nextEps (k : ℕ) :
    ε_ (phi21 + (k : O)) = nextEps^[k] phi21 := by
  induction k with
  | zero => simp [phi21_epsilon_fixed]
  | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, eps_succ_eq_nextEps_local, ih, Function.iterate_succ_apply']

/-- **Unconditional all-ordinals `ExactWall` and `κ`-agreement below `ε_(φ(2, 1) + ω)`**:
extends the unconditional all-ordinals frontier from `φ(2, 1)` to `ε_(φ(2, 1) + ω)`
(covering `φ(2, 1)` itself and every successor epsilon `ε_(φ(2, 1) + k + 1)` as well as
all non-principal ordinals below `ε_(φ(2, 1) + ω)`). -/
theorem exactWall_and_kappa_below_eps_phi_two_one_plus_omega {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    ∀ x < ε_ (phi21 + ω), kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  have hbound_lt_gamma0 : ε_ (phi21 + ω) < Γ₀ :=
    veblen_lt_gamma0_of_lt (one_lt_omega0.trans omega0_lt_gamma0_local)
      (gamma0_add_lt phi21_lt_gamma0 omega0_lt_gamma0_local)
  rw [all_walls_below_gamma0_iff_limit_eps hR hbound_lt_gamma0.le]
  intro a ha ep hlim
  rcases lt_trichotomy a phi21 with hlt | rfl | hgt
  · exact (below_phi_two_one_unconditional hR a hlt).2
  · exact (phi_two_one_full_agreement hR).2.2.2.2.2.1
  · exfalso
    have hm : a ∈ Set.range (veblen 1) := by
      rw [mem_range_veblen one_ne_zero]
      intro b hb
      have eb : b = 0 := Order.lt_one_iff.mp hb
      subst b
      simpa [veblen_zero] using (show (ω : O) ^ a = a from ep)
    obtain ⟨ξ, hξ⟩ := hm
    rw [HeightThetaGammaZero.veblen_one_eq_epsilon] at hξ
    have hξ_gt : phi21 < ξ := by
      rw [← phi21_epsilon_fixed, ← hξ] at hgt
      exact (veblen_right_strictMono 1).lt_iff_lt.1 hgt
    have hξ_lt : ξ < phi21 + ω := by
      rw [← hξ] at ha
      exact (veblen_right_strictMono 1).lt_iff_lt.1 ha
    let d := ξ - phi21
    have hpd : phi21 + d = ξ := Ordinal.add_sub_cancel_of_le hξ_gt.le
    have hdp : 0 < d := pos_iff_ne_zero.2 fun hz => by
      rw [hz, add_zero] at hpd; exact hξ_gt.ne hpd
    have hdω : d < ω := by
      rw [← add_lt_add_iff_left phi21, hpd]; exact hξ_lt
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hdω
    cases k with
    | zero => exact hdp.ne' (by simpa using hk)
    | succ m =>
        have hξ_eq : ξ = phi21 + (m : O) + 1 := by
          rw [← hpd, hk, Nat.cast_succ, add_assoc]
        have ha_eq : a = nextEps (ε_ (phi21 + (m : O))) := by
          rw [← hξ, hξ_eq, eps_succ_eq_nextEps_local]
        exact hlim (ε_ (phi21 + (m : O))) ha_eq

/-! ### Section 3: Universal `postEps b ω` Native Wall & 4-Way Equivalence at `ε_(φ(n + 1, 1) + ω)` -/

/-- One-seed reflection configuration for `postEps b ω` under `muVal R (postEps b ω) = ω`:
encodes `Y_pre` for `lhVal b` inside `(u, v)` and a single witness `w` strictly above `v`
with `R 1 u w`. -/
private def HasFirstLimitSeed (R : Rows) (Y_pre : Finset O) (u : O) : Prop :=
  ∃ v w : O, u < v ∧ R 2 u v ∧ v < w ∧ R 1 u w ∧
    ∃ f_pre : O → O, SeedMap R Y_pre f_pre ∧ ∀ q ∈ Y_pre, u < f_pre q ∧ f_pre q < v

private theorem hasFirstLimitSeed_shift_down_min1 {R : Rows} (hR : presents (· ≤ 2) false R)
    {Y_pre : Finset O} {c u : O} (hc : Min1 (R 1) c) (hcu : c < u)
    (hS : HasFirstLimitSeed R Y_pre u) :
    HasFirstLimitSeed R Y_pre (u - c) := by
  obtain ⟨v, w, huv, h2uv, hvw, h1uw, f_pre, hpreM, hpreB⟩ := hS
  have hsub (x : O) (hx : c < x) : c + (x - c) = x ∧ 0 < x - c := by
    have heq := Ordinal.add_sub_cancel_of_le hx.le
    refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_⟩
    rw [hz, add_zero] at heq
    exact hx.ne heq
  have hlt_sub {x y : O} (hx : c < x) (hxy : x < y) : x - c < y - c := by
    rw [← add_lt_add_iff_left c, (hsub x hx).1, (hsub y (hx.trans hxy)).1]
    exact hxy
  have hR1_sub {x y : O} (hx : c < x) (hxy : x < y) (hr : R 1 x y) : R 1 (x - c) (y - c) := by
    have hlt := hlt_sub hx hxy
    have h := (min1_shift_iff hR hc (hsub x hx).2 hlt.le).1.1
    rw [(hsub x hx).1, (hsub y (hx.trans hxy)).1] at h
    exact h hr
  have hR2_sub {x y : O} (hx : c < x) (hxy : x < y) (hr : R 2 x y) : R 2 (x - c) (y - c) := by
    have hlt := hlt_sub hx hxy
    have h := (min1_shift_iff hR hc (hsub x hx).2 hlt.le).2.1
    rw [(hsub x hx).1, (hsub y (hx.trans hxy)).1] at h
    exact h hr
  refine ⟨v - c, w - c, hlt_sub hcu huv, hR2_sub hcu huv h2uv,
    hlt_sub (hcu.trans huv) hvw, hR1_sub hcu (huv.trans hvw) h1uw,
    fun q => f_pre q - c, ?_, ?_⟩
  · exact seedMap_comp (g := fun x => x - c) hpreM
      (fun x hx _ _ h => hlt_sub (hcu.trans (hpreB x hx).1) h)
      (fun x hx _ _ h hr => hR1_sub (hcu.trans (hpreB x hx).1) h hr)
      (fun x hx _ _ h hr => hR2_sub (hcu.trans (hpreB x hx).1) h hr)
  · intro q hq
    exact ⟨hlt_sub hcu (hpreB q hq).1, hlt_sub (hcu.trans (hpreB q hq).1) (hpreB q hq).2⟩

private theorem no_dvd_in_cell_local {a g v : O} (ap : 0 < a) (hg : a ∣ g)
    (hlt1 : g < v) (hlt2 : v < g + a) : ¬ a ∣ v := by
  rintro ⟨q, rfl⟩
  obtain ⟨p, rfl⟩ := hg
  have hpq : p < q := (Ordinal.isNormal_mul_right ap).strictMono.lt_iff_lt.1 hlt1
  have hqp1 : q < p + 1 := by
    rw [← mul_add_one] at hlt2
    exact (Ordinal.isNormal_mul_right ap).strictMono.lt_iff_lt.1 hlt2
  exact (Order.add_one_le_of_lt hpq).not_gt hqp1

/-- **Universal native terminal wall at `postEps b ω` for EVERY epsilon `b < towerID 1` with
`postEps b ω < towerID 1`**: without requiring `b ≥ Γ₀` or `arg0` hypotheses,
`muVal R (postEps b ω) = ω → lhVal (postEps b ω) = postEps b ω * (ω + 1) + 1`. -/
theorem postEps_omega_native_wall_of_mu_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    {b : O} (hbE : IsEps b) (hbBHO : b < towerID 1) (heBHO : postEps b ω < towerID 1)
    (hμe : muVal R (postEps b ω) = ω) :
    lhVal (postEps b ω) = postEps b ω * (ω + 1) + 1 := by
  let e := postEps b ω
  have heE : IsEps e := postEps_isEps b ω
  obtain ⟨_, heA, hke, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR heBHO heE
  obtain ⟨e1, ei⟩ := admissible_epsilon heE
  obtain ⟨_, hbA, hkb, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR hbBHO hbE
  -- Step 1: Lower bound `e * (ω + 1) + 1 ≤ lhVal e` via `omega_tail_succ_of_cofinal_copy`.
  have hlo : e * (ω + 1) + 1 ≤ lhVal e := by
    have hbase : omegaTail R e 0 ≤ lhVal e := by
      simpa only [omegaTail, add_zero] using (terminal_wall_omega_bounds hR heA heE hμe).1
    have hcof : ∀ t < e, ∃ β, t < β ∧ β < e ∧ (ω : O) ^ β = β ∧
        muVal R β = ω ∧ omegaTail R β 0 ≤ lhVal β := by
      intro t ht
      change t < postEps b ω at ht
      rw [postEps_limit b isSuccLimit_omega0] at ht
      obtain ⟨⟨δ, hδω⟩, htδ⟩ := Ordinal.lt_iSup_iff.1 ht
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hδω
      have hck := nextEps_iter_agreement_below_BHO hR hbBHO k
      refine ⟨postEps b k, htδ, postEps_strictMono b (natCast_lt_omega0 k),
        postEps_isEps b k, hck.2.2.2.1, ?_⟩
      change kappaVal R (postEps b k) * (ω + 1) + 0 ≤ lhVal (postEps b k)
      rw [hck.2.2.1, add_zero, hck.2.2.2.2.2.2.1]
    have hbc : omegaTail R e 0 + 1 < coreBound :=
      HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt
        (hbase.trans_lt (lhVal_lt_coreBound heA))
    have hR1 : R 1 (kappaVal R e) (omegaTail R e 0 + 1) :=
      omega_tail_succ_of_cofinal_copy hR heA heE hμe
        (zero_lt_one.trans (native_kappa_gt_one hR heA heE)) hbase hcof hbc
    have hle : omegaTail R e 0 + 1 ≤ lhVal e := (kappaVal_spec hR heA).2.1.2 hR1
    unfold omegaTail at hle
    rw [add_zero, hke] at hle
    exact hle
  -- Step 2: Upper bound `lhVal e ≤ e * (ω + 1) + 1` via 1-seed reflection.
  refine le_antisymm (le_of_not_gt fun hgt => ?_) hlo
  have hbe : b < e := lt_postEps b ω
  have hlhb_lt_e : lhVal b < e := (lhVal_lt_kappaVal_of_lt hR hbe heA).trans_eq hke
  have hb_le_lh : b ≤ lhVal b := by have h := kappaVal_le_lhVal hR hbA; rwa [hkb] at h
  -- Finite seed `Y_pre` for `lhVal b`
  obtain ⟨Y_pre, hY_pre_sub, hY_pre_rank⟩ :=
    canonical_positive_seed_rank_le hR (lhVal_mem hbA)
  -- Build `HasFirstLimitSeed R Y_pre (e * ω)` at `v = e * (ω + 1)`, `w = e * (ω + 1) + 1 < lhVal e`
  let u_top : O := e * ω
  let v_top : O := e * (ω + 1)
  let w_top : O := e * (ω + 1) + 1
  have hu_lt_v : u_top < v_top :=
    (Ordinal.isNormal_mul_right e1.pos).strictMono (lt_add_one ω)
  have hv_lt_w : v_top < w_top := lt_add_one v_top
  have hnu_e : nuVal R e ω = u_top := by
    rw [native_nu_omega_exact hR heA heE hμe, hke]
  have h2_uv : R 2 u_top v_top := by
    rw [← hnu_e]
    refine (rowTwo_nuVal_iff_mem_bar_dvd hR e1 heA ei hμe.ge).2 ⟨?_, ?_⟩
    · rw [blockJBar, if_neg (by rw [hμe]; exact lt_irrefl _), hnu_e]
      exact ⟨hu_lt_v.le, (lt_add_one v_top).le.trans hlo⟩
    · rw [hke]; exact dvd_mul_right e (ω + 1)
  have h1_e_lha : R 1 e (lhVal e) := by
    have h := (kappaVal_spec hR heA).2.1.1; rwa [hke] at h
  have h1_uw : R 1 u_top w_top := by
    rw [← hnu_e]
    refine bar_rowone hR e1 heA ei hμe.ge ?_
    rw [blockJBar, if_neg (by rw [hμe]; exact lt_irrefl _), hnu_e]
    exact ⟨(hu_lt_v.trans hv_lt_w).le, hgt.le⟩
  have hf_pre_seed : SeedMap R Y_pre (fun q => u_top + q) := by
    refine ⟨fun x hx y hy hxy => (add_lt_add_iff_left u_top).2 hxy,
      fun x hx y hy hxy hr => ?_, fun x hx y hy hxy hr => ?_⟩
    · have h := (smallInterval_recurrence hR e1 heA ei ω x y (hY_pre_sub x hx).1 hxy.le
        (((hY_pre_sub y hy).2.trans_lt hlhb_lt_e).le.trans_eq hke.symm)).1.2 hr
      rwa [hke] at h
    · have h := (smallInterval_recurrence hR e1 heA ei ω x y (hY_pre_sub x hx).1 hxy.le
        (((hY_pre_sub y hy).2.trans_lt hlhb_lt_e).le.trans_eq hke.symm)).2.2 hr
      rwa [hke] at h
  have hf_pre_bounds : ∀ q ∈ Y_pre, u_top < u_top + q ∧ u_top + q < v_top := fun q hq =>
    ⟨lt_add_of_pos_right u_top (hY_pre_sub q hq).1,
     by
       have hlt : u_top + q < u_top + e :=
         (add_lt_add_iff_left u_top).2 ((hY_pre_sub q hq).2.trans_lt hlhb_lt_e)
       simpa only [u_top, v_top, mul_add_one] using hlt⟩
  have hP_e : HasFirstLimitSeed R Y_pre u_top :=
    ⟨v_top, w_top, hu_lt_v, h2_uv, hv_lt_w, h1_uw, fun q => u_top + q, hf_pre_seed, hf_pre_bounds⟩
  have h_exists_lt_e : ∃ u₀ < e, HasFirstLimitSeed R Y_pre u₀ := by
    let S : Finset O := {u_top, v_top, w_top} ∪ Y_pre.image (fun q => u_top + q)
    have hS_lt : ∀ x ∈ S, x < lhVal e := by
      intro x hx
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx
      rcases hx with (rfl | rfl | rfl) | ⟨q, hq, rfl⟩
      · exact (hu_lt_v.trans hv_lt_w).trans hgt
      · exact hv_lt_w.trans hgt
      · exact hgt
      · exact ((hf_pre_bounds q hq).2.trans hv_lt_w).trans hgt
    obtain ⟨g, hG, hgb, _⟩ := covering_lt_of_rowOne hR h1_e_lha hS_lt
    have hu_mem : u_top ∈ S := by simp [S]
    have hv_mem : v_top ∈ S := by simp [S]
    have hw_mem : w_top ∈ S := by simp [S]
    have hq_mem (q : O) (hq : q ∈ Y_pre) : u_top + q ∈ S := by
      simp only [S, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨q, hq, rfl⟩
    refine ⟨g u_top, hgb u_top hu_mem, g v_top, g w_top,
      hG.1 u_top hu_mem v_top hv_mem hu_lt_v,
      hG.2.2 u_top hu_mem v_top hv_mem h2_uv,
      hG.1 v_top hv_mem w_top hw_mem hv_lt_w,
      hG.2.1 u_top hu_mem w_top hw_mem h1_uw,
      fun q => g (u_top + q), ?_, ?_⟩
    · exact seedMap_comp hf_pre_seed
        (fun x hx y hy h => hG.1 _ (hq_mem x hx) _ (hq_mem y hy) h)
        (fun x hx y hy _ hr => hG.2.1 _ (hq_mem x hx) _ (hq_mem y hy) hr)
        (fun x hx y hy _ hr => hG.2.2 _ (hq_mem x hx) _ (hq_mem y hy) hr)
    · intro q hq
      exact ⟨hG.1 _ hu_mem _ (hq_mem q hq) (hf_pre_bounds q hq).1,
             hG.1 _ (hq_mem q hq) _ hv_mem (hf_pre_bounds q hq).2⟩
  -- Take the LEAST `u₀` satisfying `HasFirstLimitSeed R Y_pre u₀`
  let u₀ := sInf {u | HasFirstLimitSeed R Y_pre u}
  have hne : {u | HasFirstLimitSeed R Y_pre u}.Nonempty := ⟨u_top, hP_e⟩
  have hLeast : HasFirstLimitSeed R Y_pre u₀ ∧ ∀ u, HasFirstLimitSeed R Y_pre u → u₀ ≤ u :=
    ⟨csInf_mem hne, fun _ hu => csInf_le' hu⟩
  obtain ⟨u₁, hu₁_lt, hu₁_seed⟩ := h_exists_lt_e
  have hu₀_lt_e : u₀ < e := (hLeast.2 u₁ hu₁_seed).trans_lt hu₁_lt
  obtain ⟨v', w', hu₀v', h2', hv'w', h1uw', f_pre, hpreM', hpreB'⟩ := hLeast.1
  -- Find the unique host `b' := kIndex u₀ < e` with `u₀ ∈ CompI R b'`
  let b' := kIndex u₀
  have hb'_lt_e : b' < e := (lt_kappaVal_iff_kIndex_lt hR heA).1 (hke.symm ▸ hu₀_lt_e)
  have hb'A : b' < A := hb'_lt_e.trans heA
  have hu₀_comp : u₀ ∈ RnCarlsonRecurrence.CompI R b' :=
    (kIndex_eq_iff_mem_compI hR hb'A).1 rfl
  have hR1_kb'_u₀ : R 1 (kappaVal R b') u₀ :=
    (laws hR).between (kappaVal_spec hR hb'A).2.1.1 hu₀_comp.1 hu₀_comp.2
  have hv'_le_lhb' : v' ≤ lhVal b' :=
    (kappaVal_spec hR hb'A).2.1.2 ((laws hR).trans hR1_kb'_u₀ (rows2_rows1 hR h2'))
  have hw'_le_lhb' : w' ≤ lhVal b' :=
    (kappaVal_spec hR hb'A).2.1.2 ((laws hR).trans hR1_kb'_u₀ h1uw')
  have hb'_pos : 0 < b' := by
    by_contra! hb0
    have hb0' : b' = 0 := nonpos_iff_eq_zero.1 hb0
    rw [hb0', lhVal_zero] at hv'_le_lhb'
    exact (zero_le.trans_lt hu₀v').not_ge hv'_le_lhb'
  -- Eliminate `u₀ = kappaVal R b'` via `not_rowTwo_of_min1`
  have hkb'_lt_u₀ : kappaVal R b' < u₀ := by
    refine hu₀_comp.1.lt_of_ne fun heq => ?_
    exact RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (kappaVal_spec hR hb'A).1 (heq ▸ hu₀v') (heq ▸ h2')
  -- Case A: `b'` is NOT an epsilon number → shift down by `kappaVal R b'`
  by_cases hEb' : IsEps b'
  swap
  · have hlhb'_lt : lhVal b' < kappaVal R b' + kappaVal R b' := by
      by_contra! hge
      have hRdouble : R 1 (kappaVal R b') (kappaVal R b' + kappaVal R b') :=
        (laws hR).between (kappaVal_spec hR hb'A).2.1.1 le_self_add hge
      exact hEb' ((kappaVal_rowOne_double_iff_epsilon hR hb'_pos hb'A).1 hRdouble)
    have hu''_lt : u₀ - kappaVal R b' < u₀ := by
      have hlt_kb' : u₀ - kappaVal R b' < kappaVal R b' := by
        rw [← add_lt_add_iff_left (kappaVal R b'), Ordinal.add_sub_cancel_of_le hkb'_lt_u₀.le]
        exact hu₀_comp.2.trans_lt hlhb'_lt
      exact hlt_kb'.trans hkb'_lt_u₀
    exact hu''_lt.not_ge (hLeast.2 _ (hasFirstLimitSeed_shift_down_min1 hR
      (kappaVal_spec hR hb'A).1 hkb'_lt_u₀ hLeast.1))
  -- Case B: `b'` IS an epsilon number; first eliminate `b' ≤ b` via `Y_pre`!
  have hlhb_lt_v' : lhVal b < v' := by
    have hv'_pos : 0 < v' := zero_le.trans_lt hu₀v'
    let t_pre := Y_pre.sup f_pre
    have ht_pre_lt_v' : t_pre < v' := (Finset.sup_lt_iff hv'_pos).2 (fun q hq => (hpreB' q hq).2)
    have hf_pre_pos (q : O) (hq : q ∈ Y_pre) : 0 < f_pre q := zero_le.trans_lt (hpreB' q hq).1
    have hlh_le : lhVal b ≤ t_pre :=
      hY_pre_rank f_pre hpreM' hf_pre_pos t_pre (fun q hq => Finset.le_sup (f := f_pre) hq)
    exact hlh_le.trans_lt ht_pre_lt_v'
  have hb_lt_b' : b < b' := by
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hv'_le_lhb'
      exact hlhb_lt_v'.not_ge hv'_le_lhb'
    · have hlhb'_lt_b : lhVal b' < b := (lhVal_lt_kappaVal_of_lt hR hlt hbA).trans_eq hkb
      exact (hlhb_lt_v'.trans_le hv'_le_lhb').not_ge (hlhb'_lt_b.le.trans hb_le_lh)
  -- Hence `b < b' < postEps b ω`, so `b' = postEps b k` for some `k : ℕ`!
  obtain ⟨γ, hγeq⟩ := exists_postEps_eq_of_eps_gt hb_lt_b' hEb'
  have hγω : γ < ω := (postEps_strictMono b).lt_iff_lt.1 (hγeq.trans_lt hb'_lt_e)
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hγω
  have hck := nextEps_iter_agreement_below_BHO hR hbBHO k
  rw [hγeq] at hck
  have hkb' : kappaVal R b' = b' := hck.2.2.1
  have hμb' : muVal R b' = ω := hck.2.2.2.1
  have hlhb'_eq : lhVal b' = b' * (ω + 1) := hck.2.2.2.2.2.2.1
  obtain ⟨b'1, b'i⟩ := admissible_epsilon hEb'
  have hlhb'_lt_next : lhVal b' < b' * (ω + 2) := by
    simpa only [hkb'] using (terminal_wall_omega_bounds hR hb'A hEb' hμb').2
  -- Decompose `u₀` inside `blockJBar R b' ξ`
  obtain ⟨ξ, hξμ, hu₀_bar⟩ := (mem_compI_iff_exists_blockJBar hR b'1 hb'A b'i).1 hu₀_comp
  let q := slot (nuVal R b' ξ) (kappaVal R b') u₀
  let r := rem (nuVal R b' ξ) (kappaVal R b') u₀
  have hr_lt : r < kappaVal R b' := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hb'A hEb'))
  have hu₀_addr : address R b' ξ q r = u₀ := slot_split (in_bar_lower hu₀_bar)
  have hq_lt_b' : q < b' := by
    have hqb'_le : b' * q ≤ lhVal b' := by
      have h1 : kappaVal R b' * q ≤ address R b' ξ q r := le_add_self.trans le_self_add
      rw [hkb', hu₀_addr] at h1
      exact h1.trans hu₀_comp.2
    have hq_lt_w2 : q < ω + 2 :=
      (Ordinal.isNormal_mul_right b'1.pos).strictMono.lt_iff_lt.1 (hqb'_le.trans_lt hlhb'_lt_next)
    have hw2_lt_b' : ω + 2 < b' := by
      have hlim := NativeMuFirstLevel.eps_limit hEb' b'1.pos
      have hw_lt : (ω : O) < b' := (omega0_le_of_opow_self hEb').lt_of_ne fun heq => by
        have h1 : (ω : O) ^ (ω : O) = ω := by have := hEb'; rw [← heq] at this; exact this
        have h2 : (ω : O) < (ω : O) ^ (ω : O) := by
          simpa only [opow_one] using (Ordinal.isNormal_opow one_lt_omega0).strictMono one_lt_omega0
        exact h2.ne h1.symm
      exact hlim.add_one_lt (hlim.add_one_lt hw_lt) |> fun h => by
        simpa only [add_assoc, show (1 : O) + 1 = 2 by norm_num] using h
    exact hq_lt_w2.trans hw2_lt_b'
  -- Subcase B1: `0 < r` → shift down by `grid := nuVal R b' ξ + kappaVal R b' * q`
  by_cases hr0 : r = 0
  swap
  · have hrp : 0 < r := pos_iff_ne_zero.2 hr0
    have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b' :=
      ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb'⟩
    have hw'_comp : w' ∈ RnCarlsonRecurrence.CompI R b' :=
      ⟨hu₀_comp.1.trans (hu₀v'.trans hv'w').le, hw'_le_lhb'⟩
    obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b'1 hb'A b'i).1 hv'_comp
    obtain ⟨ζw, hζwμ, hw'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b'1 hb'A b'i).1 hw'_comp
    let sv := slot (nuVal R b' ζv) (kappaVal R b') v'
    let tv := rem (nuVal R b' ζv) (kappaVal R b') v'
    let sw := slot (nuVal R b' ζw) (kappaVal R b') w'
    let tw := rem (nuVal R b' ζw) (kappaVal R b') w'
    have htv_lt : tv < kappaVal R b' := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hb'A hEb'))
    have htw_lt : tw < kappaVal R b' := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hb'A hEb'))
    have hv'_addr : address R b' ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
    have hw'_addr : address R b' ζw sw tw = w' := slot_split (in_bar_lower hw'_bar)
    have hsame_v := non_initial_row1_same_address_cell hR hb'A hEb' hξμ hζvμ hq_lt_b' hr_lt htv_lt
      (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
      (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
    have hsame_w := non_initial_row1_same_address_cell hR hb'A hEb' hξμ hζwμ hq_lt_b' hr_lt htw_lt
      (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hw'_addr.symm ▸ hw'_bar)
      (hu₀_addr.symm ▸ hw'_addr.symm ▸ h1uw')
    let grid := nuVal R b' ξ + kappaVal R b' * q
    have hgrid_u : grid + r = u₀ := hu₀_addr
    have hgrid_v : grid + tv = v' := by
      have := hv'_addr; rw [← hsame_v.1, ← hsame_v.2] at this; exact this
    have hgrid_w : grid + tw = w' := by
      have := hw'_addr; rw [← hsame_w.1, ← hsame_w.2] at this; exact this
    have hgrid_dvd : kappaVal R b' ∣ grid := address_grid_dvd hR hb'A hEb' hξμ q
    obtain ⟨m_g, hm_g⟩ := hgrid_dvd
    have hgrid_pos : 0 < grid :=
      (zero_lt_one.trans (native_kappa_gt_one hR hb'A hEb')).trans_le
        ((nuVal_mem_nuSet hR b'1 hb'A b'i hξμ).1.1.trans le_self_add)
    have hsub_grid {x : O} (hx : grid < x) (hx_lt : x < grid + kappaVal R b') :
        grid + (x - grid) = x ∧ 0 < x - grid ∧ x - grid < kappaVal R b' :=
      ⟨Ordinal.add_sub_cancel_of_le hx.le,
       pos_iff_ne_zero.2 fun hz => by
         have := Ordinal.add_sub_cancel_of_le hx.le; rw [hz, add_zero] at this; exact hx.ne this,
       (add_lt_add_iff_left grid).1 (by rwa [Ordinal.add_sub_cancel_of_le hx.le])⟩
    have hgrid_lt_fpre (p : O) (hp : p ∈ Y_pre) : grid < f_pre p :=
      (hgrid_u ▸ lt_add_of_pos_right grid hrp).trans (hpreB' p hp).1
    have hfpre_lt_next (p : O) (hp : p ∈ Y_pre) : f_pre p < grid + kappaVal R b' :=
      (hpreB' p hp).2.trans (hgrid_v ▸ (add_lt_add_iff_left grid).2 htv_lt)
    have hseed_r : HasFirstLimitSeed R Y_pre r := by
      refine ⟨tv, tw,
        (add_lt_add_iff_left grid).1 (by rwa [hgrid_u, hgrid_v]),
        ?_,
        (add_lt_add_iff_left grid).1 (by rwa [hgrid_v, hgrid_w]),
        ?_,
        fun p => f_pre p - grid, ?_, ?_⟩
      · have hlt_rtv : r < tv := (add_lt_add_iff_left grid).1 (by rwa [hgrid_u, hgrid_v])
        have h := (smallInterval_recurrence hR b'1 hb'A b'i m_g r tv hrp hlt_rtv.le htv_lt.le).2.1
        rw [← hm_g, hgrid_u, hgrid_v] at h
        exact h h2'
      · have hlt_rtw : r < tw :=
          (add_lt_add_iff_left grid).1 (by rw [hgrid_u, hgrid_w]; exact hu₀v'.trans hv'w')
        have h := (smallInterval_recurrence hR b'1 hb'A b'i m_g r tw hrp hlt_rtw.le htw_lt.le).1.1
        rw [← hm_g, hgrid_u, hgrid_w] at h
        exact h h1uw'
      · refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy hr' => ?_, fun x hx y hy hxy hr' => ?_⟩
        · have sx := hsub_grid (hgrid_lt_fpre x hx) (hfpre_lt_next x hx)
          have sy := hsub_grid (hgrid_lt_fpre y hy) (hfpre_lt_next y hy)
          exact (add_lt_add_iff_left grid).1 (by rw [sx.1, sy.1]; exact hpreM'.1 x hx y hy hxy)
        · have sx := hsub_grid (hgrid_lt_fpre x hx) (hfpre_lt_next x hx)
          have sy := hsub_grid (hgrid_lt_fpre y hy) (hfpre_lt_next y hy)
          have hlt : f_pre x - grid < f_pre y - grid :=
            (add_lt_add_iff_left grid).1 (by rw [sx.1, sy.1]; exact hpreM'.1 x hx y hy hxy)
          have h := (smallInterval_recurrence hR b'1 hb'A b'i m_g _ _ sx.2.1 hlt.le sy.2.2.le).1.1
          rw [← hm_g, sx.1, sy.1] at h
          exact h (hpreM'.2.1 x hx y hy hxy hr')
        · have sx := hsub_grid (hgrid_lt_fpre x hx) (hfpre_lt_next x hx)
          have sy := hsub_grid (hgrid_lt_fpre y hy) (hfpre_lt_next y hy)
          have hlt : f_pre x - grid < f_pre y - grid :=
            (add_lt_add_iff_left grid).1 (by rw [sx.1, sy.1]; exact hpreM'.1 x hx y hy hxy)
          have h := (smallInterval_recurrence hR b'1 hb'A b'i m_g _ _ sx.2.1 hlt.le sy.2.2.le).2.1
          rw [← hm_g, sx.1, sy.1] at h
          exact h (hpreM'.2.2 x hx y hy hxy hr')
      · intro p hp
        have sp := hsub_grid (hgrid_lt_fpre p hp) (hfpre_lt_next p hp)
        exact ⟨(add_lt_add_iff_left grid).1 (by rw [hgrid_u, sp.1]; exact (hpreB' p hp).1),
               (add_lt_add_iff_left grid).1 (by rw [sp.1, hgrid_v]; exact (hpreB' p hp).2)⟩
    have hr_lt_u₀ : r < u₀ := hr_lt.trans hkb'_lt_u₀
    exact hr_lt_u₀.not_ge (hLeast.2 r hseed_r)
  -- Subcase B2: `r = 0` and `0 < q` → impossible since `R 2 u₀ v'` forces `kappaVal R b' ∣ v'`
  by_cases hq0 : q = 0
  swap
  · have hqp : 0 < q := pos_iff_ne_zero.2 hq0
    have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b' :=
      ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb'⟩
    obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b'1 hb'A b'i).1 hv'_comp
    let sv := slot (nuVal R b' ζv) (kappaVal R b') v'
    let tv := rem (nuVal R b' ζv) (kappaVal R b') v'
    have htv_lt : tv < kappaVal R b' := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hb'A hEb'))
    have hv'_addr : address R b' ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
    have hsame_v := non_initial_row1_same_address_cell hR hb'A hEb' hξμ hζvμ hq_lt_b' hr_lt htv_lt
      (Or.inl hqp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
      (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
    have htv0 : tv = 0 := by
      by_contra htv_ne
      have htvp : 0 < tv := pos_iff_ne_zero.2 htv_ne
      have hdvd_v' : kappaVal R b' ∣ v' := by
        have hgrid_dvd : kappaVal R b' ∣ u₀ := by
          have := address_grid_dvd hR hb'A hEb' hξμ q
          rwa [show nuVal R b' ξ + kappaVal R b' * q = u₀ by
            simpa only [address, hr0, add_zero] using hu₀_addr] at this
        exact dvd_of_rowTwo_dvd hR b'1 hb'A b'i hgrid_dvd h2'
      have hgrid_dvd : kappaVal R b' ∣ nuVal R b' ξ + kappaVal R b' * q :=
        address_grid_dvd hR hb'A hEb' hξμ q
      have hkp : 0 < kappaVal R b' := zero_lt_one.trans (native_kappa_gt_one hR hb'A hEb')
      have hlt1 : nuVal R b' ξ + kappaVal R b' * q < v' := by
        rw [← hv'_addr, ← hsame_v.1, ← hsame_v.2]
        exact lt_add_of_pos_right _ htvp
      have hlt2 : v' < nuVal R b' ξ + kappaVal R b' * q + kappaVal R b' := by
        rw [← hv'_addr, ← hsame_v.1, ← hsame_v.2]
        exact (add_lt_add_iff_left _).2 htv_lt
      exact no_dvd_in_cell_local hkp hgrid_dvd hlt1 hlt2 hdvd_v'
    have heq : u₀ = v' := by
      rw [← hu₀_addr, ← hv'_addr, hsame_v.1, hsame_v.2, hr0, htv0]
    exact hu₀v'.ne heq
  -- Subcase B3: `r = 0` and `q = 0` → `u₀ = nuVal R b' ξ`, forces `ξ = ω`, `v' = b' * (ω + 1) = lhVal b'`,
  -- contradicting `v' < w' ≤ lhVal b'`!
  have hu₀_eq_nu : u₀ = nuVal R b' ξ := by
    simpa only [address, hq0, hr0, mul_zero, add_zero] using hu₀_addr.symm
  have hξω : ξ = ω := by
    refine (hμb' ▸ hξμ).antisymm (le_of_not_gt fun hlt => ?_)
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hlt
    have hlh2_self : lh2 R (nuVal R b' (m : O)) = nuVal R b' (m : O) := by
      cases m with
      | zero =>
          simpa only [Nat.cast_zero, nuVal_zero hR b'1 hb'A b'i] using
            lh2_nuVal_zero hR b'1 hb'A b'i
      | succ j =>
          simpa only [Nat.cast_succ] using
            lh2_nuVal_succ_eq_self hR b'1 hb'A b'i (hμb'.symm ▸ Ordinal.natCast_lt_omega0 j)
    have hlh2_spec := isLhK_two_lh2_of_mem_compI hR hb'A (hu₀_eq_nu ▸ hu₀_comp)
    rw [hlh2_self, ← hu₀_eq_nu] at hlh2_spec
    exact hu₀v'.not_ge (hlh2_spec.2 v' h2')
  subst hξω
  have hu₀_val : u₀ = b' * ω := by
    rw [hu₀_eq_nu, native_nu_omega_exact hR hb'A hEb' hμb', hkb']
  have hv'_val : v' = b' * (ω + 1) := by
    have hdvd_v' : b' ∣ v' := by
      rw [← hkb']
      have h2nu : R 2 (nuVal R b' ω) v' := hu₀_eq_nu ▸ h2'
      exact ((rowTwo_nuVal_iff_mem_bar_dvd hR b'1 hb'A b'i hμb'.ge).1 h2nu).2
    obtain ⟨m, hm⟩ := hdvd_v'
    have hm_gt : ω < m := by
      rw [hu₀_val, hm] at hu₀v'
      exact (Ordinal.isNormal_mul_right b'1.pos).strictMono.lt_iff_lt.1 hu₀v'
    have hm_lt : m < ω + 2 := by
      have hlt := hv'_le_lhb'.trans_lt hlhb'_lt_next
      rw [hm] at hlt
      exact (Ordinal.isNormal_mul_right b'1.pos).strictMono.lt_iff_lt.1 hlt
    have hm_eq : m = ω + 1 :=
      le_antisymm
        (Order.lt_add_one_iff.1 (by simpa only [add_assoc, show (1 : O) + 1 = 2 by norm_num] using hm_lt))
        (Order.add_one_le_of_lt hm_gt)
    rw [hm, hm_eq]
  -- Immediate contradiction: `b' * (ω + 1) = v' < w' ≤ lhVal b' = b' * (ω + 1)`!
  exact (hv'_val ▸ hv'w').not_ge (hlhb'_eq ▸ hw'_le_lhb')

private theorem veblenShift_one_add_omega {b : O} (hfix : ε_ b = b) :
    veblenShift 1 (b + ω) = b + ω := by
  unfold veblenShift
  rw [if_neg]
  rintro ⟨β, hβfix, k, hk⟩
  have hlim : IsSuccLimit (b + ω) := isSuccLimit_add_local b isSuccLimit_omega0
  cases k with
  | zero =>
      rw [Nat.cast_zero, add_zero] at hk
      have hb_gt_ω : (ω : O) < b := by
        have hEb : IsEps b := hfix ▸ eps_isEps_local b
        exact (omega0_le_of_opow_self hEb).lt_of_ne fun heq => by
          have h1 : (ω : O) ^ (ω : O) = ω := by rw [← heq] at hEb; exact hEb
          have h2 : (ω : O) < (ω : O) ^ (ω : O) := by
            simpa only [opow_one] using (Ordinal.isNormal_opow one_lt_omega0).strictMono one_lt_omega0
          exact h2.ne h1.symm
      have hEbβ : IsEps β := (veblen_zero_apply _).symm.trans (by
        rw [← hβfix]; exact veblen_veblen_of_lt zero_lt_one β)
      have hP : IsPrincipal (· + ·) β := principal_of_eps hEbβ
      have h1 : b < β := hk ▸ lt_add_of_pos_right b omega0_pos
      have h2 : (ω : O) < β := hb_gt_ω.trans h1
      exact (hP h1 h2).ne hk
  | succ m =>
      rw [Nat.cast_succ, ← add_assoc] at hk
      have hlt : β + (m : O) < b + ω := hk ▸ lt_add_one (β + (m : O))
      exact (hlim.add_one_lt hlt).ne hk.symm

/-- **Unconditional 4-way equivalence at `e := ε_(φ(n + 1, 1) + ω)` for EVERY `n ≥ 1`**:
`muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1 ↔ ExactWall e ↔ Agreement R e`. -/
theorem veblen_one_plus_omega_four_way_equivalence {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    let b := veblen ((n + 1 : ℕ) : O) 1
    let e := ε_ (b + ω)
    (muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1) ∧
    (lhVal e = e * (ω + 1) + 1 ↔ ExactWall e) ∧
    (ExactWall e ↔ Agreement R e) := by
  intro b e
  have hbE : IsEps b := veblen_isEps_nat_local n 1
  have hbFix : ε_ b = b := by
    change veblen 1 (veblen ((n + 1 : ℕ) : O) 1) = veblen ((n + 1 : ℕ) : O) 1
    exact veblen_veblen_of_lt (by exact_mod_cast (show 1 < n + 1 by omega)) 1
  have hbΓ : b < Γ₀ := veblen_one_lt_gamma0 n
  have hbBHO : b < towerID 1 := veblen_one_lt_towerID_one n
  have heΓ : e < Γ₀ :=
    veblen_lt_gamma0_of_lt (one_lt_omega0.trans omega0_lt_gamma0_local)
      (gamma0_add_lt hbΓ omega0_lt_gamma0_local)
  have heBHO : e < towerID 1 := heΓ.trans gamma0_lt_towerID_one_local
  have heE : IsEps e := eps_isEps_local (b + ω)
  have he_eq : e = postEps b ω := eps_fixed_add_omega_eq_postEps hbFix
  -- Exact repaired-Wilken wall: `(trackingPair [] e).total = e * (ω + 1) + 1`
  have hsh : veblenShift 1 (b + ω) = b + ω := veblenShift_one_add_omega hbFix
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
    -- Show `b + ω < supBelow stdΩ (stdΩ 1 * 1) (b + ω)`: `b < b + ω` and `b + ω < ε_(b + 1)`
    have hlt1 : b < b + ω := lt_add_of_pos_right b omega0_pos
    have hE1 : IsEps (ε_ (b + 1)) := eps_isEps_local (b + 1)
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
    -- `ε_(b + 1) = thetaLim stdΩ 0 (stdΩ 1 * 1 + b)`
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
      have h := (below_phi_two_one_unconditional hR 0 (one_lt_of_eps phi21_isEps).pos).2
      unfold ExactWall at h; rw [← h, lhVal_zero]
    have h1 : (trackingPair [] (1 : O)).total = 1 := by
      have h := (below_phi_two_one_unconditional hR 1 (one_lt_of_eps phi21_isEps)).2
      unfold ExactWall at h
      have hlh1 : lhVal (1 : O) = 1 := by
        simpa only [zero_add, lhVal_zero] using
          lhVal_succ_eq hR (j := 0) (by simpa using (one_lt_of_eps phi21_isEps).trans phi21_lt_answer)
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

/-- Concrete specialization at the new all-ordinals frontier `ε_(φ(2, 1) + ω)`. -/
theorem phi_two_one_plus_omega_four_way_equivalence {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := ε_ (phi21 + ω)
    (muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1) ∧
    (lhVal e = e * (ω + 1) + 1 ↔ ExactWall e) ∧
    (ExactWall e ↔ Agreement R e) := by
  have h := veblen_one_plus_omega_four_way_equivalence hR 1 le_rfl
  dsimp only at h
  have h2 : ((1 + 1 : ℕ) : O) = 2 := by norm_num
  simpa only [phi21, h2] using h

/-! ### Section 4: Sharpened Cutoffs Lifted to `ε_(φ(2, 1) + ω)` -/

/-- Unconditional full 5-way `Agreement R` on every `postBranch δ i < second` (`i < postBranch δ i`)
whose residuals `logend δ` and `logend i` lie below `ε_(φ(2, 1) + ω)`. -/
theorem postBranch_agreement_of_residuals_below_phi_two_one_omega {R : Rows}
    (hR : presents (· ≤ 2) false R)
    {δ i : O} (B : postBranch δ i < second) (I : i < postBranch δ i)
    (hδ : logend δ < ε_ (phi21 + ω)) (hi : logend i < ε_ (phi21 + ω)) :
    Agreement R (postBranch δ i) :=
  interior_of_residuals hR B I
    (exactWall_and_kappa_below_eps_phi_two_one_plus_omega hR _ hδ).2
    (exactWall_and_kappa_below_eps_phi_two_one_plus_omega hR _ hi).2

/-- Unconditional full 5-way `Agreement R` at every transfinite post-diagonal landmark
`postTransfiniteLandmark δ = φ(ω + 1, δ, 0)` with `δ < second` and `logend δ < ε_(φ(2, 1) + ω)`. -/
theorem postTransfiniteLandmark_agreement_of_logend_below_phi_two_one_omega {R : Rows}
    (hR : presents (· ≤ 2) false R)
    {δ : O} (D : δ < second) (hδ : logend δ < ε_ (phi21 + ω)) :
    Agreement R (postTransfiniteLandmark δ) := by
  rw [postTransfiniteLandmark, ← post_eq_V]
  have B : postBranch δ 0 < second := WilkenLocation.landmark_lt D
  have h0 : (0 : O) < postBranch δ 0 := (one_lt_of_eps (WilkenLocation.post_eps δ 0)).pos
  have hlog0 : logend (0 : O) < ε_ (phi21 + ω) := by
    rw [show logend (0 : O) = 0 by simp [logend]]
    exact (one_lt_of_eps (eps_isEps_local (phi21 + ω))).pos
  exact postBranch_agreement_of_residuals_below_phi_two_one_omega hR B h0 hδ hlog0

/-- **Sharpened `through_second` Reduction:**
`(∀ a ≤ second, ExactWall a)` holds if and only if `ExactWall a` holds for every **non-weak limit
epsilon** `a` in `[ε_(φ(2, 1) + ω), second)`. -/
theorem through_second_iff_nonweak_limit_eps_ge_phi_two_one_omega {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    (∀ a ≤ second, ExactWall a) ↔
      ∀ a < second, ¬ WeakCycle R a → IsEps a → (∀ b < a, nextEps b ≠ a) →
        ε_ (phi21 + ω) ≤ a → ExactWall a := by
  rw [through_second_iff_nonweak_limit_eps hR]
  refine ⟨fun H a ha hnw heps hlim hge => H a ha heps hnw ?_ hlim,
    fun H a ha heps hnw _ hlim => ?_⟩
  · have hlt : veblen 1 0 < a := by
      have h0 : (0 : O) < phi21 + ω := (one_lt_of_eps phi21_isEps).pos.trans_le le_self_add
      have h1 : veblen 1 0 < ε_ (phi21 + ω) := by
        rw [HeightThetaGammaZero.veblen_one_eq_epsilon]
        exact veblen_right_strictMono 1 h0
      exact h1.trans_le hge
    exact hlt.ne'
  · rcases lt_or_ge a (ε_ (phi21 + ω)) with hlt | hge
    · exact (exactWall_and_kappa_below_eps_phi_two_one_plus_omega hR a hlt).2
    · exact H a ha hnw heps hlim hge

/-- **Sharpened post-landmark first-band `logend` discharge (lifted from `η < φ(2, 0)` to
`η < ε_(φ(2, 1) + ω)`)**: for any landmark `b < towerID 1` (`IsEps b`, `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`,
covering `Γ₀`, `SVO`, `LVO`) and any `η < ε_(φ(2, 1) + ω)` with `η < postPhiTwo b`,
the band-`μ` hypothesis `∀ ξ ≤ η, muVal R (postEps b ξ) = ω` alone implies both
`ExactWall (postEps b η)` and `Agreement R (postEps b η)`. -/
theorem postBand_below_eps_phi_two_one_omega_agreement {R : Rows}
    (hR : presents (· ≤ 2) false R)
    {b η : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b)
    (hη_lt : η < ε_ (phi21 + ω)) (hηφ : η < postPhiTwo b)
    (hμ : ∀ ξ ≤ η, muVal R (postEps b ξ) = ω) :
    ExactWall (postEps b η) ∧ Agreement R (postEps b η) := by
  have hlog : logend η < ε_ (phi21 + ω) := (logend_le_self η).trans_lt hη_lt
  have hWlog : ExactWall (logend η) :=
    (exactWall_and_kappa_below_eps_phi_two_one_plus_omega hR (logend η) hlog).2
  have hRed := postBand_exactWall_iff_logend hR hbE hbBHO hbArg hηφ hμ
  exact ⟨hRed.1.2 hWlog, hRed.2.2 hWlog⟩

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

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

end R1CalculatorChecks

#print axioms veblen_one_gapMuBound
#print axioms veblen_one_full_agreement
#print axioms phi_two_one_full_agreement
#print axioms veblen_one_nextEps_orbit_agreement
#print axioms eps_fixed_add_omega_eq_postEps
#print axioms eps_phi_two_one_add_nat_eq_nextEps
#print axioms exactWall_and_kappa_below_eps_phi_two_one_plus_omega
#print axioms postEps_omega_native_wall_of_mu_omega
#print axioms veblen_one_plus_omega_four_way_equivalence
#print axioms phi_two_one_plus_omega_four_way_equivalence
#print axioms postBranch_agreement_of_residuals_below_phi_two_one_omega
#print axioms postTransfiniteLandmark_agreement_of_logend_below_phi_two_one_omega
#print axioms through_second_iff_nonweak_limit_eps_ge_phi_two_one_omega
#print axioms postBand_below_eps_phi_two_one_omega_agreement
#print axioms r1calc_small_nat_walls
#print axioms r1calc_omega_wall
#print axioms r1calc_omega_sq_wall
#print axioms r1calc_omega_cube_wall

end
end LogicUnity.CrossRepo.WilkenBridgePhiOneExactWalls
