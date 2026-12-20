import LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls
import LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand
import LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls
import LogicUnity.CrossRepo.WilkenBridgeBinaryVeblenWalls
import LogicUnity.CrossRepo.DotWilkenHeightGammaNativeMu
import LogicUnity.CrossRepo.DotWilkenBridgeVeblenAnchors
import LogicUnity.CrossRepo.WilkenLocationAgreement
import R1Calculator

/-!
# WILKEN-BRIDGE: Post-Landmark First-Band Native Terminal Wall Recursion,
Unconditional `Γ₀` & `nextEps`-Orbit Agreement, and Sharp First-Limit Equivalence

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`) in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

## Main Results

1. **Unconditional `Γ₀` Full 5-Way Agreement & `nextEps`-Orbit Agreement (`Section 1`):**
   - `gamma0_full_agreement`: unconditional 5-way native / repaired-Wilken agreement
     (`κ`, `μ`, full `ν`, `ExactWall Γ₀`, `WilkenLocation.Agreement R Γ₀`) at `Γ₀`.
   - `nextEps_iter_agreement_below_BHO`: for every `b < towerID 1` and every `k : ℕ`,
     unconditional 5-way agreement and `ExactWall` at `postEps b k = nextEps^[k + 1] b`.
   - `gamma0_nextEps_orbit_agreement`, `phi_omega_nextEps_orbit_agreement`,
     `second_nextEps_orbit_agreement`: unconditional `Agreement R (nextEps^[k] b)` for all `k : ℕ`
     at `b = Γ₀`, `b = φ(ω, 0)`, and `b = second = φ(ω + 2, 0, 0)`.

2. **Post-Landmark First-Band Native Terminal Wall Lower Bound (`Section 2`):**
   - `postBand_native_wall_lower_of_dvd` & `postBand_native_wall_lower`: for any epsilon landmark
     `b < towerID 1` with `stdΩ 1 * 2 + b ≤ arg0 stdΩ b` (covering `Γ₀`, `SVO`, `LVO`) and any
     `η < postPhiTwo b`, assuming `∀ ξ ≤ η, muVal R (postEps b ξ) = ω`,
     `postEps b η * (ω + 1) + lhVal (logend η) ≤ lhVal (postEps b η)`.

3. **Exact Post-Landmark First-Band Native Terminal Wall Recursion (`Section 3`):**
   - `postBand_native_wall_exact`: under the same band-`μ` hypothesis
     `∀ ξ ≤ η, muVal R (postEps b ξ) = ω`,
     `lhVal (postEps b η) = postEps b η * (ω + 1) + lhVal (logend η)` and
     `lh2 R (nuVal R (postEps b η) (muVal R (postEps b η))) = postEps b η * (ω + 1)`.
   - The key pre-anchor seed `Y_pre` for `lhVal p₀` (`p₀ := if η₀ = 0 then b else postEps b η₀`)
     eliminates ALL `b' ≤ p₀` (including `b' ≤ b`, where `muVal R b'` can exceed `ω`) directly via
     `lhVal p₀ < v' ≤ lhVal b'` before decomposing `u₀` inside `blockJBar R b' ξ`.

4. **Repaired-Wilken Reduction & Unconditional First-Limit 4-Way Equivalence (`Section 4`):**
   - `postBand_exactWall_iff_logend`: under `∀ ξ ≤ η, muVal R (postEps b ξ) = ω`,
     `ExactWall (postEps b η) ↔ ExactWall (logend η)` and
     `Agreement R (postEps b η) ↔ ExactWall (logend η)`.
   - `postBand_below_phi_two_agreement`: for any `η < φ(2, 0)` (with `η < postPhiTwo b`),
     `(∀ ξ ≤ η, muVal R (postEps b ξ) = ω) → ExactWall (postEps b η) ∧ Agreement R (postEps b η)`
     (using `below_phi_two_unconditional` to discharge `ExactWall (logend η)` unconditionally).
   - `postBand_omega_exactWall_iff_mu_omega`: **unconditionally** (zero band hypothesis!) at the
     first limit epsilon `e_ω := postEps b ω` above any such `b < towerID 1`:
     `muVal R e_ω = ω ↔ lhVal e_ω = e_ω * (ω + 1) + 1 ↔ ExactWall e_ω ↔ Agreement R e_ω`,
     instantiated explicitly at `Γ₀`, `SVO`, and `LVO`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`) (`Section 5`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls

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
open RnQ2DirectUpper (unit)
open DotWilkenBridgeFirstBandTails (first_veblen_lt_gamma opow_dvd_opow_of_le cofinal_opow_dvd)
open DotWilkenBridgeOmegaTerminal (finite_native_nu_at_mu_omega native_nu_omega_exact
  terminal_wall_omega_bounds)
open DotWilkenBridgeOmegaCopy (omegaTail omega_tail_succ_of_cofinal_copy)
open DotWilkenBridgeBlockFold
open DotWilkenBridgeCellFold
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower address_grid_dvd positive_residue_rows)
open DotWilkenBridgeNativePairFold (non_initial_row1_same_address_cell)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeFullCommonNu (native_repaired_nu_entire_common_domain)
open DotWilkenBridgeLimitVeblenUpper (limitForkBase)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeBHODonorFanTower (below_BHO_epsilon_bridge)
open WilkenBridgePostFixedVeblenBand (postEps postPhiTwo postEps_zero postEps_add_one
  postEps_limit postEps_strictMono postEps_isEps lt_postEps postEps_nat
  exists_postEps_eq_of_eps_gt postPhiTwo_spec postPhiTwo_lt_towerID_succ
  thetaLim_postFirstBand thetaLim_postBand_lt_postPhiTwo lt_postEps_of_lt_postPhiTwo
  muBase_postFirstBand gamma0_postBand_hyp svo_postBand_hyp lvo_postBand_hyp)
open WilkenBridgeGlobalSuccAndPostBHOBand (postFirstBand_repaired_wall_exact
  global_nextEps_four_way_equivalence)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd logend_lt_of_between_lastSplit
  logend_lt_of_lt_opow lhVal_succ_eq below_phi_two_unconditional)
open WilkenBridgeGamma0SvoWalls (gamma0_repaired_global_wall_exact)
open WilkenBridgeRelativeGammaZero (relGammaZero relGammaZero_one_eq_gamma0)
open WilkenBridgeRelativeSvoAndLvo (relSVO relLVO relSVO_base_one_eq)
open WilkenLocation (ExactWall Agreement second second_agreement)
open RnSigmaExactUnconditional (omega_mul_lim)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 0: Basic helpers -/

private theorem gamma0_lt_towerID_one : (Γ₀ : O) < towerID 1 := by
  rw [← relGammaZero_one_eq_gamma0]
  exact gamma0_postBand_hyp.2.1

private theorem one_add_one_eq_two : (1 : O) + 1 = 2 := by norm_num

private theorem postEps_lt_postPhiTwo {b η : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b) :
    postEps b η < postPhiTwo b := by
  rw [← thetaLim_postFirstBand hbE hbW hbArg hη]
  exact thetaLim_postBand_lt_postPhiTwo hbW hη

private theorem postEps_lt_towerID_one {b η : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbW : b < oneInf stdΩ) (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b) :
    postEps b η < towerID 1 :=
  (postEps_lt_postPhiTwo hbE hbW hbArg hη).trans (postPhiTwo_lt_towerID_succ (n := 0) hbBHO)

private theorem nextEps_lt_towerID_one {x : O} (hx : x < towerID 1) :
    nextEps x < towerID 1 := by
  have hxW : x < oneInf stdΩ := hx.trans (towerID_lt_W 1)
  exact (postPhiTwo_spec hxW).2.2.1.trans (postPhiTwo_lt_towerID_succ (n := 0) hx)

private theorem nextEps_iter_lt_towerID_one {b : O} (hb : b < towerID 1) :
    ∀ k : ℕ, nextEps^[k] b < towerID 1
  | 0 => hb
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact nextEps_lt_towerID_one (nextEps_iter_lt_towerID_one hb k)

/-! ### Section 1: Unconditional `Γ₀` Full 5-Way Agreement & `nextEps`-Orbit Agreement -/

/-- **Unconditional full 5-way native / repaired-Wilken agreement at `Γ₀`** in pure `R₂`:
exact agreement on `κ`, `μ`, full `ν`, `ExactWall Γ₀`, and `WilkenLocation.Agreement R Γ₀`. -/
theorem gamma0_full_agreement {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R (Γ₀ : O) = fixedOps.kappa [] (Γ₀ : O) ∧
    muVal R (Γ₀ : O) = muBase 1 (Γ₀ : O) ∧
    (∀ j ≤ muVal R (Γ₀ : O), nuVal R (Γ₀ : O) j = fixedOps.nu [(Γ₀ : O)] j) ∧
    ExactWall (Γ₀ : O) ∧
    Agreement R (Γ₀ : O) := by
  have hE : IsEps (Γ₀ : O) := RnGammaZero.omega0_opow_gamma0
  have hBHO : (Γ₀ : O) < towerID 1 := gamma0_lt_towerID_one
  obtain ⟨_, haA, hK, hKF, _, _, hNu, _⟩ := below_BHO_epsilon_bridge hR hBHO hE
  have hSelf : (Γ₀ : O) < muVal R (Γ₀ : O) :=
    DotWilkenBridgeVeblenLower.self_exceeding_mu_at_every_gamma hR
      RnGammaZero.gamma0_lt_canonicalAnswer HeightThetaGammaZero.isSuccLimit_gamma0_local.bot_lt
      (veblen_gamma_zero 0)
  obtain ⟨hLh, hMuNat⟩ := native_Gamma_wall_and_mu_of_self_exceeding hR hSelf
  have hMuEq : muVal R (Γ₀ : O) = muBase 1 (Γ₀ : O) := by
    rw [hMuNat, Wilken2021.muBase, Wilken2021.baseΩ_one, DotWilkenHeightGammaMu.gamma0_wilken_mu]
  have hNuAll : ∀ j ≤ muVal R (Γ₀ : O), nuVal R (Γ₀ : O) j = fixedOps.nu [(Γ₀ : O)] j := by
    intro j hj
    exact hNu j (hMuEq ▸ hj)
  have hWall : ExactWall (Γ₀ : O) := by
    unfold ExactWall
    rw [hLh, gamma0_repaired_global_wall_exact.2]
    have hsq : (Γ₀ : O) ^ (2 : O) = (Γ₀ : O) * Γ₀ := by
      rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
    rw [hsq]
  have hKeq : kappaVal R (Γ₀ : O) = fixedOps.kappa [] (Γ₀ : O) := hK.trans hKF.symm
  exact ⟨hKeq, hMuEq, hNuAll, hWall, ⟨hKeq, hMuEq, hNuAll, hWall⟩⟩

/-- **Unconditional 5-way agreement at every finite `nextEps`-iterate strictly below `BHO`**:
for any `b < towerID 1` and any `k : ℕ`, letting `e := postEps b k = nextEps^[k + 1] b`,
we have unconditional exact agreement on `κ`, `μ = ω`, full `ν`, `lhVal e = e * (ω + 1)`,
`ExactWall e`, and `Agreement R e`. -/
theorem nextEps_iter_agreement_below_BHO {R : Rows} (hR : presents (· ≤ 2) false R)
    {b : O} (hb : b < towerID 1) (k : ℕ) :
    let e := postEps b k
    e < towerID 1 ∧
    kappaVal R e = fixedOps.kappa [] e ∧
    kappaVal R e = e ∧
    muVal R e = ω ∧
    muVal R e = muBase 1 e ∧
    (∀ j ≤ ω, nuVal R e j = fixedOps.nu [e] j) ∧
    lhVal e = e * (ω + 1) ∧
    ExactWall e ∧
    Agreement R e := by
  intro e
  have he_eq : e = nextEps (nextEps^[k] b) := by
    change postEps b (k : O) = nextEps (nextEps^[k] b)
    rw [postEps_nat, Function.iterate_succ_apply']
  have hprev : nextEps^[k] b < towerID 1 := nextEps_iter_lt_towerID_one hb k
  have he_BHO : e < towerID 1 := he_eq ▸ nextEps_lt_towerID_one hprev
  have heE : IsEps e := postEps_isEps b k
  obtain ⟨_, _, hK, hKF, _, _, _, _⟩ := below_BHO_epsilon_bridge hR he_BHO heE
  have hKeq : kappaVal R e = fixedOps.kappa [] e := hK.trans hKF.symm
  have hprevW : nextEps^[k] b < oneInf stdΩ :=
    hprev.trans (towerID_lt_W 1)
  have hG := global_nextEps_four_way_equivalence hR hprevW
  rw [← he_eq] at hG
  obtain ⟨hMuNat, hMuBase, hLhNat, _, _, hNuIff, hWallIff, _, _, _⟩ := hG
  have hNuAll : ∀ j ≤ ω, nuVal R e j = fixedOps.nu [e] j := hNuIff.1 hKeq
  have hWall : ExactWall e := hWallIff.1 hKeq
  have hLhEq : lhVal e = e * (ω + 1) := by rw [hLhNat, hK]
  have hMuEq : muVal R e = muBase 1 e := hMuNat.trans hMuBase.symm
  have hAgree : Agreement R e := ⟨hKeq, hMuEq, fun j hj => hNuAll j (hMuNat ▸ hj), hWall⟩
  exact ⟨he_BHO, hKeq, hK, hMuNat, hMuEq, hNuAll, hLhEq, hWall, hAgree⟩

/-- **Unconditional `Agreement R` on the entire `nextEps`-orbit of `Γ₀`**. -/
theorem gamma0_nextEps_orbit_agreement {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    Agreement R (nextEps^[k] (Γ₀ : O)) := by
  cases k with
  | zero => exact (gamma0_full_agreement hR).2.2.2.2
  | succ m =>
      rw [← postEps_nat]
      exact (nextEps_iter_agreement_below_BHO hR gamma0_lt_towerID_one m).2.2.2.2.2.2.2.2

/-- **Unconditional `Agreement R` on the entire `nextEps`-orbit of `φ(ω, 0)`**. -/
theorem phi_omega_nextEps_orbit_agreement {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    Agreement R (nextEps^[k] limitForkBase) := by
  have hBHO : limitForkBase < towerID 1 :=
    (HeightThetaGammaZero.veblen_lt_gamma0_of_lt HeightThetaGammaZero.omega0_lt_gamma0_local
      HeightThetaGammaZero.isSuccLimit_gamma0_local.bot_lt).trans gamma0_lt_towerID_one
  cases k with
  | zero =>
      have hFull := WilkenBridgeBinaryVeblenWalls.omega_veblen_full_repaired_comparison hR
      obtain ⟨hK, hM, hN, hW, _⟩ := hFull
      exact ⟨hK, hM, hN, hW⟩
  | succ m =>
      rw [← postEps_nat]
      exact (nextEps_iter_agreement_below_BHO hR hBHO m).2.2.2.2.2.2.2.2

/-- **Unconditional `Agreement R` on the entire `nextEps`-orbit of `second = φ(ω + 2, 0, 0)`**. -/
theorem second_nextEps_orbit_agreement {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    Agreement R (nextEps^[k] second) := by
  have hBHO : second < towerID 1 :=
    WilkenLocation.second_bound.trans_eq HeightChainUpper.host
  cases k with
  | zero => exact second_agreement hR
  | succ m =>
      rw [← postEps_nat]
      exact (nextEps_iter_agreement_below_BHO hR hBHO m).2.2.2.2.2.2.2.2

/-! ### Section 2: Post-Landmark First-Band Native Terminal Wall Lower Bound -/

/-- **Uniform post-landmark first-band native terminal wall lower bound by `ω ^ j ∣ η`**:
for any epsilon landmark `b < towerID 1` with `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`,
any `η < postPhiTwo b` with `0 < η`, and any `j < postPhiTwo b` with `(ω : O) ^ j ∣ η`,
assuming `∀ ξ ≤ η, muVal R (postEps b ξ) = ω`, we have
`omegaTail R (postEps b η) (lhVal j) ≤ lhVal (postEps b η)`. -/
theorem postBand_native_wall_lower_of_dvd {R : Rows} (hR : presents (· ≤ 2) false R)
    {b : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) :
    ∀ j < postPhiTwo b, ∀ η : O, 0 < η → η < postPhiTwo b → (ω : O) ^ j ∣ η →
      (∀ ξ ≤ η, muVal R (postEps b ξ) = ω) →
      omegaTail R (postEps b η) (lhVal j) ≤ lhVal (postEps b η) := by
  have hbW : b < oneInf stdΩ := hbBHO.trans (towerID_lt_W 1)
  intro j
  refine Ordinal.limitRecOn j ?_ ?_ ?_
  · -- Base `j = 0`: `lhVal 0 = 0`, `omegaTail = a * (ω + 1)`
    intro _ η _ hη _ hμ
    have heBHO := postEps_lt_towerID_one hbE hbBHO hbW hbArg hη
    have heE := postEps_isEps b η
    have haA := (below_BHO_epsilon_bridge hR heBHO heE).2.1
    simpa only [omegaTail, lhVal_zero, add_zero] using
      (terminal_wall_omega_bounds hR haA heE (hμ η le_rfl)).1
  · -- Successor `j + 1`: `cofinal_opow_dvd` + `omega_tail_succ_of_cofinal_copy`
    intro j ih hj1 η hηp hη hdvd hμ
    have hju : j < postPhiTwo b := (lt_add_one j).trans hj1
    have heBHO := postEps_lt_towerID_one hbE hbBHO hbW hbArg hη
    have heE := postEps_isEps b η
    obtain ⟨_, haA, hka, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR heBHO heE
    have hμa : muVal R (postEps b η) = ω := hμ η le_rfl
    have hj_lt_a : j < postEps b η := by
      have hle : j ≤ η := by
        have h1 : (ω : O) ^ (j + 1) ≤ η := Ordinal.le_of_dvd hηp.ne' hdvd
        exact (Ordinal.right_le_opow j one_lt_omega0).trans
          ((opow_le_opow_right omega0_pos (lt_add_one j).le).trans h1)
      exact hle.trans_lt (lt_postEps_of_lt_postPhiTwo hbE hbW hbArg hη)
    have hA_j : j < A := hj_lt_a.trans haA
    have hA_j1 : j + 1 < A := by
      have hle : j + 1 ≤ η :=
        (Ordinal.right_le_opow (j + 1) one_lt_omega0).trans (Ordinal.le_of_dvd hηp.ne' hdvd)
      exact (hle.trans_lt (lt_postEps_of_lt_postPhiTwo hbE hbW hbArg hη)).trans haA
    have hlhj_lt_a : lhVal j < postEps b η :=
      (lhVal_lt_kappaVal_of_lt hR hj_lt_a haA).trans_eq hka
    have hreach : omegaTail R (postEps b η) (lhVal j) ≤ lhVal (postEps b η) :=
      ih hju η hηp hη (dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd) hμ
    have hη_lim : IsSuccLimit η := by
      have hω_dvd : (ω : O) ∣ η := by
        have h1 : (1 : O) ≤ j + 1 := Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j))
        simpa only [opow_one] using dvd_trans (opow_dvd_opow_of_le h1) hdvd
      obtain ⟨q, hq⟩ := hω_dvd
      have hqp : 0 < q := pos_iff_ne_zero.2 fun hz => by rw [hz, mul_zero] at hq; exact hηp.ne' hq
      rw [hq]
      exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hqp
    have hcof : ∀ t < postEps b η, ∃ β, t < β ∧ β < postEps b η ∧ (ω : O) ^ β = β ∧
        muVal R β = ω ∧ omegaTail R β (lhVal j) ≤ lhVal β := by
      intro t ht
      rw [postEps_limit b hη_lim] at ht
      obtain ⟨⟨δ, hδη⟩, htδ⟩ := Ordinal.lt_iSup_iff.1 ht
      obtain ⟨ξ, hδξ, hξη, hξdvd⟩ := cofinal_opow_dvd hηp hdvd δ hδη
      have hξp : 0 < ξ := zero_le.trans_lt hδξ
      have hξ_lt_φ : ξ < postPhiTwo b := hξη.trans hη
      refine ⟨postEps b ξ, htδ.trans (postEps_strictMono b hδξ), postEps_strictMono b hξη,
        postEps_isEps b ξ, hμ ξ hξη.le,
        ih hju ξ hξp hξ_lt_φ hξdvd (fun ζ hζ => hμ ζ (hζ.trans hξη.le))⟩
    have hbc : omegaTail R (postEps b η) (lhVal j) + 1 < coreBound :=
      HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt
        (hreach.trans_lt (lhVal_lt_coreBound haA))
    have hR1 : R 1 (kappaVal R (postEps b η)) (omegaTail R (postEps b η) (lhVal j) + 1) :=
      omega_tail_succ_of_cofinal_copy hR haA heE hμa (hka.symm ▸ hlhj_lt_a) hreach hcof hbc
    have hle : omegaTail R (postEps b η) (lhVal j) + 1 ≤ lhVal (postEps b η) :=
      (kappaVal_spec hR haA).2.1.2 hR1
    rw [lhVal_succ_eq hR hA_j1]
    simpa only [omegaTail, add_assoc] using hle
  · -- Limit `j`: reach `kappaVal R j` by supremum, then lift via `smallInterval_recurrence`
    intro j hjlim ih hju η hηp hη hdvd hμ
    have heBHO := postEps_lt_towerID_one hbE hbBHO hbW hbArg hη
    have heE := postEps_isEps b η
    obtain ⟨_, haA, hka, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR heBHO heE
    have hμa : muVal R (postEps b η) = ω := hμ η le_rfl
    obtain ⟨a1, ai⟩ := admissible_epsilon heE
    have hj_lt_a : j < postEps b η := by
      have hle : j ≤ η :=
        (Ordinal.right_le_opow j one_lt_omega0).trans (Ordinal.le_of_dvd hηp.ne' hdvd)
      exact hle.trans_lt (lt_postEps_of_lt_postPhiTwo hbE hbW hbArg hη)
    have jA : j < A := hj_lt_a.trans haA
    have hreach_k : omegaTail R (postEps b η) (kappaVal R j) ≤ lhVal (postEps b η) := by
      by_contra! hlt
      have hbase_le : kappaVal R (postEps b η) * (ω + 1) ≤ lhVal (postEps b η) :=
        (terminal_wall_omega_bounds hR haA heE hμa).1
      let y := lhVal (postEps b η) - kappaVal R (postEps b η) * (ω + 1)
      have hxy : kappaVal R (postEps b η) * (ω + 1) + y = lhVal (postEps b η) :=
        Ordinal.add_sub_cancel_of_le hbase_le
      have hy_lt : y < kappaVal R j := by
        change kappaVal R (postEps b η) * (ω + 1) + kappaVal R j > lhVal (postEps b η) at hlt
        exact (add_lt_add_iff_left _).1 (hxy.trans_lt hlt)
      have ht : kIndex y < j := (lt_kappaVal_iff_kIndex_lt hR jA).1 hy_lt
      have ht1 : kIndex y + 1 < j := hjlim.add_one_lt ht
      have hmem := (kIndex_eq_iff_mem_compI hR (ht.trans jA)).1 rfl
      have hy_lt_succ : y < lhVal (kIndex y + 1) := by
        rw [lhVal_succ_eq hR (ht1.trans jA)]
        exact Order.lt_add_one_iff.2 hmem.2
      have htdvd : (ω : O) ^ (kIndex y + 1) ∣ η := dvd_trans (opow_dvd_opow_of_le ht1.le) hdvd
      have hstep := ih (kIndex y + 1) ht1 (ht1.trans hju) η hηp hη htdvd hμ
      have hcontra : lhVal (postEps b η) < lhVal (postEps b η) :=
        (hxy.symm ▸ (add_lt_add_iff_left _).2 hy_lt_succ).trans_le hstep
      exact lt_irrefl _ hcontra
    have hkj_pos : 0 < kappaVal R j := hjlim.pos.trans_le (le_kappaVal hR jA)
    have hkj_le_lhj : kappaVal R j ≤ lhVal j := kappaVal_le_lhVal hR jA
    have hlhj_le_ka : lhVal j ≤ kappaVal R (postEps b η) :=
      (lhVal_lt_kappaVal_of_lt hR hj_lt_a haA).le
    have hRj : R 1 (kappaVal R j) (lhVal j) := (kappaVal_spec hR jA).2.1.1
    have hRlift : R 1 (omegaTail R (postEps b η) (kappaVal R j))
        (omegaTail R (postEps b η) (lhVal j)) :=
      (smallInterval_recurrence hR a1 haA ai (ω + 1) (kappaVal R j) (lhVal j)
        hkj_pos hkj_le_lhj hlhj_le_ka).1.2 hRj
    have hka_le_w : kappaVal R (postEps b η) ≤ omegaTail R (postEps b η) (kappaVal R j) :=
      (Ordinal.le_mul_left _ (omega0_pos.trans (lt_add_one _))).trans le_self_add
    have hRbase : R 1 (kappaVal R (postEps b η)) (omegaTail R (postEps b η) (kappaVal R j)) :=
      (laws hR).between (kappaVal_spec hR haA).2.1.1 hka_le_w hreach_k
    exact (kappaVal_spec hR haA).2.1.2 ((laws hR).trans hRbase hRlift)

/-- **Uniform post-landmark first-band native terminal wall lower bound**:
for any `b < towerID 1` (`IsEps b`, `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`) and `η < postPhiTwo b`,
assuming `∀ ξ ≤ η, muVal R (postEps b ξ) = ω`,
`postEps b η * (ω + 1) + lhVal (logend η) ≤ lhVal (postEps b η)`. -/
theorem postBand_native_wall_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {b η : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b)
    (hμ : ∀ ξ ≤ η, muVal R (postEps b ξ) = ω) :
    postEps b η * (ω + 1) + lhVal (logend η) ≤ lhVal (postEps b η) := by
  have hbW : b < oneInf stdΩ := hbBHO.trans (towerID_lt_W 1)
  have heBHO := postEps_lt_towerID_one hbE hbBHO hbW hbArg hη
  have heE := postEps_isEps b η
  obtain ⟨_, haA, hka, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR heBHO heE
  by_cases h0 : η = 0
  · subst h0
    simpa only [logend, ite_true, lhVal_zero, add_zero, hka] using
      (terminal_wall_omega_bounds hR haA heE (hμ 0 le_rfl)).1
  · have hstep := postBand_native_wall_lower_of_dvd hR hbE hbBHO hbArg (logend η)
      ((logend_le_self η).trans_lt hη) η (pos_iff_ne_zero.2 h0) hη (opow_logend_dvd h0) hμ
    simpa only [omegaTail, hka] using hstep

/-! ### Section 3: Exact Post-Landmark First-Band Native Terminal Wall Recursion -/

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

private def HasPostBandSeed (R : Rows) (Y_pre Y_tail : Finset O) (u' : O) : Prop :=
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

private theorem hasPostBandSeed_shift_down_min1 {R : Rows} (hR : presents (· ≤ 2) false R)
    {Y_pre Y_tail : Finset O} {κ u' : O} (hMin : Min1 (R 1) κ)
    (hκu : κ < u') (hW : HasPostBandSeed R Y_pre Y_tail u') :
    HasPostBandSeed R Y_pre Y_tail (u' - κ) := by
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

private theorem no_dvd_in_cell {κ grid x : O} (hkp : 0 < κ) (hg : κ ∣ grid)
    (h1 : grid < x) (h2 : x < grid + κ) (hx : κ ∣ x) : False := by
  obtain ⟨q₁, rfl⟩ := hg
  obtain ⟨q₂, rfl⟩ := hx
  have hq1 : q₁ < q₂ := (Ordinal.isNormal_mul_right hkp).strictMono.lt_iff_lt.1 h1
  have hq2 : q₂ < q₁ + 1 := by
    rw [← mul_add_one] at h2
    exact (Ordinal.isNormal_mul_right hkp).strictMono.lt_iff_lt.1 h2
  exact hq2.not_ge (Order.add_one_le_of_lt hq1)

/-- **Exact post-landmark first-band native terminal wall recursion**:
for any epsilon landmark `b < towerID 1` with `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`
(covering `Γ₀`, `SVO`, `LVO`) and any `η < postPhiTwo b`, assuming
`∀ ξ ≤ η, muVal R (postEps b ξ) = ω`, we have:
`lhVal (postEps b η) = postEps b η * (ω + 1) + lhVal (logend η)`. -/
theorem postBand_native_wall_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    {b : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) :
    ∀ η < postPhiTwo b, (∀ ξ ≤ η, muVal R (postEps b ξ) = ω) →
      lhVal (postEps b η) = postEps b η * (ω + 1) + lhVal (logend η) := by
  have hbW : b < oneInf stdΩ := hbBHO.trans (towerID_lt_W 1)
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η ih =>
    intro hη hμ
    apply le_antisymm _ (postBand_native_wall_lower hR hbE hbBHO hbArg hη hμ)
    let a : O := postEps b η
    have haBHO : a < towerID 1 := postEps_lt_towerID_one hbE hbBHO hbW hbArg hη
    have haE : IsEps a := postEps_isEps b η
    obtain ⟨_, haA, hka, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR haBHO haE
    have hμa : muVal R a = ω := hμ η le_rfl
    obtain ⟨a1, ai⟩ := admissible_epsilon haE
    -- Case 1: `logend η = 0` (`η = 0` or successor `η = η_pre + 1`)
    by_cases hz0 : logend η = 0
    · rw [hz0, lhVal_zero, add_zero]
      rcases logend_eq_zero_iff.1 hz0 with rfl | h1
      · have h0 := nextEps_iter_agreement_below_BHO hR hbBHO 0
        simpa only [Nat.cast_zero] using h0.2.2.2.2.2.2.1.le
      · have hη0 : η ≠ 0 := by
          intro h
          rw [h, lastSplit, dif_neg (by
            rintro ⟨p, hp⟩
            exact hp.2.2.1 (le_antisymm (le_add_self.trans_eq hp.1.symm) zero_le))] at h1
          exact zero_ne_one h1
        have hsp := lastSplit_spec hη0
        let η_pre := (lastSplit η).1
        have hη_succ : η = η_pre + 1 := by
          change η = (lastSplit η).1 + 1
          rw [← h1]; exact hsp.1
        have ha_eq : a = nextEps (postEps b η_pre) := by
          change postEps b η = nextEps (postEps b η_pre)
          rw [hη_succ, postEps_add_one]
        have hpre_lt : η_pre < η := by rw [hη_succ]; exact lt_add_one η_pre
        have hpreBHO : postEps b η_pre < towerID 1 :=
          postEps_lt_towerID_one hbE hbBHO hbW hbArg (hpre_lt.trans hη)
        have hprevW : postEps b η_pre < oneInf stdΩ :=
          hpreBHO.trans (towerID_lt_W 1)
        have hG := global_nextEps_four_way_equivalence hR hprevW
        rw [← ha_eq] at hG
        exact (hG.2.2.1.trans (by rw [hka])).le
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
    let p₀ : O := if η₀ = 0 then b else postEps b η₀
    have hp₀_E : IsEps p₀ := by
      unfold p₀; split_ifs; exact hbE; exact postEps_isEps b η₀
    have hp₀_lt_a : p₀ < a := by
      unfold p₀
      split_ifs
      · exact lt_postEps b η
      · exact postEps_strictMono b hη₀_lt
    have hp₀_BHO : p₀ < towerID 1 := hp₀_lt_a.trans haBHO
    obtain ⟨_, hp₀A, hkp₀, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR hp₀_BHO hp₀_E
    have hlhp₀_lt_a : lhVal p₀ < a := (lhVal_lt_kappaVal_of_lt hR hp₀_lt_a haA).trans_eq hka
    let u : O := a * ω
    let v : O := a * (ω + 1)
    by_contra! hbad
    change v + lhVal z < lhVal a at hbad
    -- Build canonical positive seeds `Y_tail` for `lhVal z` and `Y_pre` for `lhVal p₀`
    have hz_lt_a : z < a := (logend_le_self η).trans_lt (lt_postEps_of_lt_postPhiTwo hbE hbW hbArg hη)
    have hA_z : z < A := hz_lt_a.trans haA
    obtain ⟨Y_tail, hY_tail_B, hY_tail_rank⟩ :=
      canonical_positive_seed_rank_le hR (lhVal_mem hA_z)
    obtain ⟨Y_pre, hY_pre_B, hY_pre_rank⟩ :=
      canonical_positive_seed_rank_le hR (lhVal_mem hp₀A)
    -- Embed `Y_pre` in `(u, v)` and `Y_tail` in `(v, lhVal a)` via `smallInterval_recurrence`
    have hu_eq_nu : nuVal R a ω = u := by
      rw [native_nu_omega_exact hR haA haE hμa, hka]
    have huv : u < v := by
      unfold u v
      exact (Ordinal.isNormal_mul_right a1.pos).strictMono (lt_add_one ω)
    have hv_le_lha : v ≤ lhVal a := by
      simpa only [hka] using (terminal_wall_omega_bounds hR haA haE hμa).1
    have hR2_uv : R 2 u v := by
      rw [← hu_eq_nu]
      refine (rowTwo_nuVal_iff_mem_bar_dvd hR a1 haA ai hμa.ge).2 ⟨?_, ?_⟩
      · rw [blockJBar, if_neg (by rw [hμa]; exact lt_irrefl _)]
        exact ⟨hu_eq_nu.symm ▸ huv.le, hv_le_lha⟩
      · rw [hka]; exact dvd_mul_right a (ω + 1)
    have hpre_map : SeedMap R Y_pre (fun q => u + q) := by
      refine ⟨fun x hx y hy hxy => (add_lt_add_iff_left u).2 hxy,
        fun x hx y hy hxy hr => ?_, fun x hx y hy hxy hr => ?_⟩
      · have h := (smallInterval_recurrence hR a1 haA ai ω x y (hY_pre_B x hx).1 hxy.le
          (((hY_pre_B y hy).2.trans_lt hlhp₀_lt_a).le.trans_eq hka.symm)).1.2 hr
        simpa only [hka] using h
      · have h := (smallInterval_recurrence hR a1 haA ai ω x y (hY_pre_B x hx).1 hxy.le
          (((hY_pre_B y hy).2.trans_lt hlhp₀_lt_a).le.trans_eq hka.symm)).2.2 hr
        simpa only [hka] using h
    have hpre_bounds (q : O) (hq : q ∈ Y_pre) : u < u + q ∧ u + q < v := by
      refine ⟨lt_add_of_pos_right u (hY_pre_B q hq).1, ?_⟩
      change a * ω + q < a * (ω + 1)
      rw [mul_add_one]
      exact (add_lt_add_iff_left _).2 ((hY_pre_B q hq).2.trans_lt hlhp₀_lt_a)
    have hlhz_lt_a : lhVal z < a := (lhVal_lt_kappaVal_of_lt hR hz_lt_a haA).trans_eq hka
    have htail_map : SeedMap R Y_tail (fun p => v + p) := by
      refine ⟨fun x hx y hy hxy => (add_lt_add_iff_left v).2 hxy,
        fun x hx y hy hxy hr => ?_, fun x hx y hy hxy hr => ?_⟩
      · have h := (smallInterval_recurrence hR a1 haA ai (ω + 1) x y (hY_tail_B x hx).1 hxy.le
          (((hY_tail_B y hy).2.trans_lt hlhz_lt_a).le.trans_eq hka.symm)).1.2 hr
        simpa only [hka] using h
      · have h := (smallInterval_recurrence hR a1 haA ai (ω + 1) x y (hY_tail_B x hx).1 hxy.le
          (((hY_tail_B y hy).2.trans_lt hlhz_lt_a).le.trans_eq hka.symm)).2.2 hr
        simpa only [hka] using h
    have htail_bounds (p : O) (hp : p ∈ Y_tail) : v < v + p ∧ v + p < lhVal a :=
      ⟨lt_add_of_pos_right v (hY_tail_B p hp).1,
       (add_le_add_right (hY_tail_B p hp).2 v).trans_lt hbad⟩
    -- Reflect the combined finite set `{u, v} ∪ (u + Y_pre) ∪ (v + Y_tail)` below `a`
    let Z : Finset O := ({u, v} : Finset O) ∪ (Y_pre.image (fun q => u + q)) ∪
      (Y_tail.image (fun p => v + p))
    have hZ_lt : ∀ x ∈ Z, x < lhVal a := by
      intro x hx
      rcases Finset.mem_union.1 hx with h1 | htail
      · rcases Finset.mem_union.1 h1 with huv_mem | hpre
        · rcases Finset.mem_insert.1 huv_mem with rfl | hv_mem
          · exact huv.trans ((le_self_add : v ≤ v + lhVal z).trans_lt hbad)
          · rw [Finset.mem_singleton.1 hv_mem]
            exact (le_self_add : v ≤ v + lhVal z).trans_lt hbad
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hpre
          exact (hpre_bounds q hq).2.trans ((le_self_add : v ≤ v + lhVal z).trans_lt hbad)
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 htail
        exact (htail_bounds p hp).2
    have hR1_a_lha : R 1 a (lhVal a) := by
      have h := (kappaVal_spec hR haA).2.1.1
      rwa [hka] at h
    obtain ⟨f, hF, hfb, _⟩ := covering_lt_of_rowOne hR hR1_a_lha hZ_lt
    have hu_Z : u ∈ Z := Finset.mem_union.2 (.inl (Finset.mem_union.2 (.inl (Finset.mem_insert_self u _))))
    have hv_Z : v ∈ Z := Finset.mem_union.2 (.inl (Finset.mem_union.2 (.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))))
    have hpre_Z (q : O) (hq : q ∈ Y_pre) : u + q ∈ Z :=
      Finset.mem_union.2 (.inl (Finset.mem_union.2 (.inr (Finset.mem_image.2 ⟨q, hq, rfl⟩))))
    have htail_Z (p : O) (hp : p ∈ Y_tail) : v + p ∈ Z :=
      Finset.mem_union.2 (.inr (Finset.mem_image.2 ⟨p, hp, rfl⟩))
    have hR1_u_tail (p : O) (hp : p ∈ Y_tail) : R 1 u (v + p) := by
      rw [← hu_eq_nu]
      refine bar_rowone hR a1 haA ai hμa.ge ?_
      rw [blockJBar, if_neg (by rw [hμa]; exact lt_irrefl _)]
      exact ⟨hu_eq_nu.symm ▸ (huv.trans (htail_bounds p hp).1).le, (htail_bounds p hp).2.le⟩
    -- Obtain a minimal witness `u₀ < a`
    have hEx : ∃ u' : O, HasPostBandSeed R Y_pre Y_tail u' := by
      refine ⟨f u, f v, fun q => f (u + q), fun p => f (v + p),
        hF.1 u hu_Z v hv_Z huv, hF.2.2 u hu_Z v hv_Z hR2_uv, ?_, ?_, ?_, ?_⟩
      · intro q hq
        exact ⟨hF.1 u hu_Z (u + q) (hpre_Z q hq) (hpre_bounds q hq).1,
          hF.1 (u + q) (hpre_Z q hq) v hv_Z (hpre_bounds q hq).2⟩
      · exact seedMap_comp hpre_map
          (fun x hx y hy h => hF.1 _ (hpre_Z x hx) _ (hpre_Z y hy) h)
          (fun x hx y hy _ hr => hF.2.1 _ (hpre_Z x hx) _ (hpre_Z y hy) hr)
          (fun x hx y hy _ hr => hF.2.2 _ (hpre_Z x hx) _ (hpre_Z y hy) hr)
      · intro p hp
        exact ⟨hF.1 v hv_Z (v + p) (htail_Z p hp) (htail_bounds p hp).1,
          hF.2.1 u hu_Z (v + p) (htail_Z p hp) (hR1_u_tail p hp)⟩
      · exact seedMap_comp htail_map
          (fun x hx y hy h => hF.1 _ (htail_Z x hx) _ (htail_Z y hy) h)
          (fun x hx y hy _ hr => hF.2.1 _ (htail_Z x hx) _ (htail_Z y hy) hr)
          (fun x hx y hy _ hr => hF.2.2 _ (htail_Z x hx) _ (htail_Z y hy) hr)
    let S : Set O := {u' : O | HasPostBandSeed R Y_pre Y_tail u'}
    have hS_ne : S.Nonempty := hEx
    let u₀ := sInf S
    have hLeast : HasPostBandSeed R Y_pre Y_tail u₀ ∧
        ∀ x, HasPostBandSeed R Y_pre Y_tail x → u₀ ≤ x :=
      ⟨csInf_mem hS_ne, fun x hx => csInf_le (OrderBot.bddBelow S) hx⟩
    have hu₀_lt_a : u₀ < a := by
      have hle : u₀ ≤ f u := hLeast.2 (f u) (by
        refine ⟨f v, fun q => f (u + q), fun p => f (v + p),
          hF.1 u hu_Z v hv_Z huv, hF.2.2 u hu_Z v hv_Z hR2_uv, ?_, ?_, ?_, ?_⟩
        · intro q hq
          exact ⟨hF.1 u hu_Z (u + q) (hpre_Z q hq) (hpre_bounds q hq).1,
            hF.1 (u + q) (hpre_Z q hq) v hv_Z (hpre_bounds q hq).2⟩
        · exact seedMap_comp hpre_map
            (fun x hx y hy h => hF.1 _ (hpre_Z x hx) _ (hpre_Z y hy) h)
            (fun x hx y hy _ hr => hF.2.1 _ (hpre_Z x hx) _ (hpre_Z y hy) hr)
            (fun x hx y hy _ hr => hF.2.2 _ (hpre_Z x hx) _ (hpre_Z y hy) hr)
        · intro p hp
          exact ⟨hF.1 v hv_Z (v + p) (htail_Z p hp) (htail_bounds p hp).1,
            hF.2.1 u hu_Z (v + p) (htail_Z p hp) (hR1_u_tail p hp)⟩
        · exact seedMap_comp htail_map
            (fun x hx y hy h => hF.1 _ (htail_Z x hx) _ (htail_Z y hy) h)
            (fun x hx y hy _ hr => hF.2.1 _ (htail_Z x hx) _ (htail_Z y hy) hr)
            (fun x hx y hy _ hr => hF.2.2 _ (htail_Z x hx) _ (htail_Z y hy) hr))
      exact hle.trans_lt (hfb u hu_Z)
    obtain ⟨v', f_pre, f_tail, hu₀v', h2', hpreB', hpreM', htailB', htailM'⟩ := hLeast.1
    -- Inspect host `b' := kIndex u₀ < a`
    let b' := kIndex u₀
    have hb'_lt_a : b' < a := (lt_kappaVal_iff_kIndex_lt hR haA).1 (hka.symm ▸ hu₀_lt_a)
    have hb'A : b' < A := hb'_lt_a.trans haA
    have hu₀_comp : u₀ ∈ RnCarlsonRecurrence.CompI R b' :=
      (kIndex_eq_iff_mem_compI hR hb'A).1 rfl
    have hR1_kb'_u₀ : R 1 (kappaVal R b') u₀ :=
      (laws hR).between (kappaVal_spec hR hb'A).2.1.1 hu₀_comp.1 hu₀_comp.2
    have hv'_le_lhb' : v' ≤ lhVal b' :=
      (kappaVal_spec hR hb'A).2.1.2 ((laws hR).trans hR1_kb'_u₀ (rows2_rows1 hR h2'))
    have htail_le_lhb' (p : O) (hp : p ∈ Y_tail) : f_tail p ≤ lhVal b' :=
      (kappaVal_spec hR hb'A).2.1.2 ((laws hR).trans hR1_kb'_u₀ (htailB' p hp).2)
    have hb'_pos : 0 < b' := by
      by_contra! hb0
      have hb0' : b' = 0 := nonpos_iff_eq_zero.1 hb0
      rw [hb0', lhVal_zero] at hv'_le_lhb'
      exact (zero_le.trans_lt hu₀v').not_ge hv'_le_lhb'
    -- Eliminate `u₀ = kappaVal R b'` globally via `not_rowTwo_of_min1`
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
      have hshift := hasPostBandSeed_shift_down_min1 hR (kappaVal_spec hR hb'A).1 hkb'_lt_u₀ hLeast.1
      exact hu''_lt.not_ge (hLeast.2 _ hshift)
    -- Case B: `b'` IS an epsilon number; first eliminate `b' ≤ p₀` via `Y_pre`!
    have hlhp₀_lt_v' : lhVal p₀ < v' := by
      have hv'_pos : 0 < v' := zero_le.trans_lt hu₀v'
      let t_pre := Y_pre.sup f_pre
      have ht_pre_lt_v' : t_pre < v' := (Finset.sup_lt_iff hv'_pos).2 (fun q hq => (hpreB' q hq).2)
      have hf_pre_pos (q : O) (hq : q ∈ Y_pre) : 0 < f_pre q := zero_le.trans_lt (hpreB' q hq).1
      have hlh_le : lhVal p₀ ≤ t_pre :=
        hY_pre_rank f_pre hpreM' hf_pre_pos t_pre (fun q hq => Finset.le_sup (f := f_pre) hq)
      exact hlh_le.trans_lt ht_pre_lt_v'
    have hp₀_lt_b' : p₀ < b' := by
      by_contra! hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq] at hv'_le_lhb'
        exact hlhp₀_lt_v'.not_ge hv'_le_lhb'
      · have hlhb'_lt_p₀ : lhVal b' < p₀ := (lhVal_lt_kappaVal_of_lt hR hlt hp₀A).trans_eq hkp₀
        have hp₀_le_lh : p₀ ≤ lhVal p₀ := by
          have h := kappaVal_le_lhVal hR hp₀A
          rwa [hkp₀] at h
        exact (hlhp₀_lt_v'.trans_le hv'_le_lhb').not_ge (hlhb'_lt_p₀.le.trans hp₀_le_lh)
    -- Hence `b < b' < postEps b η`, so `b' = postEps b γ` with `γ < η` and `logend γ < z`!
    have hb_lt_b' : b < b' := by
      unfold p₀ at hp₀_lt_b'
      split_ifs at hp₀_lt_b'
      · exact hp₀_lt_b'
      · exact (lt_postEps b η₀).trans hp₀_lt_b'
    obtain ⟨γ, hγeq⟩ := exists_postEps_eq_of_eps_gt hb_lt_b' hEb'
    have hγη : γ < η := (postEps_strictMono b).lt_iff_lt.1 (hγeq.trans_lt hb'_lt_a)
    have hlogend_lt : logend γ < z := by
      by_cases hη₀_zero : η₀ = 0
      · rw [hη₀_zero, zero_add] at hη_split
        exact logend_lt_of_lt_opow hzp (hη_split ▸ hγη)
      · have hη₀_lt_γ : η₀ < γ := by
          unfold p₀ at hp₀_lt_b'
          rw [if_neg hη₀_zero, ← hγeq] at hp₀_lt_b'
          exact (postEps_strictMono b).lt_iff_lt.1 hp₀_lt_b'
        exact logend_lt_of_between_lastSplit hη0 hη₀_lt_γ hγη
    have hb'BHO : b' < towerID 1 := hb'_lt_a.trans haBHO
    obtain ⟨_, _, hkb', _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR hb'BHO hEb'
    have hμb' : muVal R b' = ω := hγeq ▸ hμ γ hγη.le
    obtain ⟨b'1, b'i⟩ := admissible_epsilon hEb'
    have hlhb'_eq : lhVal b' = b' * (ω + 1) + lhVal (logend γ) := by
      rw [← hγeq]
      exact ih γ hγη (hγη.trans hη) (fun ξ hξ => hμ ξ (hξ.trans hγη.le))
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
          simpa only [add_assoc, one_add_one_eq_two] using h
      exact hq_lt_w2.trans hw2_lt_b'
    -- Subcase B1: `0 < r` → shift down by `grid := nuVal R b' ξ + kappaVal R b' * q`
    by_cases hr0 : r = 0
    swap
    · have hrp : 0 < r := pos_iff_ne_zero.2 hr0
      have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b' :=
        ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb'⟩
      obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b'1 hb'A b'i).1 hv'_comp
      let sv := slot (nuVal R b' ζv) (kappaVal R b') v'
      let tv := rem (nuVal R b' ζv) (kappaVal R b') v'
      have htv_lt : tv < kappaVal R b' := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hb'A hEb'))
      have hv'_addr : address R b' ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
      have hsame_v := non_initial_row1_same_address_cell hR hb'A hEb' hξμ hζvμ hq_lt_b' hr_lt htv_lt
        (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
        (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
      let grid := nuVal R b' ξ + kappaVal R b' * q
      have hgrid_u : grid + r = u₀ := hu₀_addr
      have hgrid_v : grid + tv = v' := by
        have := hv'_addr; rw [← hsame_v.1, ← hsame_v.2] at this; exact this
      have hsame_tail (p : O) (hp : p ∈ Y_tail) :
          ∃ tp < kappaVal R b', grid + tp = f_tail p := by
        have hcomp : f_tail p ∈ RnCarlsonRecurrence.CompI R b' :=
          ⟨hu₀_comp.1.trans (hu₀v'.trans (htailB' p hp).1).le, htail_le_lhb' p hp⟩
        obtain ⟨ζp, hζpμ, hp_bar⟩ := (mem_compI_iff_exists_blockJBar hR b'1 hb'A b'i).1 hcomp
        let sp := slot (nuVal R b' ζp) (kappaVal R b') (f_tail p)
        let tp := rem (nuVal R b' ζp) (kappaVal R b') (f_tail p)
        have htp_lt : tp < kappaVal R b' :=
          rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hb'A hEb'))
        have hp_addr : address R b' ζp sp tp = f_tail p := slot_split (in_bar_lower hp_bar)
        have hsame := non_initial_row1_same_address_cell hR hb'A hEb' hξμ hζpμ hq_lt_b' hr_lt htp_lt
          (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hp_addr.symm ▸ hp_bar)
          (hu₀_addr.symm ▸ hp_addr.symm ▸ (htailB' p hp).2)
        refine ⟨tp, htp_lt, ?_⟩
        rw [← hsame.1, ← hsame.2] at hp_addr; exact hp_addr
      have hsub_grid {x : O} (hx : grid < x) (hx_lt : x < grid + kappaVal R b') :
          grid + (x - grid) = x ∧ 0 < x - grid ∧ x - grid < kappaVal R b' := by
        have heq := Ordinal.add_sub_cancel_of_le hx.le
        refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_, (add_lt_add_iff_left grid).1 (heq.trans_lt hx_lt)⟩
        rw [hz, add_zero] at heq; exact hx.ne heq
      have hgrid_lt_u₀ : grid < u₀ := hgrid_u ▸ lt_add_of_pos_right grid hrp
      have hv'_lt_cell : v' < grid + kappaVal R b' := hgrid_v ▸ (add_lt_add_iff_left grid).2 htv_lt
      have htail_lt_cell (p : O) (hp : p ∈ Y_tail) : f_tail p < grid + kappaVal R b' := by
        obtain ⟨tp, htp, heq⟩ := hsame_tail p hp
        exact heq ▸ (add_lt_add_iff_left grid).2 htp
      have hlt_g {x y : O} (hx : grid < x) (hxy : x < y) : x - grid < y - grid := by
        rw [← add_lt_add_iff_left grid, Ordinal.add_sub_cancel_of_le hx.le,
          Ordinal.add_sub_cancel_of_le (hx.trans hxy).le]
        exact hxy
      have hR1_g {x y : O} (hx : grid < x) (hy : y < grid + kappaVal R b') (hxy : x < y)
          (hr : R 1 x y) : R 1 (x - grid) (y - grid) := by
        have sx := hsub_grid hx (hxy.trans hy)
        have sy := hsub_grid (hx.trans hxy) hy
        have h := (positive_residue_rows (q := q) hR hb'A hEb' hξμ sx.2.1 (hlt_g hx hxy).le
          sy.2.2.le).1.1
        change R 1 (grid + (x - grid)) (grid + (y - grid)) → R 1 (x - grid) (y - grid) at h
        rw [sx.1, sy.1] at h; exact h hr
      have hR2_g {x y : O} (hx : grid < x) (hy : y < grid + kappaVal R b') (hxy : x < y)
          (hr : R 2 x y) : R 2 (x - grid) (y - grid) := by
        have sx := hsub_grid hx (hxy.trans hy)
        have sy := hsub_grid (hx.trans hxy) hy
        have h := (positive_residue_rows (q := q) hR hb'A hEb' hξμ sx.2.1 (hlt_g hx hxy).le
          sy.2.2.le).2.1
        change R 2 (grid + (x - grid)) (grid + (y - grid)) → R 2 (x - grid) (y - grid) at h
        rw [sx.1, sy.1] at h; exact h hr
      have hW_r : HasPostBandSeed R Y_pre Y_tail r := by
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
      exact hr_lt_u₀.not_ge (hLeast.2 _ hW_r)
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
      have hdvd_u₀ : kappaVal R b' ∣ u₀ := by
        rw [← hu₀_addr, address, hr0, add_zero]
        exact address_grid_dvd hR hb'A hEb' hξμ q
      have hdvd_v' : kappaVal R b' ∣ v' := dvd_of_rowTwo_dvd hR b'1 hb'A b'i hdvd_u₀ h2'
      have htv0 : tv = 0 := by
        by_contra hnz
        have hgrid_dvd := address_grid_dvd hR hb'A hEb' hζvμ sv
        have hkp := zero_lt_one.trans (native_kappa_gt_one hR hb'A hEb')
        have hlt1 : nuVal R b' ζv + kappaVal R b' * sv < v' :=
          hv'_addr ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.2 hnz)
        have hlt2 : v' < nuVal R b' ζv + kappaVal R b' * sv + kappaVal R b' :=
          hv'_addr ▸ (add_lt_add_iff_left _).2 htv_lt
        exact no_dvd_in_cell hkp hgrid_dvd hlt1 hlt2 hdvd_v'
      have heq : u₀ = v' := by
        rw [← hu₀_addr, ← hv'_addr, hsame_v.1, hsame_v.2, hr0, htv0]
      exact hu₀v'.ne heq
    -- Subcase B3: `r = 0` and `q = 0` → `u₀ = nuVal R b' ξ`, must have `ξ = ω`, `v' = b' * (ω + 1)`
    have hu₀_eq_nu : u₀ = nuVal R b' ξ := by
      simpa only [address, hq0, hr0, mul_zero, add_zero] using hu₀_addr.symm
    have hξω : ξ = ω := by
      refine (hμb' ▸ hξμ).antisymm (le_of_not_gt fun hlt => ?_)
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
      have hlh2_self : lh2 R (nuVal R b' (n : O)) = nuVal R b' (n : O) := by
        cases n with
        | zero =>
            simpa only [Nat.cast_zero, nuVal_zero hR b'1 hb'A b'i] using
              lh2_nuVal_zero hR b'1 hb'A b'i
        | succ m =>
            simpa only [Nat.cast_succ] using
              lh2_nuVal_succ_eq_self hR b'1 hb'A b'i (hμb'.symm ▸ Ordinal.natCast_lt_omega0 m)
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
      obtain ⟨k, hk⟩ := hdvd_v'
      have hk_gt : ω < k := by
        rw [hu₀_val, hk] at hu₀v'
        exact (Ordinal.isNormal_mul_right b'1.pos).strictMono.lt_iff_lt.1 hu₀v'
      have hk_lt : k < ω + 2 := by
        have hlt := hv'_le_lhb'.trans_lt hlhb'_lt_next
        rw [hk] at hlt
        exact (Ordinal.isNormal_mul_right b'1.pos).strictMono.lt_iff_lt.1 hlt
      have hk_eq : k = ω + 1 :=
        le_antisymm (Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk_lt))
          (Order.add_one_le_of_lt hk_gt)
      rw [hk, hk_eq]
    -- Deduce `lhVal z ≤ lhVal (logend γ)` from `Y_tail` — contradicting `logend γ < z`!
    let g_tail : O → O := fun p => f_tail p - b' * (ω + 1)
    have hg_tail_eq (p : O) (hp : p ∈ Y_tail) : b' * (ω + 1) + g_tail p = f_tail p :=
      Ordinal.add_sub_cancel_of_le (hv'_val ▸ (htailB' p hp).1.le)
    have hg_tail_pos (p : O) (hp : p ∈ Y_tail) : 0 < g_tail p :=
      pos_iff_ne_zero.2 fun hz => by
        have heq := hg_tail_eq p hp
        rw [hz, add_zero] at heq
        exact (hv'_val ▸ (htailB' p hp).1).ne heq
    have hg_tail_le (p : O) (hp : p ∈ Y_tail) : g_tail p ≤ lhVal (logend γ) := by
      have hle := htail_le_lhb' p hp
      rw [hlhb'_eq, ← hg_tail_eq p hp] at hle
      exact (add_le_add_iff_left _).1 hle
    have hlh_logγ_lt_b' : lhVal (logend γ) < b' := by
      have hlt : logend γ < b' :=
        (logend_le_self γ).trans_lt (hγeq ▸ lt_postEps_of_lt_postPhiTwo hbE hbW hbArg (hγη.trans hη))
      exact (lhVal_lt_kappaVal_of_lt hR hlt hb'A).trans_eq hkb'
    have hg_tail_seed : SeedMap R Y_tail g_tail := by
      refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy hr => ?_, fun x hx y hy hxy hr => ?_⟩
      · rw [← add_lt_add_iff_left (b' * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
        exact htailM'.1 x hx y hy hxy
      · have hlt : g_tail x < g_tail y := by
          rw [← add_lt_add_iff_left (b' * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
          exact htailM'.1 x hx y hy hxy
        have h := (smallInterval_recurrence hR b'1 hb'A b'i (ω + 1) (g_tail x) (g_tail y)
          (hg_tail_pos x hx) hlt.le
          (((hg_tail_le y hy).trans_lt hlh_logγ_lt_b').le.trans_eq hkb'.symm)).1.1
        rw [hkb', hg_tail_eq x hx, hg_tail_eq y hy] at h
        exact h (htailM'.2.1 x hx y hy hxy hr)
      · have hlt : g_tail x < g_tail y := by
          rw [← add_lt_add_iff_left (b' * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
          exact htailM'.1 x hx y hy hxy
        have h := (smallInterval_recurrence hR b'1 hb'A b'i (ω + 1) (g_tail x) (g_tail y)
          (hg_tail_pos x hx) hlt.le
          (((hg_tail_le y hy).trans_lt hlh_logγ_lt_b').le.trans_eq hkb'.symm)).2.1
        rw [hkb', hg_tail_eq x hx, hg_tail_eq y hy] at h
        exact h (htailM'.2.2 x hx y hy hxy hr)
    have hcontra : lhVal z ≤ lhVal (logend γ) :=
      hY_tail_rank g_tail hg_tail_seed hg_tail_pos (lhVal (logend γ)) hg_tail_le
    have hstrict : lhVal (logend γ) < lhVal z :=
      (lhVal_lt_kappaVal_of_lt hR hlogend_lt hA_z).trans_le (kappaVal_le_lhVal hR hA_z)
    exact hstrict.not_ge hcontra

/-- Exact terminal `lh2` at any `μ = ω` post-landmark first-band epsilon `postEps b η` below `BHO`. -/
theorem postBand_native_lh2 {R : Rows} (hR : presents (· ≤ 2) false R)
    {b η : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b)
    (hμ : muVal R (postEps b η) = ω) :
    lh2 R (nuVal R (postEps b η) (muVal R (postEps b η))) = postEps b η * (ω + 1) := by
  have hbW : b < oneInf stdΩ := hbBHO.trans (towerID_lt_W 1)
  let a := postEps b η
  have haBHO : a < towerID 1 := postEps_lt_towerID_one hbE hbBHO hbW hbArg hη
  have haE : IsEps a := postEps_isEps b η
  obtain ⟨_, haA, hka, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR haBHO haE
  obtain ⟨a1, ai⟩ := admissible_epsilon haE
  have hnu : nuVal R a (muVal R a) = a * ω := by
    rw [hμ, native_nu_omega_exact hR haA haE hμ, hka]
  have hcomp : nuVal R a (muVal R a) ∈ RnCarlsonRecurrence.CompI R a :=
    (nuVal_mem_nuSet hR a1 haA ai le_rfl).1
  have hlh2_spec := isLhK_two_lh2_of_mem_compI hR haA hcomp
  have hbounds := terminal_wall_omega_bounds hR haA haE hμ
  rw [hka] at hbounds
  have hR2 : R 2 (nuVal R a (muVal R a)) (a * (ω + 1)) := by
    rw [hμ]
    refine (rowTwo_nuVal_iff_mem_bar_dvd hR a1 haA ai hμ.ge).2 ⟨?_, ?_⟩
    · rw [blockJBar, if_neg (by rw [hμ]; exact lt_irrefl _)]
      refine ⟨?_, hbounds.1⟩
      have hnuω : nuVal R a ω = a * ω := by rwa [hμ] at hnu
      rw [hnuω]
      exact (Ordinal.isNormal_mul_right a1.pos).monotone (lt_add_one ω).le
    · rw [hka]; exact dvd_mul_right a (ω + 1)
  apply le_antisymm
  · have h2_max : R 2 (nuVal R a (muVal R a)) (lh2 R (nuVal R a (muVal R a))) := hlh2_spec.1
    have hdvd : a ∣ lh2 R (nuVal R a (muVal R a)) := by
      have h2' : R 2 (nuVal R a ω) (lh2 R (nuVal R a (muVal R a))) := hμ ▸ h2_max
      have hd := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 haA ai hμ.ge).1 h2').2
      rwa [hka] at hd
    obtain ⟨k, hk⟩ := hdvd
    have hlt_lha : lh2 R (nuVal R a (muVal R a)) < a * (ω + 2) :=
      (nuVal_le_lh2_le_lhVal hR a1 haA ai le_rfl).2.1.trans_lt hbounds.2
    rw [hk] at hlt_lha
    have hk_lt : k < ω + 2 := (Ordinal.isNormal_mul_right a1.pos).strictMono.lt_iff_lt.1 hlt_lha
    have hk_le : k ≤ ω + 1 :=
      Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk_lt)
    rw [hk]
    exact (Ordinal.isNormal_mul_right a1.pos).monotone hk_le
  · exact hlh2_spec.2 _ hR2

/-! ### Section 4: Repaired-Wilken Reduction & Unconditional First-Limit 4-Way Equivalence -/

/-- **Post-landmark first-band exact wall & agreement reduction to `logend η`**:
for any epsilon landmark `b < towerID 1` with `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`
and any `η < postPhiTwo b`, assuming `∀ ξ ≤ η, muVal R (postEps b ξ) = ω`:
- `ExactWall (postEps b η) ↔ ExactWall (logend η)`, and
- `Agreement R (postEps b η) ↔ ExactWall (logend η)`. -/
theorem postBand_exactWall_iff_logend {R : Rows} (hR : presents (· ≤ 2) false R)
    {b η : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b)
    (hμ : ∀ ξ ≤ η, muVal R (postEps b ξ) = ω) :
    (ExactWall (postEps b η) ↔ ExactWall (logend η)) ∧
    (Agreement R (postEps b η) ↔ ExactWall (logend η)) := by
  have hbW : b < oneInf stdΩ := hbBHO.trans (towerID_lt_W 1)
  let a := postEps b η
  have haBHO : a < towerID 1 := postEps_lt_towerID_one hbE hbBHO hbW hbArg hη
  have haE : IsEps a := postEps_isEps b η
  obtain ⟨_, haA, hka, hkf, _, _, hNu, _⟩ := below_BHO_epsilon_bridge hR haBHO haE
  have hKeq : kappaVal R a = fixedOps.kappa [] a := hka.trans hkf.symm
  have hMuBase : muBase 1 a = ω := muBase_postFirstBand hbE hbW hbArg hη
  have hMuEq : muVal R a = muBase 1 a := (hμ η le_rfl).trans hMuBase.symm
  have hNuAll : ∀ j ≤ muVal R a, nuVal R a j = fixedOps.nu [a] j :=
    fun j hj => hNu j (hMuEq ▸ hj)
  have hNat := postBand_native_wall_exact hR hbE hbBHO hbArg η hη hμ
  have hRep := postFirstBand_repaired_wall_exact hbE hbW hbArg hη
  change (trackingPair [] a).total =
    fixedOps.kappa [] a * (ω + 1) + (trackingPair [] (logend η)).total at hRep
  rw [hkf] at hRep
  have hIffWall : ExactWall a ↔ ExactWall (logend η) := by
    unfold ExactWall
    rw [hNat, hRep]
    exact add_right_inj _
  refine ⟨hIffWall, ?_⟩
  constructor
  · intro hA; exact hIffWall.1 hA.2.2.2
  · intro hL; exact ⟨hKeq, hMuEq, hNuAll, hIffWall.2 hL⟩

/-- **Unconditional `logend` discharge for every `η < φ(2, 0)` in any post-landmark first band**:
for any `b < towerID 1` (`IsEps b`, `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`) and any `η < unit` with
`η < postPhiTwo b`, the band-`μ` hypothesis `∀ ξ ≤ η, muVal R (postEps b ξ) = ω` alone implies
both `ExactWall (postEps b η)` and `Agreement R (postEps b η)`. -/
theorem postBand_below_phi_two_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    {b η : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hηu : η < unit) (hηφ : η < postPhiTwo b)
    (hμ : ∀ ξ ≤ η, muVal R (postEps b ξ) = ω) :
    ExactWall (postEps b η) ∧ Agreement R (postEps b η) := by
  have hlog : logend η < unit := (logend_le_self η).trans_lt hηu
  have hWlog : ExactWall (logend η) := (below_phi_two_unconditional hR (logend η) hlog).2
  have hRed := postBand_exactWall_iff_logend hR hbE hbBHO hbArg hηφ hμ
  exact ⟨hRed.1.2 hWlog, hRed.2.2 hWlog⟩

/-- **Unconditional 4-way equivalence at the first limit epsilon `postEps b ω` above any
post-band landmark `b < towerID 1`**:
zero band hypothesis! Because every earlier `postEps b n` (`n : ℕ`) is a successor epsilon
with `muVal = ω` unconditionally, the entire band-`μ` condition collapses to the single point
`muVal R (postEps b ω) = ω`, giving the exact 4-way equivalence:
`muVal R e_ω = ω ↔ lhVal e_ω = e_ω * (ω + 1) + 1 ↔ ExactWall e_ω ↔ Agreement R e_ω`. -/
theorem postBand_omega_exactWall_iff_mu_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    {b : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) :
    let e := postEps b ω
    (muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1) ∧
    (lhVal e = e * (ω + 1) + 1 ↔ ExactWall e) ∧
    (ExactWall e ↔ Agreement R e) := by
  intro e
  have hbW : b < oneInf stdΩ := hbBHO.trans (towerID_lt_W 1)
  have hω_lt_φ : (ω : O) < postPhiTwo b := by
    have hω_lt_b : (ω : O) < b := (omega0_le_of_opow_self hbE).lt_of_ne fun heq => by
      have h1 : (ω : O) ^ (ω : O) = ω := by have := hbE; rw [← heq] at this; exact this
      have h2 : (ω : O) < (ω : O) ^ (ω : O) := by
        simpa only [opow_one] using (Ordinal.isNormal_opow one_lt_omega0).strictMono one_lt_omega0
      exact h2.ne h1.symm
    exact hω_lt_b.trans ((lt_nextEps b).trans (postPhiTwo_spec hbW).2.2.1)
  have heBHO : e < towerID 1 := postEps_lt_towerID_one hbE hbBHO hbW hbArg hω_lt_φ
  have heE : IsEps e := postEps_isEps b ω
  obtain ⟨_, heA, hke, hkf, _, _, hNu, _⟩ := below_BHO_epsilon_bridge hR heBHO heE
  obtain ⟨e1, ei⟩ := admissible_epsilon heE
  have hMuBase : muBase 1 e = ω := muBase_postFirstBand hbE hbW hbArg hω_lt_φ
  have hlogω : logend (ω : O) = 1 := by
    have h := lastSplit_spec omega0_ne_zero
    have hpow : (ω : O) ^ (1 : O) = ω := opow_one ω
    have hsp : (lastSplit (ω : O)).2 = ω := by
      have h0 : (lastSplit (ω : O)).1 = 0 := by
        by_contra hnz
        have hlt1 : (lastSplit (ω : O)).1 < ω := by
          have hp : 0 < (lastSplit (ω : O)).2 := pos_iff_ne_zero.2 h.2.2.1
          calc (lastSplit (ω : O)).1
              < (lastSplit (ω : O)).1 + (lastSplit (ω : O)).2 := lt_add_of_pos_right _ hp
            _ = ω := h.1.symm
        have hlt2 : (lastSplit (ω : O)).2 < ω := by
          have h1 : 0 < (lastSplit (ω : O)).1 := pos_iff_ne_zero.2 hnz
          by_contra! hge
          have hdvd := h.2.2.2
          have hle_a : (lastSplit (ω : O)).2 ≤ (lastSplit (ω : O)).1 :=
            Ordinal.le_of_dvd h1.ne' hdvd
          exact (hlt1.trans_le hge).not_ge hle_a
        have hadd := (isPrincipal_add_omega0_opow (1 : O)) (by simpa using hlt1) (by simpa using hlt2)
        dsimp only at hadd
        rw [opow_one, ← h.1] at hadd
        exact lt_irrefl _ hadd
      have h1 := h.1
      rw [h0, zero_add] at h1
      exact h1.symm
    unfold logend
    rw [if_neg omega0_ne_zero, hsp]
    nth_rw 2 [← opow_one (ω : O)]
    exact log_opow one_lt_omega0 1
  have hlh1 : lhVal (1 : O) = 1 := by
    have h1A : (1 : O) < A := (one_lt_of_eps heE).trans heA
    simpa only [zero_add, lhVal_zero] using lhVal_succ_eq hR (j := 0) (by simpa using h1A)
  have hRep_e : (trackingPair [] e).total = e * (ω + 1) + 1 := by
    have hRep := postFirstBand_repaired_wall_exact hbE hbW hbArg hω_lt_φ
    change (trackingPair [] e).total =
      fixedOps.kappa [] e * (ω + 1) + (trackingPair [] (logend ω)).total at hRep
    have h1_lt : (1 : O) < unit := by
      change (1 : O) < veblen 2 0
      simpa only [Nat.cast_one] using (natCast_lt_omega0 1).trans
        ((Ordinal.omega0_lt_epsilon 0).trans_le (veblen_zero_le_veblen_zero.2 (show (1 : O) ≤ 2 by norm_num)))
    have hW1 : (trackingPair [] (1 : O)).total = 1 := by
      have h := (below_phi_two_unconditional hR 1 h1_lt).2
      unfold ExactWall at h
      rw [← h, hlh1]
    rw [hkf, hlogω, hW1] at hRep
    exact hRep
  have hBand_of_mu : muVal R e = ω → ∀ ξ ≤ ω, muVal R (postEps b ξ) = ω := by
    intro hμe ξ hξω
    rcases hξω.eq_or_lt with rfl | hlt
    · exact hμe
    · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hlt
      exact (nextEps_iter_agreement_below_BHO hR hbBHO k).2.2.2.1
  have hMu_of_lh : lhVal e = e * (ω + 1) + 1 → muVal R e = ω := by
    intro hlhe
    have hlow : (ω : O) ≤ muVal R e := omega0_le_muVal hR heA heE
    refine le_antisymm (le_of_not_gt fun hgt => ?_) hlow
    have hgt1 : (ω : O) ^ (1 : O) < muVal R e := by simpa only [opow_one] using hgt
    have hW := powerCap_below_base hR heA heE e1 hgt1
    have hI : powerWidthIdx R e 1 = 1 + 1 := mul_left_cancel₀ e1.pos.ne' hW
    have hEnd := nuWidth_endpoint hR heA heE hgt
    have hPW := powerWidthIdx_mul hR heA heE hgt1
    rw [opow_one, hI, hke] at hPW
    rw [← hPW] at hEnd
    have hNuGe : e * ω ≤ nuVal R e ω := by
      have hnat : ∀ n : ℕ, e * (n : O) ≤ nuVal R e (n : O) := by
        intro n
        induction n with
        | zero => simp
        | succ m ihm =>
            have hm_lt : (m : O) < muVal R e := (natCast_lt_omega0 m).trans hgt
            have hm1_le : ((m + 1 : ℕ) : O) ≤ muVal R e := (natCast_lt_omega0 (m + 1)).le.trans hgt.le
            have hlt_nu : nuVal R e (m : O) < nuVal R e ((m + 1 : ℕ) : O) :=
              (nuVal_lt_nuVal_iff hR e1 heA ei hm_lt.le hm1_le).2 (by
                simpa only [Nat.cast_succ] using lt_add_one (m : O))
            have hdvd_m : e ∣ nuVal R e (m : O) := by
              have h := (nuVal_mem_nuSet hR e1 heA ei hm_lt.le).2.1
              rwa [hke] at h
            have hdvd_m1 : e ∣ nuVal R e ((m + 1 : ℕ) : O) := by
              have h := (nuVal_mem_nuSet hR e1 heA ei hm1_le).2.1
              rwa [hke] at h
            obtain ⟨q₁, hq₁⟩ := hdvd_m
            obtain ⟨q₂, hq₂⟩ := hdvd_m1
            have hq_lt : q₁ < q₂ := by
              rw [hq₁, hq₂] at hlt_nu
              exact (Ordinal.isNormal_mul_right e1.pos).strictMono.lt_iff_lt.1 hlt_nu
            have hstep : nuVal R e (m : O) + e ≤ nuVal R e ((m + 1 : ℕ) : O) := by
              rw [hq₁, hq₂, ← mul_add_one]
              exact (Ordinal.isNormal_mul_right e1.pos).monotone (Order.add_one_le_of_lt hq_lt)
            calc e * ((m + 1 : ℕ) : O) = e * (m : O) + e := by
                  rw [Nat.cast_succ, mul_add_one]
              _ ≤ nuVal R e (m : O) + e := add_le_add_left ihm e
              _ ≤ nuVal R e ((m + 1 : ℕ) : O) := hstep
      have hsup : e * ω = ⨆ n : ℕ, e * (n : O) := by
        have h := (Ordinal.isNormal_mul_right e1.pos).apply_of_isSuccLimit isSuccLimit_omega0
        rw [h]
        apply le_antisymm
        · refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
          obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hx
          exact Ordinal.le_iSup (fun k : ℕ => e * (k : O)) n
        · refine Ordinal.iSup_le fun n => ?_
          exact Ordinal.le_iSup (fun x : Set.Iio (ω : O) => e * x.1) ⟨n, natCast_lt_omega0 n⟩
      rw [hsup]
      refine Ordinal.iSup_le fun n => (hnat n).trans ?_
      exact (nuVal_le_nuVal_iff hR e1 heA ei ((natCast_lt_omega0 n).le.trans hgt.le) hgt.le).2
        (natCast_lt_omega0 n).le
    have hNextLe : nuVal R e (ω + 1) ≤ lhVal e :=
      (nuVal_mem_nuSet hR e1 heA ei (Order.add_one_le_of_lt hgt)).1.2
    have hGe : e * (ω + 2) ≤ lhVal e := by
      calc e * (ω + 2) = e * ω + e * (1 + 1) := by rw [one_add_one_eq_two, mul_add]
        _ ≤ nuVal R e ω + e * (1 + 1) := add_le_add_left hNuGe _
        _ = nuVal R e (ω + 1) := hEnd
        _ ≤ lhVal e := hNextLe
    have hLt : e * (ω + 1) + 1 < e * (ω + 2) := by
      have h2 : e * (ω + 2) = e * (ω + 1) + e := by
        rw [show (ω : O) + 2 = (ω + 1) + 1 by rw [add_assoc, one_add_one_eq_two], mul_add_one]
      rw [h2]
      exact (add_lt_add_iff_left (e * (ω + 1))).2 e1
    exact (hLt.trans_le hGe).ne hlhe.symm
  have h1 : muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1 := by
    constructor
    · intro hμe
      have hNat := postBand_native_wall_exact hR hbE hbBHO hbArg ω hω_lt_φ (hBand_of_mu hμe)
      rw [hlogω, hlh1] at hNat
      exact hNat
    · exact hMu_of_lh
  have h2 : lhVal e = e * (ω + 1) + 1 ↔ ExactWall e := by
    unfold ExactWall; rw [hRep_e]
  have h3 : ExactWall e ↔ Agreement R e := by
    constructor
    · intro hW
      have hμe : muVal R e = ω := h1.2 (h2.2 hW)
      have hRed := postBand_exactWall_iff_logend hR hbE hbBHO hbArg hω_lt_φ (hBand_of_mu hμe)
      exact hRed.2.2 (hRed.1.1 hW)
    · intro hA; exact hA.2.2.2
  exact ⟨h1, h2, h3⟩

/-- Concrete instantiation of `postBand_omega_exactWall_iff_mu_omega` at `Γ₀`. -/
theorem gamma0_postBand_omega_equivalence {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := postEps (Γ₀ : O) ω
    (muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1) ∧
    (lhVal e = e * (ω + 1) + 1 ↔ ExactWall e) ∧
    (ExactWall e ↔ Agreement R e) := by
  have h := gamma0_postBand_hyp
  rw [relGammaZero_one_eq_gamma0] at h
  exact postBand_omega_exactWall_iff_mu_omega hR h.1 h.2.1 h.2.2.2

/-- Concrete instantiation of `postBand_omega_exactWall_iff_mu_omega` at `SVO`. -/
theorem svo_postBand_omega_equivalence {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := postEps (relSVO 1) ω
    (muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1) ∧
    (lhVal e = e * (ω + 1) + 1 ↔ ExactWall e) ∧
    (ExactWall e ↔ Agreement R e) := by
  have h := svo_postBand_hyp
  exact postBand_omega_exactWall_iff_mu_omega hR h.1 h.2.1 h.2.2.2

/-- Concrete instantiation of `postBand_omega_exactWall_iff_mu_omega` at `LVO`. -/
theorem lvo_postBand_omega_equivalence {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := postEps (relLVO 1) ω
    (muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1) ∧
    (lhVal e = e * (ω + 1) + 1 ↔ ExactWall e) ∧
    (ExactWall e ↔ Agreement R e) := by
  have h := lvo_postBand_hyp
  exact postBand_omega_exactWall_iff_mu_omega hR h.1 h.2.1 h.2.2.2

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks
open R1Calculator

private def n1 : NONote := NONote.ofNat 1
private def n2 : NONote := NONote.ofNat 2
private def nW : NONote := NONote.oadd n1 1 0 ONote.NFBelow.zero
private def nW1 : NONote := nW + n1
private def nW2 : NONote := NONote.oadd n2 1 0 ONote.NFBelow.zero
private def nW2p2 : NONote := nW2 + n2
private def nWW : NONote := NONote.oadd nW 1 0 ONote.NFBelow.zero
private def nWWpWp1 : NONote := nWW + nW1

/-- `< ε₀` kernel check: `lhVal 1 = 1` (tail at `postEps b ω`, `logend ω = 1`). -/
theorem r1_tail_one : endpoint n1.val = n1.val ∧ intervalCheck n1 n1 = true := by decide

/-- `< ε₀` kernel check: `lhVal 2 = 2` (tail at `postEps b (ω ^ 2)`, `logend (ω ^ 2) = 2`). -/
theorem r1_tail_two : endpoint n2.val = n2.val ∧ intervalCheck n2 n2 = true := by decide

/-- `< ε₀` kernel check: `lhVal ω = ω + 1` (tail at `postEps b (ω ^ ω)`, `logend (ω ^ ω) = ω`). -/
theorem r1_tail_omega : endpoint nW.val = nW1.val ∧ intervalCheck nW nW1 = true := by decide

/-- `< ε₀` kernel check: `lhVal (ω ^ 2) = ω ^ 2 + 2`. -/
theorem r1_tail_omega_sq : endpoint nW2.val = nW2p2.val ∧ intervalCheck nW2 nW2p2 = true := by decide

/-- `< ε₀` kernel check: `lhVal (ω ^ ω) = ω ^ ω + ω + 1`. -/
theorem r1_tail_omega_pow_omega :
    endpoint nWW.val = nWWpWp1.val ∧ intervalCheck nWW nWWpWp1 = true := by decide

end R1CalculatorChecks

end
end LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls

#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.gamma0_full_agreement
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.nextEps_iter_agreement_below_BHO
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.gamma0_nextEps_orbit_agreement
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.phi_omega_nextEps_orbit_agreement
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.second_nextEps_orbit_agreement
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.postBand_native_wall_lower_of_dvd
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.postBand_native_wall_lower
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.postBand_native_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.postBand_native_lh2
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.postBand_exactWall_iff_logend
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.postBand_below_phi_two_agreement
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.postBand_omega_exactWall_iff_mu_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.gamma0_postBand_omega_equivalence
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.svo_postBand_omega_equivalence
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.lvo_postBand_omega_equivalence
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.r1_tail_one
#print axioms LogicUnity.CrossRepo.WilkenBridgePostLandmarkFirstBandNativeWalls.r1_tail_omega_pow_omega
