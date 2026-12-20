import LogicUnity.CrossRepo.DotWilkenBridgeBelowGamma
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall
import LogicUnity.CrossRepo.Wilken2021W211KappaPrincipalRays
import R1Calculator

/-!
# WILKEN-BRIDGE: Exact `κ`/`μ`/`ν` Agreement Across All Finite-Degree Binary Veblen Bands
`[φ(n+2, 0), φ(n+3, 0))` Below `φ(ω, 0)`, and Repaired-Wilken Walls at Successor- and `ω`-Shifted Anchors

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) beyond zero-shifted binary Veblen anchors
`φ(n+1, 0)` and `φ(ω, 0)` (`WilkenBridgeBinaryVeblenWalls`, `WilkenBridgeVeblenZeroWalls`) to
arbitrary shifted binary Veblen ordinals `a = φ(n+1, veblenShift (n+1) t) < φ(n+2, 0)`:

1. **Unconditional Exact `κ`, `μ`, and Full Common-Domain `ν` Across Every Principal Finite Band:**
   - `finite_band_mu_exact`: for every `R` with `presents (· ≤ 2) false R`, every `n : ℕ`, and
     every `t : O` with `a := veblen ((n + 1 : ℕ) : O) (veblenShift ((n + 1 : ℕ) : O) t) < forkBase (n + 1)`
     (i.e. `a < φ(n + 2, 0)`):
     * `kappaVal R a = fixedOps.kappa [] a` (both equal `a`),
     * `muVal R a = (ω : O) ^ ((n + 1 : ℕ) : O) = muBase 1 a`,
     * `∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ`,
     * `nuVal R a (muVal R a) = a * (ω : O) ^ ((n + 1 : ℕ) : O)`.
   - `finite_band_unshifted_mu_exact`: for every `n : ℕ` and every `t < forkBase n = φ(n + 1, 0)`,
     `veblenShift ((n + 1 : ℕ) : O) t = t`, so `a = veblen ((n + 1 : ℕ) : O) t` satisfies exact
     `κ`, `μ`, and full `ν` agreement (including all `φ(n + 2, k)` for `n, k : ℕ` and all `φ(n + 2, ω)`).

2. **Exact `arg0`/`argD`/`argE`, `zetaDeg`, and `lambdaOp` for Shifted Binary Veblen Below `Γ₀`:**
   - `wilken_lambda_at_shifted_veblen`: for every `0 < γ < Γ₀` and `t : O` with
     `a := veblen γ (veblenShift γ t) < Γ₀`,
     `lambdaOp stdΩ (baseΩ a) a = a * γ + zetaDeg stdΩ a`.
   - `wilken_lambda_at_succ_shifted_veblen`: at every successor `t = s + 1`,
     `zetaDeg stdΩ a = 0` and `lambdaOp stdΩ (baseΩ a) a = a * γ`.
   - `wilken_lambda_at_omega_shifted_veblen`: at `t = ω` (for `0 < γ < Γ₀`),
     `zetaDeg stdΩ a = 1` and `lambdaOp stdΩ (baseΩ a) a = a * γ + 1`.

3. **Exact Repaired-Wilken `trackingPair` and Global Wall `(trackingPair [] a).total`:**
   - `finite_band_succ_repaired_wall`: for every `n : ℕ` and every `s : O` with
     `a := veblen ((n + 2 : ℕ) : O) (veblenShift ((n + 2 : ℕ) : O) (s + 1)) < forkBase (n + 2)`,
     `trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * ((n + 2 : ℕ) : O), 0)` and
     `(trackingPair [] a).total = a * (ω : O) ^ ((n + 2 : ℕ) : O) + a * ((n + 2 : ℕ) : O)`.
   - `finite_band_omega_repaired_wall`: for every `n : ℕ`, at `a := veblen ((n + 2 : ℕ) : O) ω`,
     `trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * ((n + 2 : ℕ) : O) + 1, 0)` and
     `(trackingPair [] a).total = a * (ω : O) ^ ((n + 2 : ℕ) : O) + a * ((n + 2 : ℕ) : O) + 1`.

4. **Native Terminal Wall Lower Bounds & Unified Band Comparisons (with Honest Scope):**
   - `finite_band_native_wall_lower`: for every `n : ℕ` and `a = veblen (n + 1) (veblenShift (n + 1) t) < φ(n + 2, 0)`,
     `a * (ω : O) ^ ((n + 1 : ℕ) : O) + a * ((n + 1 : ℕ) : O) ≤ lh2 R (nuVal R a (muVal R a)) ≤ lhVal a`.
   - `finite_band_succ_comparison` and `finite_band_omega_comparison`: full unified comparison
     theorems; matching native upper wall bounds `lhVal a ≤ (trackingPair [] a).total` at nonzero
     second arguments `t > 0` are explicitly noted as open (not proved here).

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open HeightThetaGammaZero
  (gamma0_lt_stdΩ_one theta_std_two_one_Omega1 theta_std_two_zero_veblen
   veblenShift le_veblenShift veblenShift_zero veblen_lt_gamma0_of_lt
   isSuccLimit_gamma0_local bigTheta_std_two_two_zero_eq_gamma0
   bigTheta_std_two_two_zero_lt_oneInf lt_veblen_zero_of_lt_gamma0
   omega0_lt_gamma0_local isVeblenFixAddNat)
open DotWilkenBridgeBelowGamma (wilken_mu_at_shifted_veblen)
open DotWilkenBridgeFiniteVeblenUpper (forkBase native_mu_lt_power_below_forkBase)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgePowerTerminal (terminal_cap_floor)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf first_sector_epsilon_grid_identity)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula)
open DotWilkenBridgeFullCommonNu (native_repaired_nu_entire_common_domain)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope primary_floor)
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_one repaired_singleton_base)
open Wilken2021W22Witness (theta0_argD)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W211KappaPrincipalRays (public_same_principal_band_sum)

noncomputable section
set_option maxHeartbeats 1800000

private theorem gamma0_le_towerID_one : (Γ₀ : O) ≤ towerID 1 := by
  rw [← bigTheta_std_two_two_zero_eq_gamma0, DotWilkenHeight.towerID_eq_thetaSup]
  exact (lt_thetaSup (n := 2) (j := 0) stdLadder (by decide) 2).le

private theorem forkBase_lt_gamma (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt

private theorem veblen_isEps_of_pos {γ t : O} (gp : 0 < γ) : IsEps (veblen γ t) :=
  (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp t)

/-- Whenever `t < veblen γ 0`, no fixed point of `veblen γ` lies at or below `t`, so
`veblenShift γ t = t`. -/
theorem veblenShift_eq_self_of_lt_veblen_zero {γ t : O} (ht : t < veblen γ 0) :
    veblenShift γ t = t := by
  unfold veblenShift
  rw [if_neg]
  rintro ⟨ξ, hξ, k, rfl⟩
  have hle : veblen γ 0 ≤ ξ := by
    rw [← hξ]
    exact veblen_le_veblen_iff_right.2 zero_le
  exact ht.not_ge (hle.trans le_self_add)

/-- Every `t < forkBase n = φ(n + 1, 0)` satisfies `veblen (n + 1) t < forkBase (n + 1) = φ(n + 2, 0)`. -/
theorem veblen_lt_forkBase_succ_of_lt {n : ℕ} {t : O} (ht : t < forkBase (n + 1)) :
    veblen ((n + 1 : ℕ) : O) t < forkBase (n + 1) := by
  have hlt : ((n + 1 : ℕ) : O) < ((n + 2 : ℕ) : O) := by exact_mod_cast Nat.lt_succ_self (n + 1)
  have hfix : veblen ((n + 1 : ℕ) : O) (forkBase (n + 1)) = forkBase (n + 1) :=
    veblen_veblen_of_lt hlt 0
  calc veblen ((n + 1 : ℕ) : O) t
      < veblen ((n + 1 : ℕ) : O) (forkBase (n + 1)) := veblen_lt_veblen_iff_right.2 ht
    _ = forkBase (n + 1) := hfix

/-! ### Section 1: Exact `κ`, `μ`, and Full Common-Domain `ν` Across All Finite-Degree Binary Veblen Bands -/

/-- **Unconditional Exact `κ`, `μ`, and Full Common-Domain `ν` Across Every Principal Finite Band:**
for every `R` with `presents (· ≤ 2) false R`, every `n : ℕ`, and every `t : O` with
`a := veblen (n + 1) (veblenShift (n + 1) t) < forkBase (n + 1) = φ(n + 2, 0)`:
- `kappaVal R a = a = fixedOps.kappa [] a`,
- `muVal R a = ω ^ (n + 1) = muBase 1 a`,
- `∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ`,
- `nuVal R a (muVal R a) = a * ω ^ (n + 1)`. -/
theorem finite_band_mu_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {t : O}
    (ha : veblen ((n + 1 : ℕ) : O) (veblenShift ((n + 1 : ℕ) : O) t) < forkBase (n + 1)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m (veblenShift m t)
    kappaVal R a = a ∧
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    nuVal R a (muVal R a) = a * (ω : O) ^ m := by
  intro m a
  have mp : (0 : O) < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
  have mΓ : m < Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have aΓ : a < Γ₀ := ha.trans (forkBase_lt_gamma (n + 1))
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : IsEps a := veblen_isEps_of_pos mp
  have H : a ≤ towerID 1 := aΓ.le.trans gamma0_le_towerID_one
  have K : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le E).1
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hlow : (ω : O) ^ m ≤ muVal R a :=
    native_mu_ge_veblen_below_A hR m mp (veblenShift m t) aA
  have hup : muVal R a < (ω : O) ^ ((n + 2 : ℕ) : O) :=
    native_mu_lt_power_below_forkBase hR E (n + 1) ha
  obtain ⟨β, _, hβ⟩ := muVal_exists_opow hR aA E
  have hβ_ge : m ≤ β := (opow_le_opow_iff_right one_lt_omega0).1 (hβ ▸ hlow)
  have hβ_lt : β < m + 1 := by
    have h1 : (ω : O) ^ β < (ω : O) ^ (m + 1) := by
      rw [← hβ]
      simpa only [m, Nat.cast_succ] using hup
    exact (opow_lt_opow_iff_right one_lt_omega0).1 h1
  have hβ_eq : β = m := le_antisymm (Order.lt_add_one_iff.1 hβ_lt) hβ_ge
  have hMval : muVal R a = (ω : O) ^ m := hβ.trans (congrArg ((ω : O) ^ ·) hβ_eq)
  have hWval : muBase 1 a = (ω : O) ^ m := wilken_mu_at_shifted_veblen mp mΓ aΓ
  have hM : muVal R a = muBase 1 a := hMval.trans hWval.symm
  have hN : ∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    native_repaired_nu_entire_common_domain hR aA E H K ξ hξ (hξ.trans_eq hM)
  have small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have hnu : nuVal R a (muVal R a) = a * (ω : O) ^ m := by
    rw [hMval]
    exact (nuVal_power_exact_of_small hR aA E small mp hMval.ge).trans (congrArg (· * _) K)
  exact ⟨K, K.trans KF.symm, hMval, hM, hN, hnu⟩

/-- Unshifted specialization: for every `n : ℕ` and every `t < forkBase n = φ(n + 1, 0)`
(so `veblenShift (n + 1) t = t`), `a = φ(n + 1, t)` satisfies exact `κ`, `μ = ω ^ (n + 1)`,
and full common-domain `ν` agreement. -/
theorem finite_band_unshifted_mu_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {t : O} (ht : t < forkBase n) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    kappaVal R a = a ∧
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    nuVal R a (muVal R a) = a * (ω : O) ^ m := by
  have hsh : veblenShift ((n + 1 : ℕ) : O) t = t :=
    veblenShift_eq_self_of_lt_veblen_zero ht
  have hlt_fb : forkBase n < forkBase (n + 1) := by
    have h0 : (0 : O) < forkBase (n + 1) := (one_lt_of_eps (veblen_isEps_of_pos
      (by exact_mod_cast Nat.succ_pos (n + 1)))).pos
    exact veblen_lt_forkBase_succ_of_lt h0
  have ha : veblen ((n + 1 : ℕ) : O) (veblenShift ((n + 1 : ℕ) : O) t) < forkBase (n + 1) := by
    rw [hsh]
    exact veblen_lt_forkBase_succ_of_lt (ht.trans hlt_fb)
  have H := finite_band_mu_exact hR n ha
  simpa only [hsh] using H

/-! ### Section 2: Exact `arg0`/`argD`/`argE`, `zetaDeg`, and `lambdaOp` for Shifted Binary Veblen Below `Γ₀` -/

/-- Exact `IsTheta0`, `arg0`, `argD`, `argE`, and `lambdaOp` decomposition at every shifted
binary Veblen ordinal `a = veblen γ (veblenShift γ t) < Γ₀` with `0 < γ < Γ₀`. -/
theorem wilken_lambda_at_shifted_veblen {γ t : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ t) < Γ₀) :
    let a := veblen γ (veblenShift γ t)
    IsTheta0 stdΩ a ∧
    arg0 stdΩ a = stdΩ 1 * γ + t ∧
    argD stdΩ a = stdΩ 1 * γ ∧
    argE stdΩ a = t ∧
    lambdaOp stdΩ (baseΩ a) a = a * γ + zetaDeg stdΩ a := by
  intro a
  let D := stdΩ 1 * γ
  let L := stdLadder
  have Lpos := L.pos 1
  have sq : bigTheta stdΩ 2 2 1 = stdΩ 1 * stdΩ 1 := by
    rw [bigTheta_top (Ω := stdΩ) (n := 2) (k := 2) (j := 1) (by omega)]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [theta_zero (by omega) L, theta_std_two_one_Omega1]
  have tb : t < stdΩ 1 := ((le_veblenShift γ t).trans
    (right_le_veblen γ (veblenShift γ t))).trans_lt (eg.trans gamma0_lt_stdΩ_one)
  have Dsmall : D + t < stdΩ 1 * stdΩ 1 :=
    ((add_lt_add_iff_left D).2 tb).trans_le (by
      rw [← mul_add_one]
      exact mul_le_mul_right (Order.add_one_le_of_lt (gΓ.trans gamma0_lt_stdΩ_one)) _)
  have d2 : D + t < thetaSup stdΩ 2 1 :=
    Dsmall.trans (sq ▸ lt_thetaSup (n := 2) (j := 1) L (by decide) 2)
  have dom : D + t < thetaLimSup stdΩ 1 :=
    d2.trans_le (Ordinal.le_iSup (fun n => thetaSup stdΩ (n + 2) 1) 0)
  have eval : thetaLim stdΩ 0 (D + t) = a := by
    rw [thetaLim_eq L (by decide) d2]
    exact theta_std_two_zero_veblen _ gΓ _ tb
  have ep : IsEps a := veblen_isEps_of_pos gp
  have cut : a < oneInf stdΩ :=
    eg.trans (bigTheta_std_two_two_zero_eq_gamma0 ▸ bigTheta_std_two_two_zero_lt_oneInf)
  have ha1 : a < stdΩ 1 := cut.trans (oneInf_lt L)
  have hT0 : IsTheta0 stdΩ a :=
    ⟨(TLim_zero_iff_lt_oneInf L ha1).2 cut, (epsP₁₉ ep).1,
      (stdΩ_zero ▸ (one_lt_of_eps ep).le : stdΩ 0 ≤ a), ha1⟩
  have harg0 : arg0 stdΩ a = D + t := by
    rw [← eval]
    exact arg0_thetaLim L dom
  have hargD : argD stdΩ a = D := by
    rw [← eval]
    exact theta0_argD L dom (dvd_mul_right _ _) tb
  have hargE : argE stdΩ a = t := by
    have hsum := argD_add_argE (Ω := stdΩ) a
    rw [hargD, harg0] at hsum
    exact add_left_cancel hsum
  have hnz : argD stdΩ a ≠ 0 := by
    rw [hargD]; exact (mul_pos Lpos gp).ne'
  let M := baseLadder (.inr ep)
  have h314 := (lemma_3_14a L M (baseΩ_zero a) hT0 hnz).2
  have hmu : muOp stdΩ (baseΩ a) a = (ω : O) ^ γ := by
    simpa only [muBase, baseΩ_one] using wilken_mu_at_shifted_veblen gp gΓ eg
  have low : limPart γ < baseΩ a 0 := by
    rw [baseΩ_zero]
    exact (Ordinal.mul_div_le γ ω).trans_lt
      ((lt_veblen_zero_of_lt_gamma0 gΓ).trans_le (veblen_le_veblen_iff_right.2 zero_le))
  have hrho : rhoOp (baseΩ a) (muOp stdΩ (baseΩ a) a) = a * γ := by
    rw [hmu]
    unfold rhoOp
    rw [baseΩ_zero, mu_log_pow, chi_of_lt low, Nat.cast_zero, Ordinal.sub_zero, limPart_add_mod]
  refine ⟨hT0, harg0, hargD, hargE, ?_⟩
  rw [h314, hrho]

/-- At every successor-shifted binary Veblen ordinal `a = φ(γ, veblenShift γ (s + 1)) < Γ₀`
(`0 < γ < Γ₀`), `zetaDeg stdΩ a = 0` and `lambdaOp stdΩ (baseΩ a) a = a * γ`. -/
theorem wilken_lambda_at_succ_shifted_veblen {γ s : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ (s + 1)) < Γ₀) :
    let a := veblen γ (veblenShift γ (s + 1))
    zetaDeg stdΩ a = 0 ∧ lambdaOp stdΩ (baseΩ a) a = a * γ := by
  intro a
  obtain ⟨_, _, _, hE, hlam⟩ := wilken_lambda_at_shifted_veblen gp gΓ eg
  have hz : zetaDeg stdΩ a = 0 := by
    have hlog : logend (s + 1) = 0 := logend_add_one s
    have h1 := logend_eq_zero_iff.1 hlog
    rcases h1 with h0 | hlast
    · exact ((zero_lt_one.trans_le le_add_self).ne' h0).elim
    · exact zetaDeg_eq_zero_iff.2 (Or.inr (Or.inr (hE.symm ▸ hlast)))
  exact ⟨hz, by rw [hlam, hz, add_zero]⟩

/-- At every `ω`-shifted binary Veblen ordinal `a = φ(γ, ω)` (`0 < γ < Γ₀`),
`zetaDeg stdΩ a = 1` and `lambdaOp stdΩ (baseΩ a) a = a * γ + 1`. -/
theorem wilken_lambda_at_omega_shifted_veblen {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀) :
    let a := veblen γ ω
    zetaDeg stdΩ a = 1 ∧ lambdaOp stdΩ (baseΩ a) a = a * γ + 1 := by
  intro a
  have hω_lt_v0 : (ω : O) < veblen γ 0 := by
    have hE : IsEps (veblen γ 0) := veblen_isEps_of_pos gp
    calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one ω).symm
      _ < (ω : O) ^ veblen γ 0 := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps hE)
      _ = veblen γ 0 := hE
  have hsh : veblenShift γ ω = ω := veblenShift_eq_self_of_lt_veblen_zero hω_lt_v0
  have eg : veblen γ (veblenShift γ ω) < Γ₀ := by
    rw [hsh]
    exact veblen_lt_gamma0_of_lt gΓ omega0_lt_gamma0_local
  obtain ⟨hT0, _, hD, hE, hlam⟩ := wilken_lambda_at_shifted_veblen gp gΓ eg
  rw [hsh] at hT0 hD hE hlam
  have hsup : argE stdΩ a < supBelow stdΩ (argD stdΩ a) (argE stdΩ a) := by
    rw [hD, hE]
    have h0_lt : (0 : O) < ω := omega0_pos
    have h0_mem : thetaLim stdΩ 0 (stdΩ 1 * γ + 0) ≤ supBelow stdΩ (stdΩ 1 * γ) ω := by
      unfold supBelow
      exact le_csSup Ordinal.bddAbove_of_small ⟨0, h0_lt, rfl⟩
    have h0_eq : thetaLim stdΩ 0 (stdΩ 1 * γ + 0) = veblen γ 0 := by
      have L := stdLadder
      have sq : bigTheta stdΩ 2 2 1 = stdΩ 1 * stdΩ 1 := by
        rw [bigTheta_top (Ω := stdΩ) (n := 2) (k := 2) (j := 1) (by omega)]
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [theta_zero (by omega) L, theta_std_two_one_Omega1]
      have d2 : stdΩ 1 * γ + 0 < thetaSup stdΩ 2 1 := by
        rw [add_zero]
        exact ((Ordinal.isNormal_mul_right (L.pos 1)).strictMono
          (gΓ.trans gamma0_lt_stdΩ_one)).trans (sq ▸ lt_thetaSup (n := 2) (j := 1) L (by decide) 2)
      rw [thetaLim_eq L (by decide) d2, theta_std_two_zero_veblen _ gΓ _ (L.pos 1), veblenShift_zero]
    exact hω_lt_v0.trans_le (h0_eq ▸ h0_mem)
  have hlogω : logend (ω : O) = 1 := by
    simpa only [opow_one] using mu_log_pow (1 : O)
  have hz : zetaDeg stdΩ a = 1 := by
    have h1 := zetaDeg_eq stdLadder hT0
    rw [if_pos hsup, hE, hlogω] at h1
    exact h1
  refine ⟨hz, ?_⟩
  rw [hlam, hz]

/-! ### Section 3: Exact Repaired-Wilken `trackingPair` and Global Wall `(trackingPair [] a).total` -/

private theorem same_scope_base_pair {a : O} (E : IsEps a) (H : a ≤ towerID 1) :
    trackingPair [a] a = (a, 0) := by
  let S := singletonScope a E (eps_first_sector_bho_inf H)
  let s : State primaryBlock := ⟨S.stack, a, S.legal, stack_base_cap S.legal, lt_infOp (.inr E)⟩
  have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
  exact F.trans (repaired_singleton_base E H s rfl rfl)

private theorem same_scope_one_pair {a : O} (E : IsEps a) (H : a ≤ towerID 1) :
    trackingPair [a] 1 = (1, 0) := by
  let S := singletonScope a E (eps_first_sector_bho_inf H)
  have h1a : (1 : O) < a := one_lt_of_eps E
  let s : State primaryBlock :=
    ⟨S.stack, 1, S.legal, h1a.le.trans (stack_base_cap S.legal), h1a.trans (lt_infOp (.inr E))⟩
  have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
  exact F.trans (repaired_singleton_one E s rfl rfl)

/-- Exact repaired-Wilken `trackingPair [a] (a * (r + 1))` whenever `a * (r + 1) ≤ lambdaOp`. -/
private theorem repaired_ray_nat_mul {a : O} (E : IsEps a) (H : a ≤ towerID 1) (r : ℕ)
    (hcap : a * ((r + 1 : ℕ) : O) ≤ lambdaOp stdΩ (baseΩ a) a) :
    trackingPair [a] (a * ((r + 1 : ℕ) : O)) = (a * ((r + 1 : ℕ) : O), 0) := by
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  let S := singletonScope a E ai
  have hS : S.stack.cap = lambdaOp stdΩ (baseΩ a) a := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = _
    rw [primary_floor, baseΩ_one]
  have ap : 0 < a := (one_lt_of_eps E).pos
  have Pa : IsAddPrincipal a := epsP₁₉ E
  have hinf : lambdaOp stdΩ (baseΩ a) a < infOp a := by
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  have valOf {x : O} (hx : x ≤ lambdaOp stdΩ (baseΩ a) a) : ValidKappa [a] x :=
    Or.inr ⟨S, by simp, Or.inl ⟨by change x ≤ S.stack.cap; rwa [hS], hx.trans_lt hinf⟩⟩
  induction r with
  | zero => simpa using same_scope_base_pair E H
  | succ r ih =>
    have hle_prev : a * ((r + 1 : ℕ) : O) ≤ lambdaOp stdΩ (baseΩ a) a :=
      (mul_le_mul_right (by exact_mod_cast Nat.le_succ (r + 1)) a).trans hcap
    have sum : a + a * ((r + 1 : ℕ) : O) = a * ((r + 1 + 1 : ℕ) : O) := by
      calc a + a * ((r + 1 : ℕ) : O) = a * (1 + ((r + 1 : ℕ) : O)) := by rw [mul_add, mul_one]
        _ = a * ((r + 1 + 1 : ℕ) : O) := by rw [← Nat.cast_one, ← Nat.cast_add]; congr 2; omega
    have F := public_same_principal_band_sum Pa (mul_pos ap (by exact_mod_cast Nat.succ_pos r))
      (sum.trans_lt ((isNormal_mul_right ap).strictMono (natCast_lt_omega0 _)))
      (valOf (sum.trans_le hcap))
    rw [← sum, F, same_scope_base_pair E H, ih hle_prev]
    simp only [Pair.total, add_zero, sum]

/-- Exact repaired-Wilken `trackingPair [a] (a * (r + 1) + 1)` whenever `a * (r + 1) + 1 ≤ lambdaOp`. -/
private theorem repaired_ray_nat_mul_add_one {a : O} (E : IsEps a) (H : a ≤ towerID 1) (r : ℕ)
    (hcap : a * ((r + 1 : ℕ) : O) + 1 ≤ lambdaOp stdΩ (baseΩ a) a) :
    trackingPair [a] (a * ((r + 1 : ℕ) : O) + 1) = (a * ((r + 1 : ℕ) : O) + 1, 0) := by
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  let S := singletonScope a E ai
  have hS : S.stack.cap = lambdaOp stdΩ (baseΩ a) a := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = _
    rw [primary_floor, baseΩ_one]
  have a1 : 1 < a := one_lt_of_eps E
  have ap : 0 < a := a1.pos
  have Pa : IsAddPrincipal a := epsP₁₉ E
  have hinf : lambdaOp stdΩ (baseΩ a) a < infOp a := by
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E a1 ai
  have valOf {x : O} (hx : x ≤ lambdaOp stdΩ (baseΩ a) a) : ValidKappa [a] x :=
    Or.inr ⟨S, by simp, Or.inl ⟨by change x ≤ S.stack.cap; rwa [hS], hx.trans_lt hinf⟩⟩
  induction r with
  | zero =>
    have hlt : a + 1 < a * ω := by
      have h1 : a + 1 < a + a := (add_lt_add_iff_left a).2 a1
      have h2 : a + a = a * ((2 : ℕ) : O) := by
        rw [show ((2 : ℕ) : O) = 1 + 1 by norm_num, mul_add, mul_one]
      exact h1.trans (h2.symm ▸ (isNormal_mul_right ap).strictMono (natCast_lt_omega0 2))
    have hcap' : a + 1 ≤ lambdaOp stdΩ (baseΩ a) a := by simpa using hcap
    have F := public_same_principal_band_sum Pa zero_lt_one hlt (valOf hcap')
    have hres : trackingPair [a] (a + 1) = (a + 1, 0) := by
      rw [F, same_scope_base_pair E H, same_scope_one_pair E H]
      simp only [Pair.total, add_zero]
    simpa using hres
  | succ r ih =>
    have hle_prev : a * ((r + 1 : ℕ) : O) + 1 ≤ lambdaOp stdΩ (baseΩ a) a :=
      (add_le_add_left (mul_le_mul_right (by exact_mod_cast Nat.le_succ (r + 1)) a) 1).trans hcap
    have sum : a + (a * ((r + 1 : ℕ) : O) + 1) = a * ((r + 1 + 1 : ℕ) : O) + 1 := by
      rw [← add_assoc]
      congr 1
      calc a + a * ((r + 1 : ℕ) : O) = a * (1 + ((r + 1 : ℕ) : O)) := by rw [mul_add, mul_one]
        _ = a * ((r + 1 + 1 : ℕ) : O) := by rw [← Nat.cast_one, ← Nat.cast_add]; congr 2; omega
    have hlt : a + (a * ((r + 1 : ℕ) : O) + 1) < a * ω := by
      rw [sum]
      have h1 : a * ((r + 1 + 1 : ℕ) : O) + 1 < a * ((r + 1 + 1 : ℕ) : O) + a :=
        (add_lt_add_iff_left _).2 a1
      have h2 : a * ((r + 1 + 1 : ℕ) : O) + a = a * ((r + 1 + 1 + 1 : ℕ) : O) := by
        rw [← mul_add_one, ← Nat.cast_succ]
      exact h1.trans (h2.symm ▸ (isNormal_mul_right ap).strictMono (natCast_lt_omega0 _))
    have hpos : 0 < a * ((r + 1 : ℕ) : O) + 1 := zero_lt_one.trans_le le_add_self
    have F := public_same_principal_band_sum Pa hpos hlt (valOf (sum.trans_le hcap))
    rw [← sum, F, same_scope_base_pair E H, ih hle_prev]
    simp only [Pair.total, add_zero, sum]

/-- Exact repaired-Wilken `trackingPair` and global wall `(trackingPair [] a).total` at every
successor-shifted `a = φ(n + 2, veblenShift (n + 2) (s + 1)) < φ(n + 3, 0)`. -/
theorem finite_band_succ_repaired_wall {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {s : O}
    (ha : veblen ((n + 2 : ℕ) : O) (veblenShift ((n + 2 : ℕ) : O) (s + 1)) < forkBase (n + 2)) :
    let m : O := ((n + 2 : ℕ) : O)
    let a := veblen m (veblenShift m (s + 1))
    trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * m, 0) ∧
    (trackingPair [] a).total = a * (ω : O) ^ m + a * m := by
  intro m a
  have mp : (0 : O) < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos (n + 1)
  have mΓ : m < Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have aΓ : a < Γ₀ := ha.trans (forkBase_lt_gamma (n + 2))
  have E : IsEps a := veblen_isEps_of_pos mp
  have H : a ≤ towerID 1 := aΓ.le.trans gamma0_le_towerID_one
  have I : a < infOp 1 := eps_first_sector_bho_inf H
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  obtain ⟨_, hlam⟩ := wilken_lambda_at_succ_shifted_veblen mp mΓ aΓ
  have hpair : trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * m, 0) := by
    rw [hlam]
    exact repaired_ray_nat_mul E H (n + 1) hlam.ge
  obtain ⟨_, _, hMval, hM, hN, hnu⟩ := finite_band_mu_exact hR (n + 1) ha
  have hmu_eq : muBase 1 a = (ω : O) ^ m := hM.symm.trans hMval
  have h1m : (1 : O) < (ω : O) ^ m :=
    (opow_zero (ω : O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 mp)
  have hnu_top : fixedOps.nu [a] (muBase 1 a) = a * (ω : O) ^ m := by
    rw [← hM, ← hN (muVal R a) le_rfl]
    exact hnu
  have htot : (trackingPair [] a).total = a * (ω : O) ^ m + a * m := by
    rw [global_epsilon_wall_formula E I (hmu_eq.symm ▸ h1m), KF, hnu_top, hpair, ← add_assoc]
    have hP : IsPrincipal (· + ·) (a * (ω : O) ^ m) := by
      have : a * (ω : O) ^ m = (ω : O) ^ (a + m) := by rw [opow_add, E]
      rw [this]; exact isPrincipal_add_omega0_opow _
    have hlt : a < a * (ω : O) ^ m :=
      (mul_one a).symm.trans_lt (mul_lt_mul_of_pos_left h1m (one_lt_of_eps E).pos)
    rw [hP.add_eq_right hlt]
    simp only [Pair.total, add_zero]
  exact ⟨hpair, htot⟩

/-- Exact repaired-Wilken `trackingPair` and global wall `(trackingPair [] a).total` at every
`ω`-shifted `a = φ(n + 2, ω)` (`n : ℕ`): `zetaDeg = 1`, `lambdaOp = a * (n + 2) + 1`, and
`(trackingPair [] a).total = a * ω ^ (n + 2) + a * (n + 2) + 1`. -/
theorem finite_band_omega_repaired_wall {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let m : O := ((n + 2 : ℕ) : O)
    let a := veblen m ω
    trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * m + 1, 0) ∧
    (trackingPair [] a).total = a * (ω : O) ^ m + a * m + 1 := by
  intro m a
  have mp : (0 : O) < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos (n + 1)
  have mΓ : m < Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have hω_lt_fb : (ω : O) < forkBase (n + 1) := by
    have E0 : IsEps (forkBase (n + 1)) := veblen_isEps_of_pos mp
    calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one ω).symm
      _ < (ω : O) ^ forkBase (n + 1) := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps E0)
      _ = forkBase (n + 1) := E0
  have aΓ : a < Γ₀ := veblen_lt_gamma0_of_lt mΓ omega0_lt_gamma0_local
  have E : IsEps a := veblen_isEps_of_pos mp
  have H : a ≤ towerID 1 := aΓ.le.trans gamma0_le_towerID_one
  have I : a < infOp 1 := eps_first_sector_bho_inf H
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  obtain ⟨_, hlam⟩ := wilken_lambda_at_omega_shifted_veblen mp mΓ
  have hpair : trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * m + 1, 0) := by
    rw [hlam]
    exact repaired_ray_nat_mul_add_one E H (n + 1) hlam.ge
  obtain ⟨_, _, hMval, hM, hN, hnu⟩ := finite_band_unshifted_mu_exact hR (n + 1) hω_lt_fb
  have hmu_eq : muBase 1 a = (ω : O) ^ m := hM.symm.trans hMval
  have h1m : (1 : O) < (ω : O) ^ m :=
    (opow_zero (ω : O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 mp)
  have hnu_top : fixedOps.nu [a] (muBase 1 a) = a * (ω : O) ^ m := by
    rw [← hM, ← hN (muVal R a) le_rfl]
    exact hnu
  have htot : (trackingPair [] a).total = a * (ω : O) ^ m + a * m + 1 := by
    rw [global_epsilon_wall_formula E I (hmu_eq.symm ▸ h1m), KF, hnu_top, hpair, ← add_assoc]
    have hP : IsPrincipal (· + ·) (a * (ω : O) ^ m) := by
      have : a * (ω : O) ^ m = (ω : O) ^ (a + m) := by rw [opow_add, E]
      rw [this]; exact isPrincipal_add_omega0_opow _
    have hlt : a < a * (ω : O) ^ m :=
      (mul_one a).symm.trans_lt (mul_lt_mul_of_pos_left h1m (one_lt_of_eps E).pos)
    rw [hP.add_eq_right hlt]
    simp only [Pair.total, add_zero, add_assoc]
  exact ⟨hpair, htot⟩

/-! ### Section 4: Native Terminal Wall Lower Bounds & Unified Band Comparisons -/

/-- Uniform native terminal wall lower bound across every principal finite band:
for every `n : ℕ` and every `t : O` with `a := φ(n + 1, veblenShift (n + 1) t) < φ(n + 2, 0)`,
`a * ω ^ (n + 1) + a * (n + 1) ≤ lh2 R (nuVal R a (muVal R a)) ≤ lhVal a`. -/
theorem finite_band_native_wall_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {t : O}
    (ha : veblen ((n + 1 : ℕ) : O) (veblenShift ((n + 1 : ℕ) : O) t) < forkBase (n + 1)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m (veblenShift m t)
    a * (ω : O) ^ m + a * m ≤ lh2 R (nuVal R a (muVal R a)) ∧
    lh2 R (nuVal R a (muVal R a)) ≤ lhVal a := by
  intro m a
  have mp : (0 : O) < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
  have aΓ : a < Γ₀ := ha.trans (forkBase_lt_gamma (n + 1))
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : IsEps a := veblen_isEps_of_pos mp
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have ap : 0 < a := a1.pos
  have ma : m < a := (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self E)
  obtain ⟨K, _, M, _, _, hnu⟩ := finite_band_mu_exact hR n ha
  let ξ : O := (ω : O) ^ m
  have hN := nuVal_mem_nuSet hR a1 aA ai M.ge
  let top := a * ξ + a * m
  have hnu' : nuVal R a ξ = a * ξ := by
    have h1 := hnu
    rw [M] at h1
    exact h1
  have hlow : top ≤ lhVal a := by
    have H := terminal_cap_floor hR aA E ma M.symm
    unfold terminalCap at H
    have L := (chart_adjunction hR aA E hN.1.2).2 H
    change liftChart R a (nuVal R a ξ) (a * m) ≤ lhVal a at L
    rw [← add_zero (a * m), lift_mul_add ap, kappaVal_zero hR, add_zero, K] at L
    simpa only [top, hnu'] using L
  have hbar : top ∈ blockJBar R a ξ := by
    rw [blockJBar, M, if_neg (lt_irrefl _)]
    exact ⟨hnu'.symm ▸ le_self_add, hlow⟩
  have hr2 : R 2 (nuVal R a ξ) top :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai M.ge).2
      ⟨hbar, dvd_add (by rw [K]; exact dvd_mul_right a ξ) (by rw [K]; exact dvd_mul_right a m)⟩
  have hlh2_ge : top ≤ lh2 R (nuVal R a (muVal R a)) := by
    rw [M]
    exact (isLhK_two_lh2_of_mem_compI hR aA hN.1).2 top hr2
  have hlh2_le : lh2 R (nuVal R a (muVal R a)) ≤ lhVal a :=
    (nuVal_le_lh2_le_lhVal hR a1 aA ai (ξ := muVal R a) le_rfl).2.1
  exact ⟨hlh2_ge, hlh2_le⟩

/-- **Unified Comparison at All Successor-Shifted Binary Veblen Anchors `φ(n + 2, veblenShift (n + 2) (s + 1)) < φ(n + 3, 0)`:**
exact `κ`, exact `μ = ω ^ (n + 2)`, full common-domain `ν`, exact `zetaDeg = 0`, exact
`lambdaOp = a * (n + 2)`, exact repaired-Wilken `(trackingPair [] a).total = a * ω ^ (n + 2) + a * (n + 2)`,
and `(trackingPair [] a).total ≤ lh2 R (nuVal R a (muVal R a)) ≤ lhVal a`. -/
theorem finite_band_succ_comparison {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {s : O}
    (ha : veblen ((n + 2 : ℕ) : O) (veblenShift ((n + 2 : ℕ) : O) (s + 1)) < forkBase (n + 2)) :
    let m : O := ((n + 2 : ℕ) : O)
    let a := veblen m (veblenShift m (s + 1))
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    zetaDeg stdΩ a = 0 ∧
    lambdaOp stdΩ (baseΩ a) a = a * m ∧
    (trackingPair [] a).total = a * (ω : O) ^ m + a * m ∧
    (trackingPair [] a).total ≤ lh2 R (nuVal R a (muVal R a)) ∧
    lh2 R (nuVal R a (muVal R a)) ≤ lhVal a := by
  intro m a
  have mp : (0 : O) < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos (n + 1)
  have mΓ : m < Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have aΓ : a < Γ₀ := ha.trans (forkBase_lt_gamma (n + 2))
  obtain ⟨_, hK, hMval, hM, hN, _⟩ := finite_band_mu_exact hR (n + 1) ha
  obtain ⟨hz, hlam⟩ := wilken_lambda_at_succ_shifted_veblen mp mΓ aΓ
  obtain ⟨_, htot⟩ := finite_band_succ_repaired_wall hR n ha
  obtain ⟨hlo, hle⟩ := finite_band_native_wall_lower hR (n + 1) ha
  exact ⟨hK, hMval, hM, hN, hz, hlam, htot, htot.symm ▸ hlo, hle⟩

/-- Concrete specialization at every finite-indexed `a = φ(n + 2, k + 1)` (`n, k : ℕ`). -/
theorem finite_band_nat_succ_comparison {R : Rows} (hR : presents (· ≤ 2) false R) (n k : ℕ) :
    let m : O := ((n + 2 : ℕ) : O)
    let a := veblen m ((k + 1 : ℕ) : O)
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    zetaDeg stdΩ a = 0 ∧
    lambdaOp stdΩ (baseΩ a) a = a * m ∧
    (trackingPair [] a).total = a * (ω : O) ^ m + a * m ∧
    (trackingPair [] a).total ≤ lh2 R (nuVal R a (muVal R a)) ∧
    lh2 R (nuVal R a (muVal R a)) ≤ lhVal a := by
  have hk_lt : ((k + 1 : ℕ) : O) < forkBase (n + 1) :=
    (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self
      (veblen_isEps_of_pos (by exact_mod_cast Nat.succ_pos (n + 1))))
  have hsh : veblenShift ((n + 2 : ℕ) : O) ((k : O) + 1) = ((k + 1 : ℕ) : O) := by
    rw [← Nat.cast_succ]
    exact veblenShift_eq_self_of_lt_veblen_zero hk_lt
  have hlt_fb : forkBase (n + 1) < forkBase (n + 2) := by
    have h0 : (0 : O) < forkBase (n + 2) := (one_lt_of_eps (veblen_isEps_of_pos
      (by exact_mod_cast Nat.succ_pos (n + 2)))).pos
    exact veblen_lt_forkBase_succ_of_lt h0
  have ha : veblen ((n + 2 : ℕ) : O) (veblenShift ((n + 2 : ℕ) : O) ((k : O) + 1)) < forkBase (n + 2) := by
    rw [hsh]
    exact veblen_lt_forkBase_succ_of_lt (hk_lt.trans hlt_fb)
  have H := finite_band_succ_comparison hR n ha
  simpa only [hsh] using H

/-- **Unified Comparison at Every `ω`-Shifted Binary Veblen Anchor `a = φ(n + 2, ω)` (`n : ℕ`):**
exact `κ`, exact `μ = ω ^ (n + 2)`, full common-domain `ν`, exact `zetaDeg = 1`, exact
`lambdaOp = a * (n + 2) + 1`, exact repaired-Wilken `(trackingPair [] a).total = a * ω ^ (n + 2) + a * (n + 2) + 1`,
and `a * ω ^ (n + 2) + a * (n + 2) ≤ lh2 R (nuVal R a (muVal R a)) ≤ lhVal a`. -/
theorem finite_band_omega_comparison {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let m : O := ((n + 2 : ℕ) : O)
    let a := veblen m ω
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    zetaDeg stdΩ a = 1 ∧
    lambdaOp stdΩ (baseΩ a) a = a * m + 1 ∧
    (trackingPair [] a).total = a * (ω : O) ^ m + a * m + 1 ∧
    a * (ω : O) ^ m + a * m ≤ lh2 R (nuVal R a (muVal R a)) ∧
    lh2 R (nuVal R a (muVal R a)) ≤ lhVal a := by
  intro m a
  have mp : (0 : O) < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos (n + 1)
  have mΓ : m < Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have hω_lt_fb : (ω : O) < forkBase (n + 1) := by
    have E0 : IsEps (forkBase (n + 1)) := veblen_isEps_of_pos mp
    calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one ω).symm
      _ < (ω : O) ^ forkBase (n + 1) := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps E0)
      _ = forkBase (n + 1) := E0
  have hsh : veblenShift m ω = ω := veblenShift_eq_self_of_lt_veblen_zero hω_lt_fb
  have hlt_fb : forkBase (n + 1) < forkBase (n + 2) := by
    have h0 : (0 : O) < forkBase (n + 2) := (one_lt_of_eps (veblen_isEps_of_pos
      (by exact_mod_cast Nat.succ_pos (n + 2)))).pos
    exact veblen_lt_forkBase_succ_of_lt h0
  have ha : veblen m (veblenShift m ω) < forkBase (n + 2) := by
    rw [hsh]
    exact veblen_lt_forkBase_succ_of_lt (hω_lt_fb.trans hlt_fb)
  obtain ⟨_, hK, hMval, hM, hN, _⟩ := finite_band_unshifted_mu_exact hR (n + 1) hω_lt_fb
  obtain ⟨hz, hlam⟩ := wilken_lambda_at_omega_shifted_veblen mp mΓ
  obtain ⟨_, htot⟩ := finite_band_omega_repaired_wall hR n
  obtain ⟨hlo, hle⟩ := finite_band_native_wall_lower hR (n + 1) ha
  rw [hsh] at hlo hle
  exact ⟨hK, hMval, hM, hN, hz, hlam, htot, hlo, hle⟩

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ 2) = ω ^ 2 + 2` (`by decide`). -/
theorem r1calc_endpoint_omegaSq :
    endpoint (.oadd nTwo.val 1 .zero) = .oadd nTwo.val 1 nTwo.val := by
  decide

/-- Below `ε₀`: `endpoint (ω ^ 3) = ω ^ 3 + 3` (`by decide`). -/
theorem r1calc_endpoint_omegaCube :
    endpoint (.oadd nThree.val 1 .zero) = .oadd nThree.val 1 nThree.val := by
  decide

/-- Below `ε₀`: `ω ^ 2 ≤₁ ω ^ 2 + 2` (`by decide`). -/
theorem r1calc_interval_omegaSq_at_wall :
    intervalCheck ⟨.oadd nTwo.val 1 .zero, by decide⟩
      ⟨.oadd nTwo.val 1 nTwo.val, by decide⟩ = true := by
  decide

/-- Below `ε₀`: `¬ (ω ^ 2 ≤₁ ω ^ 2 + 3)` (`by decide`). -/
theorem r1calc_interval_omegaSq_past_wall :
    intervalCheck ⟨.oadd nTwo.val 1 .zero, by decide⟩
      ⟨.oadd nTwo.val 1 nThree.val, by decide⟩ = false := by
  decide

end R1CalculatorChecks

end

#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.veblenShift_eq_self_of_lt_veblen_zero
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.veblen_lt_forkBase_succ_of_lt
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.finite_band_mu_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.finite_band_unshifted_mu_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.wilken_lambda_at_shifted_veblen
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.wilken_lambda_at_succ_shifted_veblen
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.wilken_lambda_at_omega_shifted_veblen
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.finite_band_succ_repaired_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.finite_band_omega_repaired_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.finite_band_native_wall_lower
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.finite_band_succ_comparison
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.finite_band_nat_succ_comparison
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.finite_band_omega_comparison
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.r1calc_endpoint_omegaSq
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.r1calc_endpoint_omegaCube
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.r1calc_interval_omegaSq_at_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands.r1calc_interval_omegaSq_past_wall

end LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands
