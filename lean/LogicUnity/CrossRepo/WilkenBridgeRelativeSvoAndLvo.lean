import LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero
import LogicUnity.CrossRepo.HeightThetaSvo
import R1Calculator

/-!
# WILKEN-BRIDGE & HEIGHT: All-Base Level-1 Collapse (`Ω₁^Ω₁`), Relative Power Spine `relSvoStep τ` / `relSVO τ` / `relLVO τ`, Exact `muBase τ`, and Coupled `RelStops` Bridge

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) and Queue #1 (**HEIGHT**, `C = W`, `Stops` & `Rich`)
beyond `WilkenBridgeRelativeGammaZero` (all-base `relGammaZero τ = ϑ₀(Ω₁²)`) to:

1. **All-Base Level-1 Collapse (`thetaLim Ω 1`) up to `Ω₁ ^ Ω₁` and `bigTheta Ω 2 3`:**
   - `opow_lt_Omega_succ`: for any `L : Ladder Ω`, `Ω (m + 1)` is closed under ordinal exponentiation.
   - `theta_two_one_formula_of_ladder`: for any `L : Ladder Ω` and `η < Ω 1 * Ω 1`,
     `theta Ω 2 1 η = Ω 1 ^ (1 + η / Ω 1) * ω ^ (η % Ω 1)`.
   - `thetaLim_one_mul_add_of_ladder`, `thetaLim_one_mul_nat_of_ladder`,
     `thetaLim_one_mul_omega_of_ladder`, `thetaLim_one_sq_of_ladder`:
     exact `thetaLim Ω 1` evaluation up to `thetaLim Ω 1 (Ω 1 * Ω 1) = Ω 1 ^ Ω 1`.
   - `bigTheta_two_three_one_eq_of_ladder`: `bigTheta Ω 2 3 1 = Ω 1 ^ Ω 1`.
   - `bigTheta_two_three_zero_eq_of_ladder`: `bigTheta Ω 2 3 0 = thetaLim Ω 0 (Ω 1 ^ Ω 1)`.
   - `opow_Omega1_lt_nest21_of_ladder` & `opow_Omega1_lt_thetaLimSup_of_ladder`:
     `Ω 1 ^ Ω 1 < nest Ω 2 1 < thetaLimSup Ω 1`.

2. **All-Base Relative Landmarks `relSvoStep τ`, `relSVO τ`, `relLVO τ` (`∀ τ ∈ E₁`):**
   - `relSvoStep τ d := thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ ((d + 1 : ℕ) : O))`
     (with `relSvoStep 1 d = svoStep d`, `relSvoStep τ 1 = relGammaZero τ`).
   - `relSVO τ := thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ (ω : O))`
     (with `relSVO 1 = smallVeblenOrdinal`).
   - `relLVO τ := thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ baseΩ τ 1) = bigTheta (baseΩ τ) 2 3 0`.
   - Strict all-base placement chain:
     `relGammaZero τ < relSvoStep τ 2 < ... < relSVO τ < relLVO τ < relTowerID τ 1 < infOp τ`,
     all epsilon numbers.

3. **Exact All-Base `muBase τ` Across the Entire Relative Power Spine, at `relSVO τ`, and at `relLVO τ`:**
   - `baseΩ_one_eq_of_le_lt`: for `τ ≤ a < baseΩ τ 1`, `baseΩ a 1 = baseΩ τ 1`.
   - `IT_omega1_mul_of_lt`: for every `τ ∈ E₁`, epsilon `a ∈ (τ, infOp τ)`, and `γ < a`,
     `∃ n, IT (baseΩ τ) (baseΩ a) n (baseΩ τ 1 * γ) (a * γ)`.
   - `muBase_relPower_succ`: for `a = thetaLim (baseΩ τ) 0 (Ω₁ ^ (1 + (β + 1)))` with `β + 1 < a`,
     `muBase τ a = ω ^ (a ^ (β + 1) + 1)`.
   - `muBase_relPower_limit`: for limit `γ < a = thetaLim (baseΩ τ) 0 (Ω₁ ^ γ)`,
     `muBase τ a = ω ^ (a ^ γ) = a ^ (a ^ γ)`.
   - `muBase_relSvoStep_succ`: for every `τ ∈ E₁` and `k : ℕ`,
     `muBase τ (relSvoStep τ (k + 1)) = ω ^ ((relSvoStep τ (k + 1)) ^ (k + 1) + 1) = (relSvoStep τ (k + 1)) ^ ((relSvoStep τ (k + 1)) ^ k) * ω`.
   - `muBase_relSVO`: for every `τ ∈ E₁`,
     `muBase τ (relSVO τ) = ω ^ ((relSVO τ) ^ ω) = (relSVO τ) ^ ((relSVO τ) ^ ω)`.
   - `muBase_relLVO`: for every `τ ∈ E₁`,
     `muBase τ (relLVO τ) = ω ^ ((relLVO τ) ^ (relLVO τ) + 1) = (relLVO τ) ^ ((relLVO τ) ^ (relLVO τ)) * ω`.

4. **Unconditional `< nextEps` Bounds & Conditional Coupled `firstIndex τ p 1` / `RelStops τ` Bridge:**
   - Unconditional: `muBase τ a < nextEps a` at `relSvoStep τ (k + 1)`, `relSVO τ`, and `relLVO τ`
     for every `τ ∈ E₁`.
   - Conditional on `relMuAt τ ≤ muBase τ` (explicitly labeled conditional):
     `relSVO_le_firstIndex_one_of_relMuAt_le_muBase`,
     `relSVO_lt_firstIndex_one_of_relMuAt_le_muBase`,
     `relLVO_le_firstIndex_one_of_relMuAt_le_muBase`, and
     `relLVO_lt_firstIndex_one_of_relMuAt_le_muBase`
     (giving `relKappa τ = id` and `RelStops τ` at `relSVO τ`, `nextEps (relSVO τ)`, `relLVO τ`,
     and `nextEps (relLVO τ)`).

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open DotAnswerCoreWall (O)
open RnCarlson2016Part1Sec2 (AddIndec)
open RelativeKappaWallRecurrence (relKappa relLh)
open DotLinkSixCanonicalChains (firstIndex)
open DotLinkSixRelativeThresholdLeast (relMuAt)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightStopsEpsilonBoundary (RelStops)
open HeightRelBaseWilkenMuTower
  (relTowerID isEps_relTowerID lt_relTowerID relTowerID_lt_infOp
   nest_lt_thetaLimSup_of_ladder thetaSup_eq_thetaLim_nest_of_ladder
   not_sub_nest_of_lt_Omega_one_of_ladder)
open HeightThetaGammaZero (mul_omega_le_of_principal_add)
open HeightThetaSvo (mul_add_div_eq mul_add_mod_eq theta_std_two_zero_opow_nat
  theta_std_two_zero_opow_omega)
open LogicUnity.CrossRepo.FiniteArityVeblen (svoStep)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open Wilken2021W22Witness (theta0_data theta0_argD)
open WilkenBridgeRelativeFirstBand
  (addIndec_of_isE1 relKappa_eq_self_of_eps_le_firstIndex_one
   relLh_lt_nextEps_of_eps_lt_firstIndex_one)
open WilkenBridgeRelativeGammaZero
  (opow_omega_lt_Omega_one mul_lt_Omega_succ
   theta_two_one_lt_Omega1_of_ladder theta_two_one_Omega1_of_ladder
   thetaLim_one_lt_Omega1_of_ladder thetaLim_one_Omega1_of_ladder
   Omega1_sq_lt_nest21_of_ladder Omega1_sq_lt_thetaLimSup_of_ladder
   relGammaZero relGammaZero_spec)
open HeightRelStopsThirdEps (relStops_relKappa_of_isSuccLimit)
open DotLinkSixRelativeChainCut (indexCut index_lt_cut has_before_indexCut)

noncomputable section

/-! ### 1. All-Base Level-1 Collapse (`thetaLim Ω 1`) up to `Ω₁ ^ Ω₁` and `bigTheta Ω 2 3` -/

section AllBaseLevelOneUpToLVO

/-- For any ladder `L : Ladder Ω` and `m : ℕ`, `Ω (m + 1)` is closed under ordinal exponentiation. -/
theorem opow_lt_Omega_succ {Ω : ℕ → O} (L : Ladder Ω) {m : ℕ} {a b : O}
    (ha : a < Ω (m + 1)) (hb : b < Ω (m + 1)) : a ^ b < Ω (m + 1) := by
  have h := isPrincipal_opow_ord (L.regular m).aleph0_le
    (by rw [L.card_ord m]; exact ha)
    (by rw [L.card_ord m]; exact hb)
  simpa [L.card_ord m] using h

theorem Omega1_opow_mul_omega_eq {Ω : ℕ → O} (L : Ladder Ω) (γ α : O) :
    Ω 1 ^ γ * (ω : O) ^ α = (ω : O) ^ (Ω 1 * γ + α) := by
  conv_lhs => rw [← mu_eps_succ L 0]
  rw [← Ordinal.opow_mul, ← Ordinal.opow_add]

theorem isPrincipal_add_Omega1_opow_mul {Ω : ℕ → O} (L : Ladder Ω) (γ α : O) :
    IsPrincipal (· + ·) (Ω 1 ^ γ * (ω : O) ^ α) := by
  rw [Omega1_opow_mul_omega_eq L γ α]
  exact isPrincipal_add_omega0_opow _

/-- For any ladder `L : Ladder Ω` and every `η < Ω 1 * Ω 1`,
`theta Ω 2 1 η = Ω 1 ^ (1 + η / Ω 1) * ω ^ (η % Ω 1)`. -/
theorem theta_two_one_formula_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    ∀ η < Ω 1 * Ω 1, theta Ω 2 1 η = Ω 1 ^ (1 + η / Ω 1) * (ω : O) ^ (η % Ω 1) := by
  intro η hη
  induction η using Ordinal.lt_wf.induction with
  | h η ih =>
    set γ := η / Ω 1
    set α := η % Ω 1
    have hΩ1_pos : (0 : O) < Ω 1 := L.pos 1
    have h1_lt_Ω1 : (1 : O) < Ω 1 := L.one_lt 0
    have hΩ1_lt_Ω2 : Ω 1 < Ω 2 := L.lt_succ 1
    have hη_eq : Ω 1 * γ + α = η := Ordinal.div_add_mod η (Ω 1)
    have hα_lt : α < Ω 1 := Ordinal.mod_lt η hΩ1_pos.ne'
    have hγ_lt : γ < Ω 1 := (Ordinal.lt_mul_iff_div_lt hΩ1_pos.ne').mp hη
    have hval_lt : Ω 1 ^ (1 + γ) * (ω : O) ^ α < Ω 2 :=
      mul_lt_Omega_succ L
        (opow_lt_Omega_succ L hΩ1_lt_Ω2
          (L.principal 2 (h1_lt_Ω1.trans hΩ1_lt_Ω2) (hγ_lt.trans hΩ1_lt_Ω2)))
        ((opow_omega_lt_Omega_one L hα_lt).trans hΩ1_lt_Ω2)
    have hupper : theta Ω 2 1 η ≤ Ω 1 ^ (1 + γ) * (ω : O) ^ α := by
      have hΩ1_le : Ω 1 ≤ Ω 1 ^ (1 + γ) * (ω : O) ^ α := by
        calc Ω 1 = Ω 1 ^ (1 : O) * (ω : O) ^ (0 : O) := by simp
          _ ≤ Ω 1 ^ (1 + γ) * (ω : O) ^ α :=
            mul_le_mul' (Ordinal.opow_le_opow_right hΩ1_pos le_self_add)
              (Ordinal.opow_le_opow_right omega0_pos (zero_le (a := α)))
      have hcl : ∀ x, C Ω 2 1 η (Ω 1 ^ (1 + γ) * (ω : O) ^ α) x →
          x < Ω 1 ^ (1 + γ) * (ω : O) ^ α := by
        intro x hx
        induction hx with
        | lowΩ h => exact h.trans_le hΩ1_le
        | lowβ h => exact h
        | add _ _ ih1 ih2 => exact isPrincipal_add_Omega1_opow_mul L (1 + γ) α ih1 ih2
        | high hm hk _ _ => omega
        | @self ξ hξ _ _ =>
          rw [ih ξ hξ (hξ.trans hη)]
          rw [Omega1_opow_mul_omega_eq L, Omega1_opow_mul_omega_eq L]
          apply (Ordinal.isNormal_opow one_lt_omega0).strictMono
          have hξ_eq : Ω 1 * (ξ / Ω 1) + ξ % Ω 1 = ξ := Ordinal.div_add_mod ξ (Ω 1)
          have hξm : ξ % Ω 1 < Ω 1 := Ordinal.mod_lt ξ hΩ1_pos.ne'
          rcases lt_trichotomy (ξ / Ω 1) γ with hlt | heq | hgt
          · have h1 : 1 + ξ / Ω 1 < 1 + γ := add_lt_add_right hlt 1
            calc Ω 1 * (1 + ξ / Ω 1) + ξ % Ω 1
                < Ω 1 * (1 + ξ / Ω 1) + Ω 1 := add_lt_add_right hξm _
              _ = Ω 1 * (1 + ξ / Ω 1 + 1) := by rw [mul_add_one]
              _ ≤ Ω 1 * (1 + γ) := mul_le_mul_right (Order.add_one_le_of_lt h1) (Ω 1)
              _ ≤ Ω 1 * (1 + γ) + α := le_self_add
          · have hmod : ξ % Ω 1 < α := by
              have : Ω 1 * γ + ξ % Ω 1 < Ω 1 * γ + α := by
                rw [hη_eq, ← heq, hξ_eq]; exact hξ
              exact lt_of_add_lt_add_left this
            rw [heq]
            exact add_lt_add_right hmod _
          · exfalso
            have : η < ξ := by
              calc η = Ω 1 * γ + α := hη_eq.symm
                _ < Ω 1 * γ + Ω 1 := add_lt_add_right hα_lt _
                _ = Ω 1 * (γ + 1) := by rw [mul_add_one]
                _ ≤ Ω 1 * (ξ / Ω 1) := mul_le_mul_right (Order.add_one_le_of_lt hgt) (Ω 1)
                _ ≤ Ω 1 * (ξ / Ω 1) + ξ % Ω 1 := le_self_add
                _ = ξ := hξ_eq
            exact hξ.not_ge this.le
      have hη_lt_val : η < Ω 1 ^ (1 + γ) * (ω : O) ^ α := by
        rcases eq_or_ne γ 0 with hγ0 | hγ0
        · have hηα : η = α := by rw [← hη_eq, hγ0]; simp
          rw [hηα]
          exact hα_lt.trans_le hΩ1_le
        · have h2 : (2 : O) ≤ 1 + γ := by
            have h1γ : (1 : O) ≤ γ := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hγ0)
            simpa [one_add_one_eq_two] using add_le_add_right h1γ 1
          have hsq : Ω 1 * Ω 1 = Ω 1 ^ (2 : O) := by
            rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
          have hone : (1 : O) ≤ (ω : O) ^ α := by
            simpa using Ordinal.opow_le_opow_right omega0_pos (zero_le (a := α))
          calc η < Ω 1 * Ω 1 := hη
            _ = Ω 1 ^ (2 : O) := hsq
            _ ≤ Ω 1 ^ (1 + γ) := Ordinal.opow_le_opow_right hΩ1_pos h2
            _ ≤ Ω 1 ^ (1 + γ) * (ω : O) ^ α := le_mul_of_one_le_right (zero_le (a := _)) hone
      exact theta_le_of_candidate (by omega)
        ⟨hval_lt, fun x hx _ => hcl x hx, Hull.lowβ hη_lt_val⟩
    have hlower : Ω 1 ^ (1 + γ) * (ω : O) ^ α ≤ theta Ω 2 1 η := by
      have hη_lt_Ω2 : η < Ω 2 := hη.trans (mul_lt_Omega_succ L hΩ1_lt_Ω2 hΩ1_lt_Ω2)
      have hθ_lt : theta Ω 2 1 η < Ω 2 := theta_lt_of_lt (by omega) L hη_lt_Ω2
      have hθ_prin : IsPrincipal (· + ·) (theta Ω 2 1 η) := theta_principal (by omega) L
      have hstep : ∀ ξ < η, theta Ω 2 1 ξ < theta Ω 2 1 η := fun ξ hξ =>
        theta_lt_theta (by omega) hξ hθ_lt
          (Hull.lowβ (hξ.trans (lt_theta (by omega) L hη_lt_Ω2)))
          (theta_lt_of_lt (by omega) L (hξ.trans hη_lt_Ω2))
      rcases Ordinal.zero_or_succ_or_isSuccLimit α with hα0 | ⟨α', hα'⟩ | hαlim
      · rw [hα0, Ordinal.opow_zero, mul_one]
        rcases Ordinal.zero_or_succ_or_isSuccLimit γ with hγ0 | ⟨γ', hγ'⟩ | hγlim
        · rw [hγ0, add_zero, Ordinal.opow_one]
          exact Omega_le_theta (by omega) L
        · rw [← hγ', Order.succ_eq_add_one, ← add_assoc, Ordinal.opow_add, Ordinal.opow_one]
          conv_lhs => arg 2; rw [← mu_eps_succ L 0]
          change ((fun x => Ω 1 ^ (1 + γ') * x) ∘ fun x => (ω : O) ^ x) (Ω 1) ≤ _
          rw [((isNormal_mul_right (Ordinal.opow_pos _ hΩ1_pos)).comp
            (Ordinal.isNormal_opow one_lt_omega0)).apply_of_isSuccLimit (L.isSuccLimit 0)]
          refine Ordinal.iSup_le fun ⟨δ, hδ⟩ => ?_
          have hξ_lt : Ω 1 * γ' + δ < η := by
            rw [← hη_eq, hα0, add_zero, ← hγ', Order.succ_eq_add_one, mul_add_one]
            exact add_lt_add_right hδ _
          have h1 := ih (Ω 1 * γ' + δ) hξ_lt (hξ_lt.trans hη)
          rw [mul_add_div_eq hδ, mul_add_mod_eq hδ] at h1
          exact (h1 ▸ hstep _ hξ_lt).le
        · change ((fun x => Ω 1 ^ x) ∘ fun x => 1 + x) γ ≤ _
          rw [((Ordinal.isNormal_opow h1_lt_Ω1).comp
            (isNormal_add_right 1)).apply_of_isSuccLimit hγlim]
          refine Ordinal.iSup_le fun ⟨γ', hγ'⟩ => ?_
          have hξ_lt : Ω 1 * γ' < η := by
            rw [← hη_eq, hα0, add_zero]
            exact mul_lt_mul_of_pos_left hγ' hΩ1_pos
          have h1 := ih (Ω 1 * γ') hξ_lt (hξ_lt.trans hη)
          rw [Ordinal.mul_div_cancel _ hΩ1_pos.ne', Ordinal.mul_mod, Ordinal.opow_zero, mul_one] at h1
          exact (h1 ▸ hstep _ hξ_lt).le
      · rw [← hα', Order.succ_eq_add_one, Ordinal.opow_add _ α' 1, Ordinal.opow_one, ← mul_assoc]
        have hξ_lt : Ω 1 * γ + α' < η := by
          rw [← hη_eq, ← hα', Order.succ_eq_add_one]
          exact add_lt_add_right (lt_add_one α') _
        have hα'_lt : α' < Ω 1 := (Order.lt_succ α').trans (hα'.symm ▸ hα_lt)
        have h1 := ih (Ω 1 * γ + α') hξ_lt (hξ_lt.trans hη)
        rw [mul_add_div_eq hα'_lt, mul_add_mod_eq hα'_lt] at h1
        exact mul_omega_le_of_principal_add hθ_prin (h1 ▸ hstep _ hξ_lt)
      · change ((fun x => Ω 1 ^ (1 + γ) * x) ∘ fun x => (ω : O) ^ x) α ≤ _
        rw [((isNormal_mul_right (Ordinal.opow_pos _ hΩ1_pos)).comp
          (Ordinal.isNormal_opow one_lt_omega0)).apply_of_isSuccLimit hαlim]
        refine Ordinal.iSup_le fun ⟨α', hα'⟩ => ?_
        have hξ_lt : Ω 1 * γ + α' < η := by
          rw [← hη_eq]
          exact add_lt_add_right hα' _
        have hα'_lt : α' < Ω 1 := hα'.trans hα_lt
        have h1 := ih (Ω 1 * γ + α') hξ_lt (hξ_lt.trans hη)
        rw [mul_add_div_eq hα'_lt, mul_add_mod_eq hα'_lt] at h1
        exact (h1 ▸ hstep _ hξ_lt).le
    exact le_antisymm hupper hlower

theorem theta_two_one_mul_add_of_ladder {Ω : ℕ → O} (L : Ladder Ω) {γ α : O}
    (hγ : γ < Ω 1) (hα : α < Ω 1) :
    theta Ω 2 1 (Ω 1 * γ + α) = Ω 1 ^ (1 + γ) * (ω : O) ^ α := by
  have hlt : Ω 1 * γ + α < Ω 1 * Ω 1 := by
    calc Ω 1 * γ + α < Ω 1 * γ + Ω 1 := add_lt_add_right hα _
      _ = Ω 1 * (γ + 1) := by rw [mul_add_one]
      _ < Ω 1 * Ω 1 := mul_lt_mul_of_pos_left (L.add_one_lt hγ) (L.pos 1)
  rw [theta_two_one_formula_of_ladder L _ hlt, mul_add_div_eq hα, mul_add_mod_eq hα]

theorem thetaLim_one_mul_add_of_ladder {Ω : ℕ → O} (L : Ladder Ω) {γ α : O}
    (hγ : γ < Ω 1) (hα : α < Ω 1) :
    thetaLim Ω 1 (Ω 1 * γ + α) = Ω 1 ^ (1 + γ) * (ω : O) ^ α := by
  have hlt : Ω 1 * γ + α < Ω 1 * Ω 1 := by
    calc Ω 1 * γ + α < Ω 1 * γ + Ω 1 := add_lt_add_right hα _
      _ = Ω 1 * (γ + 1) := by rw [mul_add_one]
      _ < Ω 1 * Ω 1 := mul_lt_mul_of_pos_left (L.add_one_lt hγ) (L.pos 1)
  have hdom : Ω 1 * γ + α < dom Ω 2 1 := by
    simpa [dom] using hlt.trans (mul_lt_Omega_succ L (L.lt_succ 1) (L.lt_succ 1))
  rw [thetaLim_eq_of_lt_dom L (by decide : (1 : ℕ) < 2) hdom]
  exact theta_two_one_mul_add_of_ladder L hγ hα

theorem thetaLim_one_mul_of_ladder {Ω : ℕ → O} (L : Ladder Ω) {γ : O} (hγ : γ < Ω 1) :
    thetaLim Ω 1 (Ω 1 * γ) = Ω 1 ^ (1 + γ) := by
  have h := thetaLim_one_mul_add_of_ladder L hγ (L.pos 1)
  simpa only [add_zero, Ordinal.opow_zero, mul_one] using h

theorem thetaLim_one_mul_nat_of_ladder {Ω : ℕ → O} (L : Ladder Ω) (n : ℕ) :
    thetaLim Ω 1 (Ω 1 * (n : O)) = Ω 1 ^ ((n + 1 : ℕ) : O) := by
  have hn : (n : O) < Ω 1 := (Ordinal.natCast_lt_omega0 n).trans (omega0_lt_Omega_succ L)
  rw [thetaLim_one_mul_of_ladder L hn, Nat.cast_add, Nat.cast_one]
  congr 1
  exact_mod_cast Nat.add_comm 1 n

theorem thetaLim_one_mul_omega_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    thetaLim Ω 1 (Ω 1 * ω) = Ω 1 ^ (ω : O) := by
  rw [thetaLim_one_mul_of_ladder L (omega0_lt_Omega_succ L), Ordinal.one_add_omega0]

/-- For any ladder `L : Ladder Ω`, `theta Ω 2 1 (Ω 1 * Ω 1) = Ω 1 ^ Ω 1`. -/
theorem theta_two_one_sq_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    theta Ω 2 1 (Ω 1 * Ω 1) = Ω 1 ^ Ω 1 := by
  have hΩ1_pos : (0 : O) < Ω 1 := L.pos 1
  have h1_lt_Ω1 : (1 : O) < Ω 1 := L.one_lt 0
  have hΩ1_lt_Ω2 : Ω 1 < Ω 2 := L.lt_succ 1
  have hsq_lt : Ω 1 * Ω 1 < Ω 2 := mul_lt_Omega_succ L hΩ1_lt_Ω2 hΩ1_lt_Ω2
  have hval_lt : Ω 1 ^ Ω 1 < Ω 2 := opow_lt_Omega_succ L hΩ1_lt_Ω2 hΩ1_lt_Ω2
  have hsq_lt_val : Ω 1 * Ω 1 < Ω 1 ^ Ω 1 := by
    have h2 : (2 : O) < Ω 1 := (Ordinal.natCast_lt_omega0 2).trans (omega0_lt_Omega_succ L)
    calc Ω 1 * Ω 1 = Ω 1 ^ (2 : O) := by
          rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
      _ < Ω 1 ^ Ω 1 := (Ordinal.isNormal_opow h1_lt_Ω1).strictMono h2
  have hΩ1_le : Ω 1 ≤ Ω 1 ^ Ω 1 := by
    simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right hΩ1_pos h1_lt_Ω1.le
  have hprin : IsPrincipal (· + ·) (Ω 1 ^ Ω 1) := by
    simpa [Ordinal.opow_zero, mul_one] using isPrincipal_add_Omega1_opow_mul L (Ω 1) 0
  have hclosed : ∀ x, C Ω 2 1 (Ω 1 * Ω 1) (Ω 1 ^ Ω 1) x → x < Ω 1 ^ Ω 1 := by
    intro x hx
    induction hx with
    | lowΩ h => exact h.trans_le hΩ1_le
    | lowβ h => exact h
    | add _ _ ih1 ih2 => exact hprin ih1 ih2
    | high hm hk _ _ => omega
    | @self ξ hξ _ _ =>
      rw [theta_two_one_formula_of_ladder L ξ hξ]
      have hγ_lt : ξ / Ω 1 < Ω 1 := (Ordinal.lt_mul_iff_div_lt hΩ1_pos.ne').mp hξ
      have hα_lt : ξ % Ω 1 < Ω 1 := Ordinal.mod_lt ξ hΩ1_pos.ne'
      have h1γ : 1 + ξ / Ω 1 < Ω 1 := L.principal 1 h1_lt_Ω1 hγ_lt
      calc Ω 1 ^ (1 + ξ / Ω 1) * (ω : O) ^ (ξ % Ω 1)
          < Ω 1 ^ (1 + ξ / Ω 1) * Ω 1 :=
            mul_lt_mul_of_pos_left (opow_omega_lt_Omega_one L hα_lt)
              (Ordinal.opow_pos _ hΩ1_pos)
        _ = Ω 1 ^ (1 + ξ / Ω 1 + 1) := by
            rw [Ordinal.opow_add (Ω 1) (1 + ξ / Ω 1) 1, Ordinal.opow_one]
        _ < Ω 1 ^ Ω 1 := (Ordinal.isNormal_opow h1_lt_Ω1).strictMono (L.add_one_lt h1γ)
  have hupper : theta Ω 2 1 (Ω 1 * Ω 1) ≤ Ω 1 ^ Ω 1 :=
    theta_le_of_candidate (by omega) ⟨hval_lt, fun x hx _ => hclosed x hx, Hull.lowβ hsq_lt_val⟩
  have hlower : Ω 1 ^ Ω 1 ≤ theta Ω 2 1 (Ω 1 * Ω 1) := by
    have hθ_lt : theta Ω 2 1 (Ω 1 * Ω 1) < Ω 2 := theta_lt_of_lt (by omega) L hsq_lt
    rw [(Ordinal.isNormal_opow h1_lt_Ω1).apply_of_isSuccLimit (L.isSuccLimit 0)]
    refine Ordinal.iSup_le fun ⟨γ, hγ⟩ => ?_
    have hξ_lt : Ω 1 * γ < Ω 1 * Ω 1 := mul_lt_mul_of_pos_left hγ hΩ1_pos
    have h1 := theta_two_one_mul_add_of_ladder L hγ hΩ1_pos
    simp only [add_zero, Ordinal.opow_zero, mul_one] at h1
    have hle : Ω 1 ^ γ ≤ Ω 1 ^ (1 + γ) := Ordinal.opow_le_opow_right hΩ1_pos le_add_self
    rw [← h1] at hle
    exact hle.trans (theta_lt_theta (by omega) hξ_lt hθ_lt
      (Hull.lowβ (hξ_lt.trans (lt_theta (by omega) L hsq_lt)))
      (theta_lt_of_lt (by omega) L (hξ_lt.trans hsq_lt))).le
  exact le_antisymm hupper hlower

theorem thetaLim_one_sq_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    thetaLim Ω 1 (Ω 1 * Ω 1) = Ω 1 ^ Ω 1 := by
  have hdom : Ω 1 * Ω 1 < dom Ω 2 1 := by
    simpa [dom] using mul_lt_Omega_succ L (L.lt_succ 1) (L.lt_succ 1)
  rw [thetaLim_eq_of_lt_dom L (by decide : (1 : ℕ) < 2) hdom]
  exact theta_two_one_sq_of_ladder L

theorem bigTheta_two_three_one_eq_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    bigTheta Ω 2 3 1 = Ω 1 ^ Ω 1 := by
  rw [bigTheta_top (Ω := Ω) (n := 2) (k := 3) (j := 1) (by omega)]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [theta_zero (by omega) L, theta_two_one_Omega1_of_ladder L, theta_two_one_sq_of_ladder L]

theorem bigTheta_two_three_zero_eq_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    bigTheta Ω 2 3 0 = thetaLim Ω 0 (Ω 1 ^ Ω 1) := by
  rw [bigTheta_of_lt (Ω := Ω) (n := 2) (k := 3) (j := 0) (by omega),
    bigTheta_two_three_one_eq_of_ladder L]
  have hdom : Ω 1 ^ Ω 1 < dom Ω 2 0 := by
    have hlt : bigTheta Ω 2 3 1 < thetaSup Ω 2 1 := lt_thetaSup L (by omega) 3
    rw [bigTheta_two_three_one_eq_of_ladder L] at hlt
    simpa [dom] using hlt
  exact (thetaLim_eq_of_lt_dom L (by decide : (0 : ℕ) < 2) hdom).symm

/-- For any ladder `L : Ladder Ω`, `Ω 1 ^ Ω 1 < nest Ω 2 1 < thetaLimSup Ω 1`. -/
theorem opow_Omega1_lt_nest21_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    Ω 1 ^ Ω 1 < nest Ω 2 1 := by
  have hnest : nest Ω 2 1 = thetaLim Ω 1 (Ω 2) := by
    rw [nest, if_pos (by decide : (1 : ℕ) < 2), nest, if_neg (lt_irrefl _), thetaLim_zero L 2]
  rw [← thetaLim_one_sq_of_ladder L, hnest]
  have hsq_lt_Ω2 : Ω 1 * Ω 1 < Ω 2 := mul_lt_Omega_succ L (L.lt_succ 1) (L.lt_succ 1)
  have hdom1 : Ω 1 * Ω 1 < thetaLimSup Ω 2 := hsq_lt_Ω2.trans (Omega_lt_thetaLimSup L 1)
  have hdom2 : Ω 2 < thetaLimSup Ω 2 := Omega_lt_thetaLimSup L 1
  refine (thetaLim_lt_thetaLim_iff L hdom1 hdom2).2 (.inl ⟨hsq_lt_Ω2, ?_⟩)
  have hst : starLim Ω 1 (Ω 1 * Ω 1) ≤ Ω 1 * Ω 1 :=
    starLim_le_self (m := 1) L (.lowΩ hsq_lt_Ω2) hsq_lt_Ω2
  exact hst.trans_lt (hnest ▸ Omega1_sq_lt_nest21_of_ladder L)

theorem opow_Omega1_lt_thetaLimSup_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    Ω 1 ^ Ω 1 < thetaLimSup Ω 1 :=
  (opow_Omega1_lt_nest21_of_ladder L).trans
    (nest_lt_thetaLimSup_of_ladder L (n := 2) (m := 1) (by omega))

end AllBaseLevelOneUpToLVO

/-! ### 2. All-Base Relative Landmarks `relSvoStep τ`, `relSVO τ`, `relLVO τ` (`∀ τ ∈ E₁`) -/

section AllBaseRelativeSvoAndLvoPlacement

private theorem sub_zero_of_sub_one_local {Ω : ℕ → O} {y x : O} (h : Sub Ω 1 y x) : Sub Ω 0 y x := by
  induction h with
  | refl => exact Sub.refl
  | summand h1 h2 _ ih => exact Sub.summand h1 h2 ih
  | app hk hlt _ ih => exact Sub.app (Nat.zero_le _) hlt ih

private theorem starLim_zero_thetaLim_one_le_starLim {Ω : ℕ → O} (L : Ladder Ω) {ξ : O}
    (hT : TLim Ω 1 ξ) (hdom : ξ < thetaLimSup Ω 2) (hdom3 : ξ < Ω 3) :
    starLim Ω 0 (thetaLim Ω 1 ξ) ≤ starLim Ω 0 ξ := by
  have hTθ : TLim Ω 1 (thetaLim Ω 1 ξ) := .high le_rfl hdom3 hT
  rcases starLim_mem L hTθ with hz | hmem
  · rw [hz]; exact bot_le
  · have hlt1 : starLim Ω 0 (thetaLim Ω 1 ξ) < Ω 1 := hmem.2.2.2
    rcases Sub.app_cases L hmem.1 hdom with heq | ⟨_, hs'⟩
    · exfalso
      rw [heq] at hlt1
      exact hlt1.not_ge (Omega_le_thetaLim L 1 _)
    · have hmem' : starLim Ω 0 (thetaLim Ω 1 ξ) ∈ PSet Ω 1 0 ξ :=
        ⟨hs', hmem.2.1, hmem.2.2.1, hlt1⟩
      exact (starLim_isGreatest L hT).2 (Or.inr hmem')

private theorem starLim_zero_Omega1_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    starLim Ω 0 (Ω 1) = 0 := by
  have hΩ1 : Ω 1 = nest Ω 1 1 := by
    rw [nest, if_neg (lt_irrefl _), thetaLim_zero L 1]
  have hT1 : TLim Ω 1 (Ω 1) := by
    rw [← thetaLim_zero L 1]; exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))
  rcases starLim_mem L hT1 with hz | hmem
  · exact hz
  · exfalso
    have hpos : 0 < starLim Ω 0 (Ω 1) := (L.pos 0).trans_le hmem.2.2.1
    have hsub0 : Sub Ω 0 (starLim Ω 0 (Ω 1)) (nest Ω 1 1) :=
      hΩ1 ▸ sub_zero_of_sub_one_local hmem.1
    exact not_sub_nest_of_lt_Omega_one_of_ladder L le_rfl le_rfl hpos hmem.2.2.2 hsub0

private theorem tlim_Omega1_mul_nat {Ω : ℕ → O} (L : Ladder Ω) (n : ℕ) :
    TLim Ω 1 (Ω 1 * (n : O)) ∧ starLim Ω 0 (Ω 1 * (n : O)) = 0 := by
  have hT1 : TLim Ω 1 (Ω 1) := by
    rw [← thetaLim_zero L 1]; exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    refine ⟨.lowΩ (L.pos 1), ?_⟩
    rcases starLim_mem L (TLim.lowΩ (L.pos 1) : TLim Ω 1 0) with hz | hmem
    · exact hz
    · exfalso
      exact (L.pos 0).not_ge
        (hmem.2.2.1.trans (starLim_le_self (m := 0) L (.lowΩ (L.pos 1)) (L.pos 1)))
  | succ n ih =>
    rw [Nat.cast_succ, mul_add_one]
    refine ⟨.add ih.1 hT1, ?_⟩
    have hle := starLim_add_le (m := 0) L ih.1 hT1
    rw [ih.2, starLim_zero_Omega1_of_ladder L, max_self] at hle
    exact le_antisymm hle bot_le

private theorem starLim_zero_opow_nat_of_ladder {Ω : ℕ → O} (L : Ladder Ω) (n : ℕ) :
    starLim Ω 0 (Ω 1 ^ ((n + 1 : ℕ) : O)) = 0 := by
  rw [← thetaLim_one_mul_nat_of_ladder L n]
  have hlt2 : Ω 1 * (n : O) < Ω 2 :=
    mul_lt_Omega_succ L (L.lt_succ 1)
      (((Ordinal.natCast_lt_omega0 n).trans (omega0_lt_Omega_succ L)).trans (L.lt_succ 1))
  have hle := starLim_zero_thetaLim_one_le_starLim L (tlim_Omega1_mul_nat L n).1
    (hlt2.trans (Omega_lt_thetaLimSup L 1)) (hlt2.trans (L.lt_succ 2))
  rw [(tlim_Omega1_mul_nat L n).2] at hle
  exact le_antisymm hle bot_le

private theorem starLim_zero_opow_omega_le_one {Ω : ℕ → O} (L : Ladder Ω) :
    starLim Ω 0 (Ω 1 ^ (ω : O)) ≤ 1 := by
  have h1_lt : (1 : O) < Ω 1 := L.one_lt 0
  have h1_lt2 : (1 : O) < Ω 2 := h1_lt.trans (L.lt_succ 1)
  have hΩ1ω : Ω 1 * ω = thetaLim Ω 1 1 := by
    rw [thetaLim_one_lt_Omega1_of_ladder L h1_lt, Ordinal.opow_one]
  have hTΩ1ω : TLim Ω 1 (Ω 1 * ω) := by
    rw [hΩ1ω]; exact .high le_rfl (h1_lt2.trans (L.lt_succ 2)) (.lowΩ h1_lt)
  have hΩ1ω_lt2 : Ω 1 * ω < Ω 2 :=
    mul_lt_Omega_succ L (L.lt_succ 1) ((omega0_lt_Omega_succ L).trans (L.lt_succ 1))
  have h1 : starLim Ω 0 (Ω 1 ^ (ω : O)) ≤ starLim Ω 0 (Ω 1 * ω) := by
    rw [← thetaLim_one_mul_omega_of_ladder L]
    exact starLim_zero_thetaLim_one_le_starLim L hTΩ1ω
      (hΩ1ω_lt2.trans (Omega_lt_thetaLimSup L 1)) (hΩ1ω_lt2.trans (L.lt_succ 2))
  have h2 : starLim Ω 0 (Ω 1 * ω) ≤ starLim Ω 0 1 := by
    rw [hΩ1ω]
    exact starLim_zero_thetaLim_one_le_starLim L (.lowΩ h1_lt)
      (h1_lt2.trans (Omega_lt_thetaLimSup L 1)) (h1_lt2.trans (L.lt_succ 2))
  have h3 : starLim Ω 0 1 ≤ 1 := starLim_le_self (m := 0) L (.lowΩ h1_lt) h1_lt
  exact (h1.trans h2).trans h3

private theorem starLim_zero_opow_Omega1_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    starLim Ω 0 (Ω 1 ^ Ω 1) = 0 := by
  have hT1 : TLim Ω 1 (Ω 1) := by
    rw [← thetaLim_zero L 1]; exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))
  have hΩ1_lt2 : Ω 1 < Ω 2 := L.lt_succ 1
  have hTsq : TLim Ω 1 (Ω 1 * Ω 1) := by
    rw [← thetaLim_one_Omega1_of_ladder L]; exact .high le_rfl (hΩ1_lt2.trans (L.lt_succ 2)) hT1
  have hsq_lt2 : Ω 1 * Ω 1 < Ω 2 := mul_lt_Omega_succ L hΩ1_lt2 hΩ1_lt2
  have h1 : starLim Ω 0 (Ω 1 ^ Ω 1) ≤ starLim Ω 0 (Ω 1 * Ω 1) := by
    rw [← thetaLim_one_sq_of_ladder L]
    exact starLim_zero_thetaLim_one_le_starLim L hTsq
      (hsq_lt2.trans (Omega_lt_thetaLimSup L 1)) (hsq_lt2.trans (L.lt_succ 2))
  have h2 : starLim Ω 0 (Ω 1 * Ω 1) ≤ starLim Ω 0 (Ω 1) := by
    rw [← thetaLim_one_Omega1_of_ladder L]
    exact starLim_zero_thetaLim_one_le_starLim L hT1
      (hΩ1_lt2.trans (Omega_lt_thetaLimSup L 1)) (hΩ1_lt2.trans (L.lt_succ 2))
  rw [starLim_zero_Omega1_of_ladder L] at h2
  exact le_antisymm (h1.trans h2) bot_le

/-- The `d`-th finite-arity Veblen spine step relative to `τ ∈ E₁`:
`relSvoStep τ d := thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ (d + 1))`.
At `d = 1` this is `relGammaZero τ`; at `d = 2` this is the relative Ackermann ordinal;
at `τ = 1` this equals `svoStep d`. -/
noncomputable def relSvoStep (τ : O) (d : ℕ) : O :=
  thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ ((d + 1 : ℕ) : O))

/-- The relative Small Veblen Ordinal above `τ ∈ E₁`:
`relSVO τ := thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ ω)`. At `τ = 1` this is `smallVeblenOrdinal`. -/
noncomputable def relSVO (τ : O) : O :=
  thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ (ω : O))

/-- The relative Large Veblen Ordinal above `τ ∈ E₁`:
`relLVO τ := thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ baseΩ τ 1) = bigTheta (baseΩ τ) 2 3 0`. -/
noncomputable def relLVO (τ : O) : O :=
  thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ baseΩ τ 1)

theorem relSvoStep_one_eq_relGammaZero (τ : O) : relSvoStep τ 1 = relGammaZero τ := by
  unfold relSvoStep relGammaZero
  have h2 : ((1 + 1 : ℕ) : O) = 1 + 1 := by norm_num
  rw [h2, Ordinal.opow_add, Ordinal.opow_one]

theorem relSvoStep_base_one_eq (d : ℕ) : relSvoStep 1 d = svoStep d := by
  unfold relSvoStep
  rw [baseΩ_one]
  have hlt : stdΩ 1 ^ ((d + 1 : ℕ) : O) < dom stdΩ 2 0 := by
    have h1 : stdΩ 1 ^ ((d + 1 : ℕ) : O) < stdΩ 1 ^ stdΩ 1 :=
      (Ordinal.isNormal_opow (stdLadder.one_lt 0)).strictMono
        ((Ordinal.natCast_lt_omega0 (d + 1)).trans (omega0_lt_Omega_succ stdLadder))
    have h2 : stdΩ 1 ^ stdΩ 1 < thetaSup stdΩ 2 1 := by
      have h := lt_thetaSup stdLadder (n := 2) (j := 1) (by omega) 3
      rwa [bigTheta_two_three_one_eq_of_ladder stdLadder] at h
    simpa [dom] using h1.trans h2
  rw [thetaLim_eq_of_lt_dom stdLadder (by decide : (0 : ℕ) < 2) hlt]
  exact theta_std_two_zero_opow_nat d

theorem relSVO_base_one_eq : relSVO 1 = smallVeblenOrdinal := by
  unfold relSVO
  rw [baseΩ_one]
  have hlt : stdΩ 1 ^ (ω : O) < dom stdΩ 2 0 := by
    have h1 : stdΩ 1 ^ (ω : O) < stdΩ 1 ^ stdΩ 1 :=
      (Ordinal.isNormal_opow (stdLadder.one_lt 0)).strictMono (omega0_lt_Omega_succ stdLadder)
    have h2 : stdΩ 1 ^ stdΩ 1 < thetaSup stdΩ 2 1 := by
      have h := lt_thetaSup stdLadder (n := 2) (j := 1) (by omega) 3
      rwa [bigTheta_two_three_one_eq_of_ladder stdLadder] at h
    simpa [dom] using h1.trans h2
  rw [thetaLim_eq_of_lt_dom stdLadder (by decide : (0 : ℕ) < 2) hlt]
  exact theta_std_two_zero_opow_omega

theorem relLVO_eq_bigTheta {τ : O} (hτ : IsE1 τ) :
    relLVO τ = bigTheta (baseΩ τ) 2 3 0 :=
  (bigTheta_two_three_zero_eq_of_ladder (baseLadder hτ)).symm

/-- Strict monotonicity of the relative finite-arity Veblen spine `relSvoStep τ`. -/
theorem relSvoStep_strictMono {τ : O} (hτ : IsE1 τ) : StrictMono (relSvoStep τ) := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  intro a b hab
  unfold relSvoStep
  have ha_lt : Ω 1 ^ ((a + 1 : ℕ) : O) < Ω 1 ^ Ω 1 :=
    (Ordinal.isNormal_opow (L.one_lt 0)).strictMono
      ((Ordinal.natCast_lt_omega0 (a + 1)).trans (omega0_lt_Omega_succ L))
  have hb_lt : Ω 1 ^ ((b + 1 : ℕ) : O) < Ω 1 ^ Ω 1 :=
    (Ordinal.isNormal_opow (L.one_lt 0)).strictMono
      ((Ordinal.natCast_lt_omega0 (b + 1)).trans (omega0_lt_Omega_succ L))
  have hdom_a : Ω 1 ^ ((a + 1 : ℕ) : O) < thetaLimSup Ω 1 :=
    ha_lt.trans (opow_Omega1_lt_thetaLimSup_of_ladder L)
  have hdom_b : Ω 1 ^ ((b + 1 : ℕ) : O) < thetaLimSup Ω 1 :=
    hb_lt.trans (opow_Omega1_lt_thetaLimSup_of_ladder L)
  have harg : Ω 1 ^ ((a + 1 : ℕ) : O) < Ω 1 ^ ((b + 1 : ℕ) : O) :=
    (Ordinal.isNormal_opow (L.one_lt 0)).strictMono (by exact_mod_cast Nat.add_lt_add_right hab 1)
  refine (thetaLim_lt_thetaLim_iff L hdom_a hdom_b).2 (.inl ⟨harg, ?_⟩)
  rw [starLim_zero_opow_nat_of_ladder L a]
  exact thetaLim_pos L 0 _

/-- Placement of `relLVO τ` for every `τ ∈ E₁`:
`IsEps (relLVO τ)` and `relSVO τ < relLVO τ < relTowerID τ 1 < infOp τ`. -/
theorem relLVO_spec {τ : O} (hτ : IsE1 τ) :
    IsEps (relLVO τ) ∧
    relSVO τ < relLVO τ ∧
    relLVO τ < relTowerID τ 1 ∧
    relLVO τ < infOp τ := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have hdom_svo : Ω 1 ^ (ω : O) < thetaLimSup Ω 1 :=
    ((Ordinal.isNormal_opow (L.one_lt 0)).strictMono (omega0_lt_Omega_succ L)).trans
      (opow_Omega1_lt_thetaLimSup_of_ladder L)
  have hdom_lvo : Ω 1 ^ Ω 1 < thetaLimSup Ω 1 := opow_Omega1_lt_thetaLimSup_of_ladder L
  have hge_lvo : Ω 1 ≤ Ω 1 ^ Ω 1 := by
    simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right (L.pos 1) (L.one_lt 0).le
  have hlvo_eps : IsEps (relLVO τ) := ((thetaLim_epsilon_iff L hdom_lvo).2 hge_lvo).1
  have h1_lt_lvo : (1 : O) < relLVO τ := one_lt_of_eps hlvo_eps
  have hsvo_lt_lvo : relSVO τ < relLVO τ := by
    unfold relSVO relLVO
    have harg : Ω 1 ^ (ω : O) < Ω 1 ^ Ω 1 :=
      (Ordinal.isNormal_opow (L.one_lt 0)).strictMono (omega0_lt_Omega_succ L)
    exact (thetaLim_lt_thetaLim_iff L hdom_svo hdom_lvo).2
      (.inl ⟨harg, (starLim_zero_opow_omega_le_one L).trans_lt h1_lt_lvo⟩)
  have hlvo_lt_tower : relLVO τ < relTowerID τ 1 := by
    rw [relTowerID, thetaSup_eq_thetaLim_nest_of_ladder L 1]
    have hnest_dom : nest Ω 2 1 < thetaLimSup Ω 1 :=
      nest_lt_thetaLimSup_of_ladder L (n := 2) (m := 1) (by omega)
    refine (thetaLim_lt_thetaLim_iff L hdom_lvo hnest_dom).2
      (.inl ⟨opow_Omega1_lt_nest21_of_ladder L, ?_⟩)
    rw [starLim_zero_opow_Omega1_of_ladder L]
    exact thetaLim_pos L 0 _
  have hlvo_lt_inf : relLVO τ < infOp τ := hlvo_lt_tower.trans (relTowerID_lt_infOp hτ 1)
  exact ⟨hlvo_eps, hsvo_lt_lvo, hlvo_lt_tower, hlvo_lt_inf⟩

/-- Placement of `relSVO τ` for every `τ ∈ E₁`:
`IsEps (relSVO τ)` and `relGammaZero τ < relSVO τ < relLVO τ < relTowerID τ 1 < infOp τ`. -/
theorem relSVO_spec {τ : O} (hτ : IsE1 τ) :
    IsEps (relSVO τ) ∧
    relGammaZero τ < relSVO τ ∧
    relSVO τ < relLVO τ ∧
    relLVO τ < relTowerID τ 1 ∧
    relLVO τ < infOp τ := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have hdom_svo : Ω 1 ^ (ω : O) < thetaLimSup Ω 1 :=
    ((Ordinal.isNormal_opow (L.one_lt 0)).strictMono (omega0_lt_Omega_succ L)).trans
      (opow_Omega1_lt_thetaLimSup_of_ladder L)
  have hge_svo : Ω 1 ≤ Ω 1 ^ (ω : O) := by
    simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right (L.pos 1) one_lt_omega0.le
  have hsvo_eps : IsEps (relSVO τ) := ((thetaLim_epsilon_iff L hdom_svo).2 hge_svo).1
  have hΓ_lt_svo : relGammaZero τ < relSVO τ := by
    rw [← relSvoStep_one_eq_relGammaZero τ]
    unfold relSvoStep relSVO
    have hdom2 : Ω 1 ^ ((1 + 1 : ℕ) : O) < thetaLimSup Ω 1 :=
      ((Ordinal.isNormal_opow (L.one_lt 0)).strictMono
        ((Ordinal.natCast_lt_omega0 2).trans (omega0_lt_Omega_succ L))).trans
        (opow_Omega1_lt_thetaLimSup_of_ladder L)
    have harg : Ω 1 ^ ((1 + 1 : ℕ) : O) < Ω 1 ^ (ω : O) :=
      (Ordinal.isNormal_opow (L.one_lt 0)).strictMono (Ordinal.natCast_lt_omega0 2)
    refine (thetaLim_lt_thetaLim_iff L hdom2 hdom_svo).2 (.inl ⟨harg, ?_⟩)
    rw [starLim_zero_opow_nat_of_ladder L 1]
    exact thetaLim_pos L 0 _
  obtain ⟨_, hsvo_lt_lvo, hlvo_lt_tower, hlvo_lt_inf⟩ := relLVO_spec hτ
  exact ⟨hsvo_eps, hΓ_lt_svo, hsvo_lt_lvo, hlvo_lt_tower, hlvo_lt_inf⟩

/-- Placement of every finite-arity spine step `relSvoStep τ d` for `τ ∈ E₁`. -/
theorem relSvoStep_spec {τ : O} (hτ : IsE1 τ) (d : ℕ) :
    IsEps (relSvoStep τ d) ∧
    τ < relSvoStep τ d ∧
    relSvoStep τ d < relSVO τ ∧
    relSvoStep τ d < relTowerID τ 1 ∧
    relSvoStep τ d < infOp τ := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have hdom_d : Ω 1 ^ ((d + 1 : ℕ) : O) < thetaLimSup Ω 1 :=
    ((Ordinal.isNormal_opow (L.one_lt 0)).strictMono
      ((Ordinal.natCast_lt_omega0 (d + 1)).trans (omega0_lt_Omega_succ L))).trans
      (opow_Omega1_lt_thetaLimSup_of_ladder L)
  have hge_d : Ω 1 ≤ Ω 1 ^ ((d + 1 : ℕ) : O) := by
    simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right (L.pos 1)
      (by exact_mod_cast Nat.succ_pos d : (1 : O) ≤ ((d + 1 : ℕ) : O))
  have hd_pair := (thetaLim_epsilon_iff L hdom_d).2 hge_d
  have hd_eps : IsEps (relSvoStep τ d) := hd_pair.1
  have hτ_lt : τ < relSvoStep τ d := by
    unfold relSvoStep
    have h := hd_pair.2
    simpa only [Ω, baseΩ_zero] using h
  have hdom_svo : Ω 1 ^ (ω : O) < thetaLimSup Ω 1 :=
    ((Ordinal.isNormal_opow (L.one_lt 0)).strictMono (omega0_lt_Omega_succ L)).trans
      (opow_Omega1_lt_thetaLimSup_of_ladder L)
  have hd_lt_svo : relSvoStep τ d < relSVO τ := by
    unfold relSvoStep relSVO
    have harg : Ω 1 ^ ((d + 1 : ℕ) : O) < Ω 1 ^ (ω : O) :=
      (Ordinal.isNormal_opow (L.one_lt 0)).strictMono (Ordinal.natCast_lt_omega0 (d + 1))
    refine (thetaLim_lt_thetaLim_iff L hdom_d hdom_svo).2 (.inl ⟨harg, ?_⟩)
    rw [starLim_zero_opow_nat_of_ladder L d]
    exact thetaLim_pos L 0 _
  obtain ⟨_, _, hsvo_lt_lvo, hlvo_lt_tower, hlvo_lt_inf⟩ := relSVO_spec hτ
  exact ⟨hd_eps, hτ_lt, hd_lt_svo, hd_lt_svo.trans (hsvo_lt_lvo.trans hlvo_lt_tower),
    hd_lt_svo.trans (hsvo_lt_lvo.trans hlvo_lt_inf)⟩

end AllBaseRelativeSvoAndLvoPlacement

/-! ### 3. Exact All-Base `muBase τ` Across the Relative Power Spine, at `relSVO τ`, and at `relLVO τ` -/

section AllBasePowerSpineAndLvoMu

/-- For any `τ ≤ a < baseΩ τ 1`, `baseCard a = baseCard τ`. -/
theorem baseCard_eq_of_le_lt {τ a : O} (hτa : τ ≤ a) (ha : a < baseΩ τ 1) :
    baseCard a = baseCard τ := by
  have ha_lt_ord : a < (Order.succ (baseCard τ)).ord := by
    simpa only [baseΩ_succ, Nat.zero_add, Function.iterate_one] using ha
  have hcard_le : a.card ≤ baseCard τ := Order.le_of_lt_succ (Cardinal.lt_ord.1 ha_lt_ord)
  have hτ_le : τ.card ≤ a.card := Ordinal.card_le_card hτa
  unfold baseCard at hcard_le ⊢
  exact le_antisymm (max_le (le_max_left _ _) hcard_le)
    (max_le (le_max_left _ _) (hτ_le.trans (le_max_right _ _)))

/-- For any `τ ≤ a < baseΩ τ 1`, `baseΩ a 1 = baseΩ τ 1`. -/
theorem baseΩ_one_eq_of_le_lt {τ a : O} (hτa : τ ≤ a) (ha : a < baseΩ τ 1) :
    baseΩ a 1 = baseΩ τ 1 := by
  simp only [baseΩ_succ, Nat.zero_add, Function.iterate_one, baseCard_eq_of_le_lt hτa ha]

private theorem nextEps_lt_baseΩ_one {a : O} (ha : IsEps a) :
    nextEps a < baseΩ a 1 := by
  let M := baseLadder (.inr ha : IsE1 a)
  have hdom : baseΩ a 1 < thetaLimSup (baseΩ a) 1 := Omega_lt_thetaLimSup M 0
  have hpair := (thetaLim_epsilon_iff M hdom).2 le_rfl
  have hlt : a < thetaLim (baseΩ a) 0 (baseΩ a 1) := by
    simpa only [baseΩ_zero] using hpair.2
  exact (nextEps_le_of_lt_eps hlt hpair.1).trans_lt (thetaLim_lt M hdom)

private theorem not_epsTail_of_lt_nextEps {a η : O} (ha : IsEps a) (hη : η < nextEps a) :
    ¬ EpsTail ((ω : O) ^ a) η := by
  rintro ⟨δ, n, hδ, haδ, rfl⟩
  rw [ha] at haδ
  have hle : nextEps a ≤ δ := nextEps_le_of_lt_eps haδ hδ
  exact hη.not_ge (hle.trans le_self_add)

/-- For any epsilon `a` and any `η < nextEps a`, `thetaLim (baseΩ a) 0 η = ω ^ (a + η)`. -/
theorem thetaLim_base_zero_of_lt_nextEps {a η : O} (ha : IsEps a) (hη : η < nextEps a) :
    thetaLim (baseΩ a) 0 η = (ω : O) ^ (a + η) := by
  let M := baseLadder (.inr ha : IsE1 a)
  have hη1 : η < baseΩ a 1 := hη.trans (nextEps_lt_baseΩ_one ha)
  have hlog : Ordinal.log ω (baseΩ a 0) = a := by
    rw [baseΩ_zero]
    have h := Ordinal.log_opow one_lt_omega0 a
    rwa [ha] at h
  rw [thetaLim_zero_eq_opow M η hη1, hlog, expoT_of_not_tail (not_epsTail_of_lt_nextEps ha hη)]

private theorem mul_lt_nextEps_of_lt {a x : O} (ha : IsEps a) (hx : x < nextEps a) :
    a * x < nextEps a := by
  have h1 : a < nextEps a := lt_nextEps a
  have hne : IsEps (nextEps a) := nextEps_isEps a
  have hadd : a + x < nextEps a := principal_of_eps hne h1 hx
  have hmul : a * x ≤ (ω : O) ^ (a + x) := by
    rw [Ordinal.opow_add, ha]
    exact mul_le_mul_right (Ordinal.right_le_opow x one_lt_omega0) a
  exact hmul.trans_lt (((Ordinal.isNormal_opow one_lt_omega0).strictMono hadd).trans_eq hne)

private theorem opow_lt_nextEps_of_lt {a x : O} (ha : IsEps a) (hx : x < nextEps a) :
    a ^ x < nextEps a := by
  have hne : IsEps (nextEps a) := nextEps_isEps a
  have hax : a * x < nextEps a := mul_lt_nextEps_of_lt ha hx
  have heq : a ^ x = (ω : O) ^ (a * x) := by
    conv_lhs => rw [← ha]
    rw [← Ordinal.opow_mul]
  rw [heq]
  exact ((Ordinal.isNormal_opow one_lt_omega0).strictMono hax).trans_eq hne

private theorem sub_opow_log_lt_local {y : O} (hy : 0 < y) : y - (ω : O) ^ (Ordinal.log ω y) < y := by
  let p : O := (ω : O) ^ (Ordinal.log ω y)
  have hple : p ≤ y := Ordinal.opow_log_le_self ω hy.ne'
  have hp_pos : 0 < p := Ordinal.opow_pos _ omega0_pos
  have hlt : y < p * ω := by
    simpa only [p, Order.succ_eq_add_one, Ordinal.opow_add_one] using
      Ordinal.lt_opow_succ_log_self one_lt_omega0 y
  refine (Ordinal.sub_le_self y p).lt_of_ne fun heq => ?_
  have hadd : p + y = y := by
    calc p + y = p + (y - p) := by rw [heq]
      _ = y := Ordinal.add_sub_cancel_of_le hple
  have hmul (n : ℕ) : p * (n : O) + y = y := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, mul_add_one, add_assoc, hadd, ih]
  have hle_w : p * ω ≤ y := by
    rw [(Ordinal.isNormal_mul_right hp_pos).apply_of_isSuccLimit isSuccLimit_omega0]
    refine Ordinal.iSup_le fun z => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 z.2
    rw [hn]
    exact le_self_add.trans (hmul n).le
  exact hlt.not_ge hle_w

/-- **All-Base `IT` Evaluation on `baseΩ τ 1 * γ`:**
for every `τ ∈ E₁`, every epsilon `a ∈ (τ, infOp τ)`, and every `γ < a`,
`IT (baseΩ τ) (baseΩ a)` maps `baseΩ τ 1 * γ` to `a * γ`. -/
theorem IT_omega1_mul_of_lt {τ a γ : O} (hτ : IsE1 τ) (ha : IsEps a)
    (_hτa : τ < a) (haW : a < infOp τ) (hγ : γ < a) :
    ∃ n : ℕ, IT (baseΩ τ) (baseΩ a) n (baseΩ τ 1 * γ) (a * γ) := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  let M := baseLadder (.inr ha : IsE1 a)
  have haΩ : a < Ω 1 := haW.trans (oneInf_lt L)
  induction γ using Ordinal.lt_wf.induction with
  | h γ ih =>
    rcases eq_zero_or_pos γ with rfl | hγpos
    · rw [mul_zero, mul_zero]
      exact ⟨0, IT.par (M.pos 0)⟩
    · let e := Ordinal.log ω γ
      let p := (ω : O) ^ e
      let r := γ - p
      have hple : p ≤ γ := Ordinal.opow_log_le_self ω hγpos.ne'
      have hγ_eq : p + r = γ := Ordinal.add_sub_cancel_of_le hple
      have hr_lt : r < γ := sub_opow_log_lt_local hγpos
      have he_le : e ≤ γ := Ordinal.log_le_self ω γ
      have he_lt_a : e < a := he_le.trans_lt hγ
      have heΩ : e < Ω 1 := he_lt_a.trans haΩ
      have hdom_e : e < thetaLimSup Ω 2 :=
        (heΩ.trans (L.lt_succ 1)).trans (Omega_lt_thetaLimSup L 1)
      have hpar_e : IT Ω (baseΩ a) 0 e e := IT.par (by simpa only [baseΩ_zero] using he_lt_a)
      have hIT_p : IT Ω (baseΩ a) 1 (Ω 1 * p) (a * p) := by
        have hth := IT.theta (Ω := Ω) (Ωα := baseΩ a) (k := 0) hdom_e hpar_e
        rw [thetaLim_one_lt_Omega1_of_ladder L heΩ,
          thetaLim_base_zero_of_lt_nextEps ha (he_lt_a.trans (lt_nextEps a)),
          Ordinal.opow_add, ha] at hth
        exact hth
      obtain ⟨nr, hIT_r⟩ := ih r hr_lt (hr_lt.trans hγ)
      have hmul_lhs : Ω 1 * γ = Ω 1 * p + Ω 1 * r := by rw [← mul_add, hγ_eq]
      have hmul_rhs : a * γ = a * p + a * r := by rw [← mul_add, hγ_eq]
      rw [hmul_lhs, hmul_rhs]
      exact IT.add_dom L M (by simpa only [baseΩ_zero, infOp] using haW) _ hIT_p hIT_r

/-- **All-Base `IT` Evaluation on `baseΩ τ 1 ^ γ`:**
for every `τ ∈ E₁`, every epsilon `a ∈ (τ, infOp τ)`, and every `0 < γ < a`,
`IT (baseΩ τ) (baseΩ a)` maps `baseΩ τ 1 ^ γ` to `a ^ γ`. -/
theorem IT_omega1_opow_of_pos_lt {τ a γ : O} (hτ : IsE1 τ) (ha : IsEps a)
    (hτa : τ < a) (haW : a < infOp τ) (hγpos : 0 < γ) (hγ : γ < a) :
    ∃ n : ℕ, IT (baseΩ τ) (baseΩ a) n (baseΩ τ 1 ^ γ) (a ^ γ) := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have haΩ : a < Ω 1 := haW.trans (oneInf_lt L)
  have h1γ : (1 : O) ≤ γ := Order.one_le_iff_pos.2 hγpos
  let δ := γ - 1
  have h1δ : 1 + δ = γ := Ordinal.add_sub_cancel_of_le h1γ
  have hδ_lt_a : δ < a := (Ordinal.sub_le_self γ 1).trans_lt hγ
  have hδΩ : δ < Ω 1 := hδ_lt_a.trans haΩ
  obtain ⟨n, hn⟩ := IT_omega1_mul_of_lt hτ ha hτa haW hδ_lt_a
  have hdom : Ω 1 * δ < thetaLimSup Ω 2 :=
    (mul_lt_Omega_succ L (L.lt_succ 1) (hδΩ.trans (L.lt_succ 1))).trans (Omega_lt_thetaLimSup L 1)
  have hθ1 : thetaLim Ω 1 (Ω 1 * δ) = Ω 1 ^ γ := by
    rw [thetaLim_one_mul_of_ladder L hδΩ, h1δ]
  have haδ_lt : a * δ < nextEps a := mul_lt_nextEps_of_lt ha (hδ_lt_a.trans (lt_nextEps a))
  have hθ0 : thetaLim (baseΩ a) 0 (a * δ) = a ^ γ := by
    rw [thetaLim_base_zero_of_lt_nextEps ha haδ_lt]
    have hadd : a + a * δ = a * γ := by
      calc a + a * δ = a * 1 + a * δ := by rw [mul_one]
        _ = a * (1 + δ) := (mul_add a 1 δ).symm
        _ = a * γ := by rw [h1δ]
    rw [hadd]
    conv_rhs => rw [← ha]
    rw [← Ordinal.opow_mul]
  refine ⟨n + 1, ?_⟩
  have hth := IT.theta (Ω := Ω) (Ωα := baseΩ a) (k := 0) hdom hn
  rwa [hθ1, hθ0] at hth

/-- For any epsilon `a` and `β < a`, `chi (baseΩ a) (a ^ (β + 1)) = 1`. -/
theorem chi_opow_succ {a β : O} (ha : IsEps a) (hβ : β < a) :
    chi (baseΩ a) (a ^ (β + 1)) = 1 := by
  let M := baseLadder (.inr ha : IsE1 a)
  have hE0 : (ω : O) ^ baseΩ a 0 = baseΩ a 0 := by rw [baseΩ_zero]; exact ha
  have hβ1_lt : β + 1 < nextEps a :=
    (isSuccLimit_of_eps (nextEps_isEps a)).add_one_lt (hβ.trans (lt_nextEps a))
  have haβ1_lt : a * (β + 1) < baseΩ a 1 :=
    (mul_lt_nextEps_of_lt ha hβ1_lt).trans (nextEps_lt_baseΩ_one ha)
  have heq : a ^ (β + 1) = (ω : O) ^ (a * (β + 1)) := by
    conv_lhs => rw [← ha]
    rw [← Ordinal.opow_mul]
  rw [heq, chi_opow M hE0 haβ1_lt, mul_add_one,
    chi_add M (a * β) (one_lt_of_eps ha).pos.ne']
  simpa only [baseΩ_zero] using chi_Omega0 (Ω := baseΩ a)

/-- For any epsilon `a` and any limit ordinal `γ < a`, `chi (baseΩ a) (a ^ γ) = 0`. -/
theorem chi_opow_limit {a γ : O} (ha : IsEps a) (hlim : IsSuccLimit γ) (hγ : γ < a) :
    chi (baseΩ a) (a ^ γ) = 0 := by
  let M := baseLadder (.inr ha : IsE1 a)
  have hE0 : (ω : O) ^ baseΩ a 0 = baseΩ a 0 := by rw [baseΩ_zero]; exact ha
  have hsub : ∀ x : O, 0 < x → x < a → IsSuccLimit x → chi (baseΩ a) (a * x) = 0 := by
    intro x
    induction x using Ordinal.lt_wf.induction with
    | h x ih =>
      intro hxpos hxa hxlim
      let e := Ordinal.log ω x
      let p := (ω : O) ^ e
      let r := x - p
      have hple : p ≤ x := Ordinal.opow_log_le_self ω hxpos.ne'
      have hx_eq : p + r = x := Ordinal.add_sub_cancel_of_le hple
      have hr_lt : r < x := sub_opow_log_lt_local hxpos
      have he_le : e ≤ x := Ordinal.log_le_self ω x
      have he_lt_a : e < a := he_le.trans_lt hxa
      rcases eq_zero_or_pos r with hr0 | hrpos
      · rw [hr0, add_zero] at hx_eq
        have he_pos : 0 < e := by
          by_contra h0
          rw [not_lt, nonpos_iff_eq_zero] at h0
          have hx1 : x = 1 := by rw [← hx_eq, show p = (ω : O) ^ e from rfl, h0, Ordinal.opow_zero]
          rw [hx1] at hxlim
          exact Order.not_isSuccLimit_succ (0 : O) (by simpa [Order.succ_eq_add_one] using hxlim)
        have hae_lt : a + e < baseΩ a 1 :=
          (principal_of_eps (nextEps_isEps a) (lt_nextEps a) (he_lt_a.trans (lt_nextEps a))).trans
            (nextEps_lt_baseΩ_one ha)
        have hmul_eq : a * x = (ω : O) ^ (a + e) := by
          rw [← hx_eq, Ordinal.opow_add, ha]
        rw [hmul_eq, chi_opow M hE0 hae_lt, chi_add M a he_pos.ne',
          chi_of_lt (by simpa only [baseΩ_zero] using he_lt_a)]
      · have hr_lim : IsSuccLimit r := by
          refine ⟨fun hmin => hrpos.ne' (le_antisymm (hmin bot_le) bot_le), fun b hcov => ?_⟩
          have hpb_lt : p + b < x := by rw [← hx_eq]; exact add_lt_add_right hcov.lt p
          have hpb1_lt : p + b + 1 < x := hxlim.add_one_lt hpb_lt
          rw [add_assoc, ← hx_eq] at hpb1_lt
          exact hcov.2 (lt_add_one b) (lt_of_add_lt_add_left hpb1_lt)
        have hmul_eq : a * x = a * p + a * r := by rw [← mul_add, hx_eq]
        have har_ne : a * r ≠ 0 := (mul_pos (one_lt_of_eps ha).pos hrpos).ne'
        rw [hmul_eq, chi_add M (a * p) har_ne]
        exact ih r hr_lt hrpos (hr_lt.trans hxa) hr_lim
  have haγ_lt : a * γ < baseΩ a 1 :=
    (mul_lt_nextEps_of_lt ha (hγ.trans (lt_nextEps a))).trans (nextEps_lt_baseΩ_one ha)
  have heq : a ^ γ = (ω : O) ^ (a * γ) := by
    conv_lhs => rw [← ha]
    rw [← Ordinal.opow_mul]
  rw [heq, chi_opow M hE0 haγ_lt]
  exact hsub γ hlim.pos hγ hlim

private theorem omega_dvd_Omega1_of_ladder {Ω : ℕ → O} (L : Ladder Ω) : (ω : O) ∣ Ω 1 :=
  principal_dvd_of_le isPrincipal_add_omega0 omega0_ne_zero (L.principal 1)
    (L.pos 1).ne' (omega0_lt_Omega_succ L).le

/-- **Exact All-Base `muBase τ` on the Successor Power Spine (`a = ϑ₀(Ω₁ ^ (1 + (β + 1)))`):**
for every `τ ∈ E₁` and every `β` with `β + 1 < a := thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ (1 + (β + 1)))`
and `β + 1 < infOp τ`, `muBase τ a = ω ^ (a ^ (β + 1) + 1)`. -/
theorem muBase_relPower_succ {τ β : O} (hτ : IsE1 τ)
    (hβ1_lt : β + 1 < thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ (1 + (β + 1))))
    (hβ1_W : β + 1 < infOp τ) :
    let a := thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ (1 + (β + 1)))
    muBase τ a = (ω : O) ^ (a ^ (β + 1) + 1) := by
  intro a
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have hβ1_Ω : β + 1 < Ω 1 := hβ1_W.trans (oneInf_lt L)
  have h1β1_Ω : 1 + (β + 1) < Ω 1 := L.principal 1 (L.one_lt 0) hβ1_Ω
  have hpow_lt_LVO : Ω 1 ^ (1 + (β + 1)) < Ω 1 ^ Ω 1 :=
    (Ordinal.isNormal_opow (L.one_lt 0)).strictMono h1β1_Ω
  have hdom : Ω 1 ^ (1 + (β + 1)) < thetaLimSup Ω 1 :=
    hpow_lt_LVO.trans (opow_Omega1_lt_thetaLimSup_of_ladder L)
  have hge : Ω 1 ≤ Ω 1 ^ (1 + (β + 1)) := by
    have h1le : (1 : O) ≤ 1 + (β + 1) := le_self_add
    simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right (L.pos 1) h1le
  have ha_pair := (thetaLim_epsilon_iff L hdom).2 hge
  have ha_eps : IsEps a := ha_pair.1
  have hτa : τ < a := by simpa [Ω, baseΩ_zero] using ha_pair.2
  have hT_pow : TLim Ω 0 (Ω 1 ^ (1 + (β + 1))) := by
    rw [← thetaLim_one_mul_of_ladder L hβ1_Ω]
    have hmul_lt3 : Ω 1 * (β + 1) < Ω 3 :=
      (mul_lt_Omega_succ L (L.lt_succ 1) (hβ1_Ω.trans (L.lt_succ 1))).trans (L.lt_succ 2)
    exact .high (by decide) hmul_lt3
      (WilkenBridgeRelativeGammaZero.omega1_mul_tlim_and_starLim hτ hβ1_W).1
  have haW : a < infOp τ := (theta0_data L hdom hT_pow).2
  let M := baseLadder (.inr ha_eps : IsE1 a)
  have hpow_eq : Ω 1 ^ (1 + (β + 1)) = Ω 1 * Ω 1 ^ (β + 1) := by
    rw [Ordinal.opow_add, Ordinal.opow_one]
  have hdvd1 : Ω 1 ∣ Ω 1 ^ (1 + (β + 1)) := hpow_eq ▸ dvd_mul_right (Ω 1) _
  have hdom0 : Ω 1 ^ (1 + (β + 1)) + 0 < thetaLimSup Ω 1 := by rwa [add_zero]
  have hd := theta0_argD L hdom0 hdvd1 (L.pos 1)
  rw [add_zero] at hd
  have hβ1_pos : (0 : O) < β + 1 := zero_lt_one.trans_le le_add_self
  have hω_dvd : (ω : O) ∣ Ω 1 ^ (β + 1) := by
    have h1 : Ω 1 ∣ Ω 1 ^ (β + 1) := by
      have hle : (1 : O) ≤ β + 1 := Order.one_le_iff_pos.2 hβ1_pos
      have hsub : 1 + ((β + 1) - 1) = β + 1 := Ordinal.add_sub_cancel_of_le hle
      rw [← hsub, Ordinal.opow_add, Ordinal.opow_one]
      exact dvd_mul_right (Ω 1) _
    exact (omega_dvd_Omega1_of_ladder L).trans h1
  have har : argD Ω a = Ω 1 * (Ω 1 ^ (β + 1) + ((0 : ℕ) : O)) := by
    dsimp only [a]
    rw [Nat.cast_zero, add_zero, hd, hpow_eq]
  obtain ⟨n, hn⟩ := IT_omega1_opow_of_pos_lt hτ ha_eps hτa haW hβ1_pos hβ1_lt
  have hit : iotaT Ω (baseΩ a) (Ω 1 ^ (β + 1)) = a ^ (β + 1) :=
    iotaT_eq L M (by simpa only [baseΩ_zero, infOp] using haW) hn
  have hβ_lt_a : β < a := (lt_add_one β).trans hβ1_lt
  have hchi : chi (baseΩ a) (a ^ (β + 1)) = 1 := chi_opow_succ ha_eps hβ_lt_a
  unfold muBase
  rw [muOp_eq L hω_dvd har, hit, hchi, Nat.cast_one, Nat.cast_zero, add_zero]

/-- **Exact All-Base `muBase τ` on the Limit Power Spine (`a = ϑ₀(Ω₁ ^ γ)` for limit `γ`):**
for every `τ ∈ E₁` and every limit ordinal `γ` with `γ < a := thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ γ)`
and `γ < infOp τ`, `muBase τ a = ω ^ (a ^ γ) = a ^ (a ^ γ)`. -/
theorem muBase_relPower_limit {τ γ : O} (hτ : IsE1 τ) (hlim : IsSuccLimit γ)
    (hγ_lt : γ < thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ γ))
    (hγ_W : γ < infOp τ) :
    let a := thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ γ)
    muBase τ a = (ω : O) ^ (a ^ γ) ∧ muBase τ a = a ^ (a ^ γ) := by
  intro a
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have hγ_Ω : γ < Ω 1 := hγ_W.trans (oneInf_lt L)
  have hωγ : ω ≤ γ := by
    have hnat : ∀ n : ℕ, (n : O) < γ := by
      intro n
      induction n with
      | zero => exact hlim.pos
      | succ n ih => rw [Nat.cast_succ]; exact hlim.add_one_lt ih
    exact Ordinal.omega0_le.2 fun n => (hnat n).le
  have h1γ : 1 + γ = γ := by
    have hsub : ω + (γ - ω) = γ := Ordinal.add_sub_cancel_of_le hωγ
    rw [← hsub, ← add_assoc, Ordinal.one_add_omega0]
  have hpow_lt_LVO : Ω 1 ^ γ < Ω 1 ^ Ω 1 :=
    (Ordinal.isNormal_opow (L.one_lt 0)).strictMono hγ_Ω
  have hdom : Ω 1 ^ γ < thetaLimSup Ω 1 :=
    hpow_lt_LVO.trans (opow_Omega1_lt_thetaLimSup_of_ladder L)
  have hge : Ω 1 ≤ Ω 1 ^ γ := by
    simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right (L.pos 1)
      (one_lt_omega0.le.trans hωγ)
  have ha_pair := (thetaLim_epsilon_iff L hdom).2 hge
  have ha_eps : IsEps a := ha_pair.1
  have hτa : τ < a := by simpa [Ω, baseΩ_zero] using ha_pair.2
  have hT_pow : TLim Ω 0 (Ω 1 ^ γ) := by
    rw [← h1γ, ← thetaLim_one_mul_of_ladder L hγ_Ω]
    have hmul_lt3 : Ω 1 * γ < Ω 3 :=
      (mul_lt_Omega_succ L (L.lt_succ 1) (hγ_Ω.trans (L.lt_succ 1))).trans (L.lt_succ 2)
    exact .high (by decide) hmul_lt3
      (WilkenBridgeRelativeGammaZero.omega1_mul_tlim_and_starLim hτ hγ_W).1
  have haW : a < infOp τ := (theta0_data L hdom hT_pow).2
  let M := baseLadder (.inr ha_eps : IsE1 a)
  have hpow_eq : Ω 1 ^ γ = Ω 1 * Ω 1 ^ γ := by
    conv_lhs => rw [← h1γ]
    rw [Ordinal.opow_add, Ordinal.opow_one]
  have hdvd1 : Ω 1 ∣ Ω 1 ^ γ := hpow_eq ▸ dvd_mul_right (Ω 1) _
  have hdom0 : Ω 1 ^ γ + 0 < thetaLimSup Ω 1 := by rwa [add_zero]
  have hd := theta0_argD L hdom0 hdvd1 (L.pos 1)
  rw [add_zero] at hd
  have hω_dvd : (ω : O) ∣ Ω 1 ^ γ := (omega_dvd_Omega1_of_ladder L).trans hdvd1
  have har : argD Ω a = Ω 1 * (Ω 1 ^ γ + ((0 : ℕ) : O)) := by
    dsimp only [a]
    rw [Nat.cast_zero, add_zero, hd, ← hpow_eq]
  obtain ⟨n, hn⟩ := IT_omega1_opow_of_pos_lt hτ ha_eps hτa haW hlim.pos hγ_lt
  have hit : iotaT Ω (baseΩ a) (Ω 1 ^ γ) = a ^ γ :=
    iotaT_eq L M (by simpa only [baseΩ_zero, infOp] using haW) hn
  have hchi : chi (baseΩ a) (a ^ γ) = 0 := chi_opow_limit ha_eps hlim hγ_lt
  have h1 : muBase τ a = (ω : O) ^ (a ^ γ) := by
    unfold muBase
    rw [muOp_eq L hω_dvd har, hit, hchi, Nat.cast_zero, add_zero, add_zero]
  have h2 : muBase τ a = a ^ (a ^ γ) := by
    rw [h1]
    have hmul : a * a ^ γ = a ^ γ := by
      calc a * a ^ γ = a ^ (1 : O) * a ^ γ := by rw [Ordinal.opow_one]
        _ = a ^ (1 + γ) := (Ordinal.opow_add a 1 γ).symm
        _ = a ^ γ := by rw [h1γ]
    calc (ω : O) ^ (a ^ γ) = (ω : O) ^ (a * a ^ γ) := by rw [hmul]
      _ = ((ω : O) ^ a) ^ (a ^ γ) := Ordinal.opow_mul ω a (a ^ γ)
      _ = a ^ (a ^ γ) := by rw [ha_eps]
  exact ⟨h1, h2⟩

/-- **Exact All-Base `muBase τ` on the Entire Finite-Arity Spine `relSvoStep τ (k + 1)`:**
for every `τ ∈ E₁` and every `k : ℕ` (`k = 0` is `relGammaZero τ`, `k = 1` is relative Ackermann),
`muBase τ (relSvoStep τ (k + 1)) = ω ^ ((relSvoStep τ (k + 1)) ^ (k + 1) + 1)
                                 = (relSvoStep τ (k + 1)) ^ ((relSvoStep τ (k + 1)) ^ k) * ω`. -/
theorem muBase_relSvoStep_succ {τ : O} (hτ : IsE1 τ) (k : ℕ) :
    let a := relSvoStep τ (k + 1)
    muBase τ a = (ω : O) ^ (a ^ ((k + 1 : ℕ) : O) + 1) ∧
    muBase τ a = a ^ (a ^ (k : O)) * ω := by
  intro a
  let L := baseLadder hτ
  have ha_eps : IsEps a := (relSvoStep_spec hτ (k + 1)).1
  have hω_lt_a : (ω : O) < a := by
    calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
      _ < (ω : O) ^ a := (Ordinal.isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps ha_eps)
      _ = a := ha_eps
  have hk1_lt_a : ((k : O) + 1) < a := by
    have hnat : ((k + 1 : ℕ) : O) < ω := Ordinal.natCast_lt_omega0 (k + 1)
    simpa only [Nat.cast_add, Nat.cast_one] using hnat.trans hω_lt_a
  have hk1_W : ((k : O) + 1) < infOp τ := hk1_lt_a.trans (relSvoStep_spec hτ (k + 1)).2.2.2.2
  have hexp : (1 : O) + ((k : O) + 1) = ((k + 1 + 1 : ℕ) : O) := by
    have : 1 + (k + 1) = k + 1 + 1 := by omega
    exact_mod_cast this
  have ha_def : a = thetaLim (baseΩ τ) 0 (baseΩ τ 1 ^ (1 + ((k : O) + 1))) := by
    simp only [a, relSvoStep, hexp]
  have h1 : muBase τ a = (ω : O) ^ (a ^ ((k + 1 : ℕ) : O) + 1) := by
    have h := muBase_relPower_succ (β := (k : O)) hτ (ha_def ▸ hk1_lt_a) hk1_W
    dsimp only at h
    rw [← ha_def] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have h2 : muBase τ a = a ^ (a ^ (k : O)) * ω := by
    rw [h1, Ordinal.opow_add_one]
    have h1k : (1 : O) + (k : O) = ((k + 1 : ℕ) : O) := by
      have : 1 + k = k + 1 := by omega
      exact_mod_cast this
    have hpow : (ω : O) ^ (a ^ ((k + 1 : ℕ) : O)) = a ^ (a ^ (k : O)) := by
      rw [← h1k, Ordinal.opow_add, Ordinal.opow_one, Ordinal.opow_mul, ha_eps]
    rw [hpow]
  exact ⟨h1, h2⟩

/-- **Exact All-Base `muBase τ` at `relSVO τ` (`∀ τ ∈ E₁`):**
`muBase τ (relSVO τ) = ω ^ ((relSVO τ) ^ ω) = (relSVO τ) ^ ((relSVO τ) ^ ω)`. -/
theorem muBase_relSVO {τ : O} (hτ : IsE1 τ) :
    let a := relSVO τ
    muBase τ a = (ω : O) ^ (a ^ (ω : O)) ∧
    muBase τ a = a ^ (a ^ (ω : O)) := by
  intro a
  obtain ⟨ha_eps, _, hsvo_lt_lvo, _, hlvo_W⟩ := relSVO_spec hτ
  have hω_lt_a : (ω : O) < a := by
    calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
      _ < (ω : O) ^ a := (Ordinal.isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps ha_eps)
      _ = a := ha_eps
  exact muBase_relPower_limit hτ isSuccLimit_omega0 hω_lt_a
    (hω_lt_a.trans (hsvo_lt_lvo.trans hlvo_W))

/-- **Exact All-Base `muBase τ` at `relLVO τ = bigTheta (baseΩ τ) 2 3 0` (`∀ τ ∈ E₁`):**
`iotaT (baseΩ τ) (baseΩ a) (Ω₁ ^ Ω₁) = a ^ a`, `chi (baseΩ a) (a ^ a) = 1`, and
`muBase τ (relLVO τ) = ω ^ (a ^ a + 1) = a ^ (a ^ a) * ω`. -/
theorem muBase_relLVO {τ : O} (hτ : IsE1 τ) :
    let a := relLVO τ
    muBase τ a = (ω : O) ^ (a ^ a + 1) ∧
    muBase τ a = a ^ (a ^ a) * ω := by
  intro a
  let Ω := baseΩ τ
  let L := baseLadder hτ
  obtain ⟨ha_eps, hsvo_lt_a, ha_lt_tower, haW⟩ := relLVO_spec hτ
  change IsEps a at ha_eps
  have hτa : τ < a := (relSvoStep_spec hτ 0).2.1.trans
    ((relSvoStep_spec hτ 0).2.2.1.trans hsvo_lt_a)
  let M := baseLadder (.inr ha_eps : IsE1 a)
  have hE0 : (ω : O) ^ baseΩ a 0 = baseΩ a 0 := by rw [baseΩ_zero]; exact ha_eps
  have hdom : Ω 1 ^ Ω 1 + 0 < thetaLimSup Ω 1 := by
    rw [add_zero]; exact opow_Omega1_lt_thetaLimSup_of_ladder L
  have h1Ω1 : 1 + Ω 1 = Ω 1 := by
    have hωΩ1 : ω ≤ Ω 1 := (omega0_lt_Omega_succ L).le
    have hsub : ω + (Ω 1 - ω) = Ω 1 := Ordinal.add_sub_cancel_of_le hωΩ1
    rw [← hsub, ← add_assoc, Ordinal.one_add_omega0]
  have hpow_eq : Ω 1 ^ Ω 1 = Ω 1 * Ω 1 ^ Ω 1 := by
    conv_lhs => arg 2; rw [← h1Ω1]
    rw [Ordinal.opow_add, Ordinal.opow_one]
  have hdvd1 : Ω 1 ∣ Ω 1 ^ Ω 1 := hpow_eq ▸ dvd_mul_right (Ω 1) _
  have hd := theta0_argD L hdom hdvd1 (L.pos 1)
  rw [add_zero] at hd
  have hω_dvd : (ω : O) ∣ Ω 1 ^ Ω 1 := (omega_dvd_Omega1_of_ladder L).trans hdvd1
  have har : argD Ω a = Ω 1 * (Ω 1 ^ Ω 1 + ((0 : ℕ) : O)) := by
    dsimp only [a, relLVO]
    rw [Nat.cast_zero, add_zero, hd, ← hpow_eq]
  -- 3-step `IT.theta` chain: `0 ↦ 0`, `Ω₁ ↦ a`, `Ω₁ * Ω₁ ↦ a * a`, `Ω₁ ^ Ω₁ ↦ a ^ a`.
  have hIT_Ω1 : IT Ω (baseΩ a) 1 (Ω 1) a := by
    have h0 : (0 : O) < thetaLimSup Ω 2 := (L.pos 2).trans (Omega_lt_thetaLimSup L 1)
    have hth := IT.theta (Ω := Ω) (Ωα := baseΩ a) (k := 0) h0 (IT.par (M.pos 0))
    rwa [thetaLim_zero L 1, thetaLim_zero M 0, baseΩ_zero] at hth
  have hIT_sq : IT Ω (baseΩ a) 2 (Ω 1 * Ω 1) (a * a) := by
    have hdom1 : Ω 1 < thetaLimSup Ω 2 := (L.lt_succ 1).trans (Omega_lt_thetaLimSup L 1)
    have hth := IT.theta (Ω := Ω) (Ωα := baseΩ a) (k := 0) hdom1 hIT_Ω1
    rw [thetaLim_one_Omega1_of_ladder L,
      thetaLim_base_zero_of_lt_nextEps ha_eps (lt_nextEps a),
      Ordinal.opow_add, ha_eps] at hth
    exact hth
  have hIT_opow : IT Ω (baseΩ a) 3 (Ω 1 ^ Ω 1) (a ^ a) := by
    have hdom2 : Ω 1 * Ω 1 < thetaLimSup Ω 2 :=
      (mul_lt_Omega_succ L (L.lt_succ 1) (L.lt_succ 1)).trans (Omega_lt_thetaLimSup L 1)
    have hth := IT.theta (Ω := Ω) (Ωα := baseΩ a) (k := 0) hdom2 hIT_sq
    have haa_lt : a * a < nextEps a := mul_lt_nextEps_of_lt ha_eps (lt_nextEps a)
    rw [thetaLim_one_sq_of_ladder L, thetaLim_base_zero_of_lt_nextEps ha_eps haa_lt] at hth
    have h1a : (1 : O) + a = a := by
      have hωa : ω ≤ a := by
        calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
          _ ≤ (ω : O) ^ a := (Ordinal.isNormal_opow one_lt_omega0).monotone (one_lt_of_eps ha_eps).le
          _ = a := ha_eps
      have hsub : ω + (a - ω) = a := Ordinal.add_sub_cancel_of_le hωa
      rw [← hsub, ← add_assoc, Ordinal.one_add_omega0]
    have hadd : a + a * a = a * a := by
      calc a + a * a = a * 1 + a * a := by rw [mul_one]
        _ = a * (1 + a) := (mul_add a 1 a).symm
        _ = a * a := by rw [h1a]
    have hpow_aa : (ω : O) ^ (a + a * a) = a ^ a := by
      rw [hadd]
      conv_rhs => arg 1; rw [← ha_eps]
      rw [← Ordinal.opow_mul]
    rwa [hpow_aa] at hth
  have hit : iotaT Ω (baseΩ a) (Ω 1 ^ Ω 1) = a ^ a :=
    iotaT_eq L M (by simpa only [baseΩ_zero, infOp] using haW) hIT_opow
  -- `chi (baseΩ a) (a ^ a) = 1`
  have hchi : chi (baseΩ a) (a ^ a) = 1 := by
    have haa_lt : a * a < baseΩ a 1 :=
      (mul_lt_nextEps_of_lt ha_eps (lt_nextEps a)).trans (nextEps_lt_baseΩ_one ha_eps)
    have h2a_lt : a + a < baseΩ a 1 :=
      (principal_of_eps (nextEps_isEps a) (lt_nextEps a) (lt_nextEps a)).trans
        (nextEps_lt_baseΩ_one ha_eps)
    have h1 : a ^ a = (ω : O) ^ (a * a) := by
      conv_lhs => arg 1; rw [← ha_eps]
      rw [← Ordinal.opow_mul]
    have h2 : a * a = (ω : O) ^ (a + a) := by
      rw [Ordinal.opow_add, ha_eps]
    rw [h1, chi_opow M hE0 haa_lt, h2, chi_opow M hE0 h2a_lt,
      chi_add M a (one_lt_of_eps ha_eps).pos.ne']
    simpa only [baseΩ_zero] using chi_Omega0 (Ω := baseΩ a)
  have hmu1 : muBase τ a = (ω : O) ^ (a ^ a + 1) := by
    unfold muBase
    rw [muOp_eq L hω_dvd har, hit, hchi, Nat.cast_one, Nat.cast_zero, add_zero]
  have hmu2 : muBase τ a = a ^ (a ^ a) * ω := by
    rw [hmu1, Ordinal.opow_add_one]
    have h1a : (1 : O) + a = a := by
      have hωa : ω ≤ a := by
        calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
          _ ≤ (ω : O) ^ a := (Ordinal.isNormal_opow one_lt_omega0).monotone (one_lt_of_eps ha_eps).le
          _ = a := ha_eps
      have hsub : ω + (a - ω) = a := Ordinal.add_sub_cancel_of_le hωa
      rw [← hsub, ← add_assoc, Ordinal.one_add_omega0]
    have hmul : a * a ^ a = a ^ a := by
      calc a * a ^ a = a ^ (1 : O) * a ^ a := by rw [Ordinal.opow_one]
        _ = a ^ (1 + a) := (Ordinal.opow_add a 1 a).symm
        _ = a ^ a := by rw [h1a]
    have hpow : (ω : O) ^ (a ^ a) = a ^ (a ^ a) := by
      calc (ω : O) ^ (a ^ a) = (ω : O) ^ (a * a ^ a) := by rw [hmul]
        _ = ((ω : O) ^ a) ^ (a ^ a) := Ordinal.opow_mul ω a (a ^ a)
        _ = a ^ (a ^ a) := by rw [ha_eps]
    rw [hpow]
  exact ⟨hmu1, hmu2⟩

end AllBasePowerSpineAndLvoMu

/-! ### 4. Unconditional `< nextEps` Bounds & Conditional Coupled `RelStops` Bridge Through `relSVO τ` and `relLVO τ` -/

section CoupledBridgeAndRelStops

/-- **Unconditional** all-base `< nextEps` bounds at `relSvoStep τ (k + 1)`, `relSVO τ`, and
`relLVO τ` (directly from `HeightRelBaseWilkenMuTower.muBase_lt_nextEps_of_lt_relTowerID_one`). -/
theorem muBase_relSvoStep_succ_lt_nextEps {τ : O} (hτ : IsE1 τ) (k : ℕ) :
    muBase τ (relSvoStep τ (k + 1)) < nextEps (relSvoStep τ (k + 1)) := by
  obtain ⟨heps, hτ_lt, _, hlt_tower, _⟩ := relSvoStep_spec hτ (k + 1)
  exact HeightRelBaseWilkenMuTower.muBase_lt_nextEps_of_lt_relTowerID_one hτ heps hτ_lt hlt_tower

theorem muBase_relSVO_lt_nextEps {τ : O} (hτ : IsE1 τ) :
    muBase τ (relSVO τ) < nextEps (relSVO τ) := by
  obtain ⟨heps, _, hsvo_lt_lvo, hlvo_lt_tower, _⟩ := relSVO_spec hτ
  have hτ_lt : τ < relSVO τ := (relSvoStep_spec hτ 0).2.1.trans (relSvoStep_spec hτ 0).2.2.1
  exact HeightRelBaseWilkenMuTower.muBase_lt_nextEps_of_lt_relTowerID_one hτ heps hτ_lt
    (hsvo_lt_lvo.trans hlvo_lt_tower)

theorem muBase_relLVO_lt_nextEps {τ : O} (hτ : IsE1 τ) :
    muBase τ (relLVO τ) < nextEps (relLVO τ) := by
  obtain ⟨heps, hsvo_lt_lvo, hlvo_lt_tower, _⟩ := relLVO_spec hτ
  have hτ_lt : τ < relLVO τ :=
    (relSvoStep_spec hτ 0).2.1.trans ((relSvoStep_spec hτ 0).2.2.1.trans hsvo_lt_lvo)
  exact HeightRelBaseWilkenMuTower.muBase_lt_nextEps_of_lt_relTowerID_one hτ heps hτ_lt hlvo_lt_tower

/-- Generic conditional helper: for any epsilon `B ∈ (τ, relTowerID τ 1)`, if
`relMuAt τ α ≤ muBase τ α` holds for every epsilon `α ∈ (τ, B)`, then
`B ≤ firstIndex τ p 1`, `relKappa τ B = B`, and `RelStops τ B`. -/
theorem eps_le_firstIndex_one_of_relMuAt_le_muBase {τ B : O} (hτ : IsE1 τ)
    (hB_eps : IsEps B) (hτB : τ < B) (hB_tower : B < relTowerID τ 1)
    (hupper : ∀ α : O, τ < α → α < B → IsEps α → relMuAt τ α ≤ muBase τ α) :
    let p := addIndec_of_isE1 hτ
    B ≤ firstIndex τ p 1 ∧ relKappa τ B = B ∧ RelStops τ B := by
  intro p
  have hle : B ≤ firstIndex τ p 1 := by
    by_contra! hlt
    have hspec := DotLinkSixRelativeThresholdLeast.firstIndex_succ_isLeast_relative_mu p 0
    have h1_eps : IsEps (firstIndex τ p 1) := hspec.1.1
    have h1_lt : τ < firstIndex τ p 1 := hspec.1.2.1
    have h1_ge : nextEps (firstIndex τ p 1) ≤ relMuAt τ (firstIndex τ p 1) := by
      have h0 := HeightAllLevelTowerBridge.firstIndex_zero_of_eps h1_eps
        (addIndec_of_isE1 (.inr h1_eps))
      rw [← h0]
      exact hspec.1.2.2
    have h1_mu_lt : muBase τ (firstIndex τ p 1) < nextEps (firstIndex τ p 1) :=
      HeightRelBaseWilkenMuTower.muBase_lt_nextEps_of_lt_relTowerID_one hτ h1_eps h1_lt
        (hlt.trans hB_tower)
    exact ((hupper _ h1_lt hlt h1_eps).trans_lt h1_mu_lt).not_ge h1_ge
  obtain ⟨_, _, hfix⟩ := relKappa_eq_self_of_eps_le_firstIndex_one p hτB hle hB_eps
  have hcut : B < indexCut τ p := hle.trans_lt (index_lt_cut p 1)
  have hstops : RelStops τ B := by
    rw [← hfix]
    exact (relStops_relKappa_of_isSuccLimit (isSuccLimit_of_eps hB_eps)
      (fun η hη => has_before_indexCut p (hη.trans hcut))).2.2.2
  exact ⟨hle, hfix, hstops⟩

/-- Generic conditional strict helper: if additionally `relMuAt τ B ≤ muBase τ B`, then strictly
`B < firstIndex τ p 1`, `relLh τ B < nextEps B`, `relKappa τ (nextEps B) = nextEps B`, and
`RelStops τ (nextEps B)`. -/
theorem eps_lt_firstIndex_one_of_relMuAt_le_muBase {τ B : O} (hτ : IsE1 τ)
    (hB_eps : IsEps B) (hτB : τ < B) (hB_tower : B < relTowerID τ 1)
    (hupper : ∀ α : O, τ < α → α ≤ B → IsEps α → relMuAt τ α ≤ muBase τ α) :
    let p := addIndec_of_isE1 hτ
    B < firstIndex τ p 1 ∧
    relLh τ B < nextEps B ∧
    relKappa τ (nextEps B) = nextEps B ∧
    RelStops τ (nextEps B) := by
  intro p
  obtain ⟨hle, _, _⟩ := eps_le_firstIndex_one_of_relMuAt_le_muBase hτ hB_eps hτB hB_tower
    (fun α h1 h2 h3 => hupper α h1 h2.le h3)
  have hlt : B < firstIndex τ p 1 := by
    refine hle.lt_of_ne fun heq => ?_
    have hμ_ge : nextEps B ≤ relMuAt τ B := by
      have hspec := DotLinkSixRelativeThresholdLeast.firstIndex_succ_isLeast_relative_mu p 0
      rw [← heq] at hspec
      have h0 := HeightAllLevelTowerBridge.firstIndex_zero_of_eps hB_eps
        (addIndec_of_isE1 (.inr hB_eps))
      rw [← h0]
      exact hspec.1.2.2
    have hμ_lt : relMuAt τ B < nextEps B :=
      (hupper _ hτB le_rfl hB_eps).trans_lt
        (HeightRelBaseWilkenMuTower.muBase_lt_nextEps_of_lt_relTowerID_one hτ hB_eps hτB hB_tower)
    exact hμ_lt.not_ge hμ_ge
  have hL : relLh τ B < nextEps B :=
    relLh_lt_nextEps_of_eps_lt_firstIndex_one p hτB hlt hB_eps
  have hnext_lt : nextEps B < firstIndex τ p 1 :=
    DotLinkSixLimitHosts.firstIndex_succ_gt_nextEps p 0 hlt
  have hτnext : τ < nextEps B := hτB.trans (lt_nextEps _)
  obtain ⟨_, _, hfix_next⟩ :=
    relKappa_eq_self_of_eps_le_firstIndex_one p hτnext hnext_lt.le (nextEps_isEps _)
  have hstops_next : RelStops τ (nextEps B) := by
    rw [← hfix_next]
    exact (relStops_relKappa_of_isSuccLimit (isSuccLimit_of_eps (nextEps_isEps _))
      (fun η hη => has_before_indexCut p (hη.trans (hnext_lt.trans (index_lt_cut p 1))))).2.2.2
  exact ⟨hlt, hL, hfix_next, hstops_next⟩

/-- **Conditional All-Base Bridge at `relSVO τ` (`relMuAt τ ≤ muBase τ` below `relSVO τ`):**
yields `relSVO τ ≤ firstIndex τ p 1`, `relKappa τ (relSVO τ) = relSVO τ`, and `RelStops τ (relSVO τ)`. -/
theorem relSVO_le_firstIndex_one_of_relMuAt_le_muBase {τ : O} (hτ : IsE1 τ)
    (hupper : ∀ α : O, τ < α → α < relSVO τ → IsEps α → relMuAt τ α ≤ muBase τ α) :
    let p := addIndec_of_isE1 hτ
    relSVO τ ≤ firstIndex τ p 1 ∧ relKappa τ (relSVO τ) = relSVO τ ∧ RelStops τ (relSVO τ) := by
  obtain ⟨heps, _, hsvo_lt_lvo, hlvo_lt_tower, _⟩ := relSVO_spec hτ
  have hτ_lt : τ < relSVO τ := (relSvoStep_spec hτ 0).2.1.trans (relSvoStep_spec hτ 0).2.2.1
  exact eps_le_firstIndex_one_of_relMuAt_le_muBase hτ heps hτ_lt (hsvo_lt_lvo.trans hlvo_lt_tower) hupper

/-- **Conditional Strict All-Base Bridge at `relSVO τ`:**
yields `relSVO τ < firstIndex τ p 1` and `RelStops τ (nextEps (relSVO τ))`. -/
theorem relSVO_lt_firstIndex_one_of_relMuAt_le_muBase {τ : O} (hτ : IsE1 τ)
    (hupper : ∀ α : O, τ < α → α ≤ relSVO τ → IsEps α → relMuAt τ α ≤ muBase τ α) :
    let p := addIndec_of_isE1 hτ
    relSVO τ < firstIndex τ p 1 ∧
    relLh τ (relSVO τ) < nextEps (relSVO τ) ∧
    relKappa τ (nextEps (relSVO τ)) = nextEps (relSVO τ) ∧
    RelStops τ (nextEps (relSVO τ)) := by
  obtain ⟨heps, _, hsvo_lt_lvo, hlvo_lt_tower, _⟩ := relSVO_spec hτ
  have hτ_lt : τ < relSVO τ := (relSvoStep_spec hτ 0).2.1.trans (relSvoStep_spec hτ 0).2.2.1
  exact eps_lt_firstIndex_one_of_relMuAt_le_muBase hτ heps hτ_lt (hsvo_lt_lvo.trans hlvo_lt_tower) hupper

/-- **Conditional All-Base Bridge at `relLVO τ` (`relMuAt τ ≤ muBase τ` below `relLVO τ`):**
yields `relLVO τ ≤ firstIndex τ p 1`, `relKappa τ (relLVO τ) = relLVO τ`, and `RelStops τ (relLVO τ)`. -/
theorem relLVO_le_firstIndex_one_of_relMuAt_le_muBase {τ : O} (hτ : IsE1 τ)
    (hupper : ∀ α : O, τ < α → α < relLVO τ → IsEps α → relMuAt τ α ≤ muBase τ α) :
    let p := addIndec_of_isE1 hτ
    relLVO τ ≤ firstIndex τ p 1 ∧ relKappa τ (relLVO τ) = relLVO τ ∧ RelStops τ (relLVO τ) := by
  obtain ⟨heps, hsvo_lt_lvo, hlvo_lt_tower, _⟩ := relLVO_spec hτ
  have hτ_lt : τ < relLVO τ :=
    (relSvoStep_spec hτ 0).2.1.trans ((relSvoStep_spec hτ 0).2.2.1.trans hsvo_lt_lvo)
  exact eps_le_firstIndex_one_of_relMuAt_le_muBase hτ heps hτ_lt hlvo_lt_tower hupper

/-- **Conditional Strict All-Base Bridge at `relLVO τ`:**
yields `relLVO τ < firstIndex τ p 1` and `RelStops τ (nextEps (relLVO τ))`. -/
theorem relLVO_lt_firstIndex_one_of_relMuAt_le_muBase {τ : O} (hτ : IsE1 τ)
    (hupper : ∀ α : O, τ < α → α ≤ relLVO τ → IsEps α → relMuAt τ α ≤ muBase τ α) :
    let p := addIndec_of_isE1 hτ
    relLVO τ < firstIndex τ p 1 ∧
    relLh τ (relLVO τ) < nextEps (relLVO τ) ∧
    relKappa τ (nextEps (relLVO τ)) = nextEps (relLVO τ) ∧
    RelStops τ (nextEps (relLVO τ)) := by
  obtain ⟨heps, hsvo_lt_lvo, hlvo_lt_tower, _⟩ := relLVO_spec hτ
  have hτ_lt : τ < relLVO τ :=
    (relSvoStep_spec hτ 0).2.1.trans ((relSvoStep_spec hτ 0).2.2.1.trans hsvo_lt_lvo)
  exact eps_lt_firstIndex_one_of_relMuAt_le_muBase hτ heps hτ_lt hlvo_lt_tower hupper

end CoupledBridgeAndRelStops

/-! ### 5. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmegaMul4 : NONote := ⟨.oadd nOne.val 4 .zero, by decide⟩
private def nPowOmegaMul4 : NONote := ⟨.oadd nOmegaMul4.val 1 .zero, by decide⟩
private def nPowOmegaMul4End : NONote :=
  ⟨.oadd nOmegaMul4.val 1 (.oadd nOne.val 4 nOne.val), by decide⟩
private def nPowOmegaMul4Past : NONote :=
  ⟨.oadd nOmegaMul4.val 1 (.oadd nOne.val 4 nTwo.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω · 4)) = ω ^ (ω · 4) + ω · 4 + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaMul4 :
    endpoint nPowOmegaMul4.val = nPowOmegaMul4End.val := by decide

theorem r1calc_interval_omegaPowOmegaMul4_at_wall :
    intervalCheck nPowOmegaMul4 nPowOmegaMul4End = true := by decide

theorem r1calc_interval_omegaPowOmegaMul4_past_wall :
    intervalCheck nPowOmegaMul4 nPowOmegaMul4Past = false := by decide

end R1CalculatorChecks

end

end LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo

#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.opow_lt_Omega_succ
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.theta_two_one_formula_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.thetaLim_one_mul_add_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.thetaLim_one_mul_nat_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.thetaLim_one_mul_omega_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.theta_two_one_sq_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.thetaLim_one_sq_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.bigTheta_two_three_one_eq_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.bigTheta_two_three_zero_eq_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.opow_Omega1_lt_nest21_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.opow_Omega1_lt_thetaLimSup_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relSvoStep_one_eq_relGammaZero
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relSvoStep_base_one_eq
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relSVO_base_one_eq
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relLVO_eq_bigTheta
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relSvoStep_strictMono
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relLVO_spec
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relSVO_spec
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relSvoStep_spec
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.baseCard_eq_of_le_lt
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.baseΩ_one_eq_of_le_lt
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.thetaLim_base_zero_of_lt_nextEps
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.IT_omega1_mul_of_lt
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.IT_omega1_opow_of_pos_lt
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.chi_opow_succ
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.chi_opow_limit
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.muBase_relPower_succ
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.muBase_relPower_limit
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.muBase_relSvoStep_succ
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.muBase_relSVO
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.muBase_relLVO
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.muBase_relSvoStep_succ_lt_nextEps
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.muBase_relSVO_lt_nextEps
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.muBase_relLVO_lt_nextEps
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.eps_le_firstIndex_one_of_relMuAt_le_muBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.eps_lt_firstIndex_one_of_relMuAt_le_muBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relSVO_le_firstIndex_one_of_relMuAt_le_muBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relSVO_lt_firstIndex_one_of_relMuAt_le_muBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relLVO_le_firstIndex_one_of_relMuAt_le_muBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.relLVO_lt_firstIndex_one_of_relMuAt_le_muBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.r1calc_endpoint_omegaPowOmegaMul4
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.r1calc_interval_omegaPowOmegaMul4_at_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo.r1calc_interval_omegaPowOmegaMul4_past_wall
