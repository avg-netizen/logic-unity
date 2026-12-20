import LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand
import LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit
import LogicUnity.CrossRepo.HeightThetaGammaZero
import R1Calculator

/-!
# WILKEN-BRIDGE & HEIGHT: All-Base Relative Binary Veblen Band, `relGammaZero τ`, Exact `muBase τ`, `IsLeast` Thresholds, and Coupled `RelStops` Bridge

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) and Queue #1 (**HEIGHT**, `C = W`, `Stops` & `Rich`)
beyond `WilkenBridgeRelativeFirstBand` (A-R1685) from the first band `relPhiTwo τ` to the entire
relative binary Veblen band and `relGammaZero τ := thetaLim (baseΩ τ) 0 (baseΩ τ 1 * baseΩ τ 1)`
for **every Wilken base `τ ∈ E₁`** (`τ = 1 ∨ IsEps τ`).

### Main Results (all sorry-free, zero `native_decide`, standard axioms only)

1. **All-Base Level-1 Collapse (`thetaLim Ω 1`) and `relGammaZero τ` Placement:**
   - `theta_two_one_lt_Omega1_of_ladder`: for any `L : Ladder Ω` and `η < Ω 1`,
     `theta Ω 2 1 η = Ω 1 * ω ^ η` (and `thetaLim Ω 1 η = Ω 1 * ω ^ η`).
   - `theta_two_one_Omega1_of_ladder`: for any `L : Ladder Ω`,
     `theta Ω 2 1 (Ω 1) = Ω 1 * Ω 1` (and `thetaLim Ω 1 (Ω 1) = Ω 1 * Ω 1`).
   - `bigTheta_two_two_zero_eq_of_ladder`: `bigTheta Ω 2 2 0 = thetaLim Ω 0 (Ω 1 * Ω 1)`.
   - `relGammaZero_spec`: for every `τ ∈ E₁`, `IsEps (relGammaZero τ)` and
     `relPhiTwo τ < relGammaZero τ < relTowerID τ 1 < infOp τ`.
   - `relGammaZero_one_eq_gamma0`: `relGammaZero 1 = Γ₀`.

2. **Exact All-Base `muBase τ` Throughout the Binary Veblen Band and at `relGammaZero τ`:**
   - `omega1_mul_tlim_and_starLim`: for every `τ ∈ E₁` and `γ < infOp τ`,
     `TLim (baseΩ τ) 0 (baseΩ τ 1 * γ)`, `TLim (baseΩ τ) 1 (baseΩ τ 1 * γ)`,
     `baseΩ τ 1 * γ < baseΩ τ 1 * baseΩ τ 1 < nest (baseΩ τ) 2 1 < thetaLimSup (baseΩ τ) 1`,
     and `starLim (baseΩ τ) 0 (baseΩ τ 1 * γ) ≤ γ`.
   - `gamma_lt_thetaLim_mul_add`: for every `τ ∈ E₁`, `0 < γ < infOp τ`, and `η < infOp τ`,
     `γ < thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η)` (unconditionally, even for `γ ≥ relGammaZero τ`!).
   - **`muBase_thetaLim_mul_add`**: for every `τ ∈ E₁`, `0 < γ < infOp τ`, and `η < infOp τ`,
     **`muBase τ (thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η)) = ω ^ γ`**.
   - **`muBase_relGammaZero`**: for every `τ ∈ E₁`,
     **`muBase τ (relGammaZero τ) = ω ^ (relGammaZero τ + 1) = relGammaZero τ * ω`**.

3. **All-Base Exhaustive Decomposition Below `relGammaZero τ` & Exact `IsLeast` Thresholds:**
   - `eps_lt_relGammaZero_decomp`: every epsilon `α ∈ (τ, relGammaZero τ)` has the exact form
     `α = thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η)` with `0 < γ < α`, `η < α`, and `muBase τ α = ω ^ γ < α`.
   - **`thetaLim_mul_isLeast_muBase_ge_opow`**: for every `τ ∈ E₁` and every `1 ≤ γ < relGammaZero τ`,
     `thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ)` is the exact least epsilon `α ∈ (τ, infOp τ)` with
     `ω ^ γ ≤ muBase τ α` (generalizing `relPhiTwo_isLeast_muBase_gt_omega` from `γ = 2` to all `1 ≤ γ < relGammaZero τ`).
   - **`relGammaZero_isLeast_self_le_muBase`**: for every `τ ∈ E₁`, `relGammaZero τ` is the exact
     least epsilon `α ∈ (τ, infOp τ)` with `α ≤ muBase τ α`.

4. **Coupled Native-vs-Wilken & `HEIGHT` (`Stops` / `Rich`) All-Base Bridge Through `relGammaZero τ`:**
   - Unconditional: `muBase_relGammaZero_lt_nextEps` and `rel_mu_bridge_below_relGammaZero_unconditional`
     (for every epsilon `α ∈ (τ, min (relGammaZero τ) (firstIndex τ p 1))`, `relKappa τ α = α` and
     `muBase τ α < α < nextEps α`).
   - Conditional on `relMuAt τ ≤ muBase τ` below `relGammaZero τ` (explicitly labeled conditional):
     `relGammaZero_le_firstIndex_one_of_relMuAt_le_muBase` (`relGammaZero τ ≤ firstIndex τ p 1`,
     `relKappa τ (relGammaZero τ) = relGammaZero τ`, `RelStops τ (relGammaZero τ)`) and
     `relGammaZero_lt_firstIndex_one_of_relMuAt_le_muBase` (strict `< firstIndex τ p 1` and
     `RelStops τ (nextEps (relGammaZero τ))` when also `relMuAt τ (relGammaZero τ) ≤ muBase τ (relGammaZero τ)`).

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open DotAnswerCoreWall (O)
open RnCarlson2016Part1Sec2 (AddIndec)
open RelativeKappaWallRecurrence (relKappa relLh)
open DotLinkSixCanonicalChains (firstIndex)
open DotLinkSixRelativeThresholdLeast (relMuAt)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open HeightStopsEpsilonBoundary (RelStops)
open HeightRelBaseWilkenMuTower
  (relTowerID isEps_relTowerID lt_relTowerID relTowerID_lt_infOp
   nest_lt_thetaLimSup_of_ladder thetaSup_eq_thetaLim_nest_of_ladder
   not_sub_nest_of_lt_Omega_one_of_ladder)
open HeightThetaGammaZero
  (mul_omega_le_of_principal_add theta_std_two_zero_Omega1_sq)
open Wilken2021W22Witness (theta0_data theta0_argD)
open WilkenBridgeRelativeFirstBand
  (addIndec_of_isE1 relPhiTwo relPhiTwo_spec
   relKappa_eq_self_of_eps_le_firstIndex_one relLh_lt_nextEps_of_eps_lt_firstIndex_one)
open HeightRelStopsThirdEps (relStops_relKappa_of_isSuccLimit)
open DotLinkSixRelativeChainCut (indexCut index_lt_cut has_before_indexCut)

noncomputable section

/-! ### 1. All-Base Level-1 Collapse (`thetaLim Ω 1`) and `relGammaZero τ` Placement -/

section AllBaseLevelOneAndGammaZero

/-- For any ladder `L : Ladder Ω`, `ω ^ α < Ω 1` for all `α < Ω 1`. -/
theorem opow_omega_lt_Omega_one {Ω : ℕ → O} (L : Ladder Ω) {α : O} (h : α < Ω 1) :
    (ω : O) ^ α < Ω 1 := by
  calc (ω : O) ^ α < (ω : O) ^ Ω 1 := (Ordinal.isNormal_opow one_lt_omega0).strictMono h
    _ = Ω 1 := mu_eps_succ L 0

/-- For any ladder `L : Ladder Ω` and `m : ℕ`, `Ω (m + 1)` is closed under multiplication. -/
theorem mul_lt_Omega_succ {Ω : ℕ → O} (L : Ladder Ω) {m : ℕ} {a b : O}
    (ha : a < Ω (m + 1)) (hb : b < Ω (m + 1)) : a * b < Ω (m + 1) :=
  mu_mul_closed (mu_eps_succ L m) ha hb

theorem isPrincipal_add_Omega1_mul_opow {Ω : ℕ → O} (L : Ladder Ω) (η : O) :
    IsPrincipal (· + ·) (Ω 1 * (ω : O) ^ η) := by
  rcases eq_or_ne η 0 with rfl | hne
  · simpa using L.principal 1
  · have hgt : (1 : O) < (ω : O) ^ η := by
      have hpos : (0 : O) < η := pos_iff_ne_zero.2 hne
      simpa [opow_zero] using (Ordinal.isNormal_opow one_lt_omega0).strictMono hpos
    exact isPrincipal_add_mul_of_isPrincipal_add (Ω 1) hgt.ne' (isPrincipal_add_omega0_opow η)

theorem isPrincipal_add_Omega1_sq {Ω : ℕ → O} (L : Ladder Ω) :
    IsPrincipal (· + ·) (Ω 1 * Ω 1) :=
  isPrincipal_add_mul_of_isPrincipal_add (Ω 1) (L.one_lt 0).ne' (L.principal 1)

/-- For any ladder `L : Ladder Ω` and every `η < Ω 1`, `theta Ω 2 1 η = Ω 1 * ω ^ η`. -/
theorem theta_two_one_lt_Omega1_of_ladder {Ω : ℕ → O} (L : Ladder Ω) {η : O} (hη : η < Ω 1) :
    theta Ω 2 1 η = Ω 1 * (ω : O) ^ η := by
  induction η using Ordinal.lt_wf.induction with
  | h η ih =>
    have hlt2 : theta Ω 2 1 η < Ω 2 :=
      theta_lt_of_lt (by omega) L (hη.trans (L.lt_succ 1))
    apply le_antisymm
    · have hcand_lt : Ω 1 * (ω : O) ^ η < Ω 2 :=
        mul_lt_Omega_succ L (L.lt_succ 1) ((opow_omega_lt_Omega_one L hη).trans (L.lt_succ 1))
      refine theta_le_of_candidate (by omega) ⟨hcand_lt, fun x hx _ => ?_, Hull.lowΩ hη⟩
      have hclosed : ∀ y, C Ω 2 1 η (Ω 1 * (ω : O) ^ η) y → y < Ω 1 * (ω : O) ^ η := by
        intro y hy
        induction hy with
        | lowΩ h =>
          have h1 : (1 : O) ≤ (ω : O) ^ η := by
            simpa [opow_zero] using (Ordinal.isNormal_opow one_lt_omega0).monotone (bot_le : (0 : O) ≤ η)
          exact h.trans_le (by simpa using mul_le_mul_right h1 (Ω 1))
        | lowβ h => exact h
        | add _ _ ih1 ih2 => exact isPrincipal_add_Omega1_mul_opow L η ih1 ih2
        | high hk hn _ _ _ => omega
        | @self ξ hξ _ _ =>
          rw [ih ξ hξ (hξ.trans hη)]
          exact mul_lt_mul_of_pos_left ((Ordinal.isNormal_opow one_lt_omega0).strictMono hξ) (L.pos 1)
      exact hclosed x hx
    · rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨ξ, rfl⟩ | hlim
      · rw [opow_zero, mul_one, theta_zero (by omega) L]
      · rw [Order.succ_eq_add_one] at hη ⊢
        have hξ : ξ < Ω 1 := (lt_add_one ξ).trans hη
        have hlt_ξ : theta Ω 2 1 ξ < Ω 2 :=
          theta_lt_of_lt (by omega) L (hξ.trans (L.lt_succ 1))
        have hstep : Ω 1 * (ω : O) ^ ξ < theta Ω 2 1 (ξ + 1) := by
          rw [← ih ξ (lt_add_one ξ) hξ]
          exact theta_lt_theta (by omega) (lt_add_one ξ) hlt2 (Hull.lowΩ hξ) hlt_ξ
        rw [opow_add, opow_one, ← mul_assoc]
        exact mul_omega_le_of_principal_add (theta_principal (by omega) L) hstep
      · have hnorm : Order.IsNormal (fun x : O => Ω 1 * (ω : O) ^ x) :=
          (Ordinal.isNormal_mul_right (L.pos 1)).comp (Ordinal.isNormal_opow one_lt_omega0)
        refine (Order.isNormal_iff.1 hnorm).2 η hlim _ fun ξ hξ => ?_
        have hξ1 : ξ < Ω 1 := hξ.trans hη
        have hlt_ξ : theta Ω 2 1 ξ < Ω 2 :=
          theta_lt_of_lt (by omega) L (hξ1.trans (L.lt_succ 1))
        rw [← ih ξ hξ hξ1]
        exact (theta_lt_theta (by omega) hξ hlt2 (Hull.lowΩ hξ1) hlt_ξ).le

/-- For any ladder `L : Ladder Ω`, `theta Ω 2 1 (Ω 1) = Ω 1 * Ω 1`. -/
theorem theta_two_one_Omega1_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    theta Ω 2 1 (Ω 1) = Ω 1 * Ω 1 := by
  have hlt2 : theta Ω 2 1 (Ω 1) < Ω 2 :=
    theta_lt_of_lt (by omega) L (L.lt_succ 1)
  apply le_antisymm
  · have hcand_lt : Ω 1 * Ω 1 < Ω 2 := mul_lt_Omega_succ L (L.lt_succ 1) (L.lt_succ 1)
    have hmem : C Ω 2 1 (Ω 1) (Ω 1 * Ω 1) (Ω 1) := by
      have h0 : C Ω 2 1 (Ω 1) (Ω 1 * Ω 1) 0 := Hull.lowΩ (L.pos 1)
      have hself : C Ω 2 1 (Ω 1) (Ω 1 * Ω 1) (theta Ω 2 1 0) :=
        Hull.self (L.pos 1) h0
      rwa [theta_zero (by omega) L] at hself
    refine theta_le_of_candidate (by omega) ⟨hcand_lt, fun x hx _ => ?_, hmem⟩
    have hclosed : ∀ y, C Ω 2 1 (Ω 1) (Ω 1 * Ω 1) y → y < Ω 1 * Ω 1 := by
      intro y hy
      induction hy with
      | lowΩ h =>
        exact h.trans (by simpa using mul_lt_mul_of_pos_left (L.one_lt 0) (L.pos 1))
      | lowβ h => exact h
      | add _ _ ih1 ih2 => exact isPrincipal_add_Omega1_sq L ih1 ih2
      | high hk hn _ _ _ => omega
      | @self ξ hξ _ _ =>
        rw [theta_two_one_lt_Omega1_of_ladder L hξ]
        exact mul_lt_mul_of_pos_left (opow_omega_lt_Omega_one L hξ) (L.pos 1)
    exact hclosed x hx
  · have hnorm : Order.IsNormal (fun x : O => Ω 1 * x) := Ordinal.isNormal_mul_right (L.pos 1)
    refine (Order.isNormal_iff.1 hnorm).2 (Ω 1) (L.isSuccLimit 0) _ fun ξ hξ => ?_
    have hξ2 : theta Ω 2 1 ξ < Ω 2 := theta_lt_of_lt (by omega) L (hξ.trans (L.lt_succ 1))
    have hstep : Ω 1 * ξ ≤ Ω 1 * (ω : O) ^ ξ :=
      mul_le_mul_right (Ordinal.right_le_opow ξ one_lt_omega0) (Ω 1)
    rw [← theta_two_one_lt_Omega1_of_ladder L hξ] at hstep
    exact hstep.trans (theta_lt_theta (by omega) hξ hlt2 (Hull.lowΩ hξ) hξ2).le

/-- For any ladder `L : Ladder Ω` and `η < Ω 1`, `thetaLim Ω 1 η = Ω 1 * ω ^ η`. -/
theorem thetaLim_one_lt_Omega1_of_ladder {Ω : ℕ → O} (L : Ladder Ω) {η : O} (hη : η < Ω 1) :
    thetaLim Ω 1 η = Ω 1 * (ω : O) ^ η := by
  have hdom : η < dom Ω 2 1 := by simpa [dom] using hη.trans (L.lt_succ 1)
  rw [thetaLim_eq_of_lt_dom L (by decide : (1 : ℕ) < 2) hdom]
  exact theta_two_one_lt_Omega1_of_ladder L hη

/-- For any ladder `L : Ladder Ω`, `thetaLim Ω 1 (Ω 1) = Ω 1 * Ω 1`. -/
theorem thetaLim_one_Omega1_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    thetaLim Ω 1 (Ω 1) = Ω 1 * Ω 1 := by
  have hdom : Ω 1 < dom Ω 2 1 := by simpa [dom] using L.lt_succ 1
  rw [thetaLim_eq_of_lt_dom L (by decide : (1 : ℕ) < 2) hdom]
  exact theta_two_one_Omega1_of_ladder L

/-- For any ladder `L : Ladder Ω`, `Ω 1 * Ω 1 < nest Ω 2 1 < thetaLimSup Ω 1`. -/
theorem Omega1_sq_lt_nest21_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    Ω 1 * Ω 1 < nest Ω 2 1 := by
  have hnest : nest Ω 2 1 = thetaLim Ω 1 (Ω 2) := by
    rw [nest, if_pos (by decide : (1 : ℕ) < 2), nest, if_neg (lt_irrefl _), thetaLim_zero L 2]
  rw [← thetaLim_one_Omega1_of_ladder L, hnest]
  have hdom1 : Ω 1 < thetaLimSup Ω 2 := (L.lt_succ 1).trans (Omega_lt_thetaLimSup L 1)
  have hdom2 : Ω 2 < thetaLimSup Ω 2 := Omega_lt_thetaLimSup L 1
  refine (thetaLim_lt_thetaLim_iff L hdom1 hdom2).2 (.inl ⟨L.lt_succ 1, ?_⟩)
  have hst : starLim Ω 1 (Ω 1) ≤ Ω 1 := by
    have hT : TLim Ω 2 (Ω 1) := .lowΩ (L.lt_succ 1)
    exact starLim_le_self (m := 1) L hT (L.lt_succ 1)
  have hΩ1_lt : Ω 1 < thetaLim Ω 1 (Ω 2) := by
    rw [← thetaLim_zero L 1]
    have hdom0 : (0 : O) < thetaLimSup Ω 2 := (L.pos 2).trans (Omega_lt_thetaLimSup L 1)
    refine (thetaLim_lt_thetaLim_iff L hdom0 hdom2).2 (.inl ⟨L.pos 2, ?_⟩)
    have h0 : starLim Ω 1 0 = 0 := by
      rcases starLim_mem L (TLim.lowΩ (L.pos 2) : TLim Ω 2 0) with hz | hmem
      · exact hz
      · exact ((L.pos 1).not_ge
          (hmem.2.2.1.trans (starLim_le_self (m := 1) L (.lowΩ (L.pos 2)) (L.pos 2)))).elim
    rw [h0]; exact thetaLim_pos L 1 _
  exact hst.trans_lt hΩ1_lt

theorem Omega1_sq_lt_thetaLimSup_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    Ω 1 * Ω 1 < thetaLimSup Ω 1 :=
  (Omega1_sq_lt_nest21_of_ladder L).trans
    (nest_lt_thetaLimSup_of_ladder L (n := 2) (m := 1) (by omega))

/-- For any ladder `L : Ladder Ω`, `bigTheta Ω 2 2 0 = thetaLim Ω 0 (Ω 1 * Ω 1)`. -/
theorem bigTheta_two_two_zero_eq_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    bigTheta Ω 2 2 0 = thetaLim Ω 0 (Ω 1 * Ω 1) := by
  have h1 : bigTheta Ω 2 2 0 = theta Ω 2 0 (bigTheta Ω 2 2 1) :=
    bigTheta_of_lt (Ω := Ω) (n := 2) (k := 2) (j := 0) (by omega)
  have h2 : bigTheta Ω 2 2 1 = (theta Ω 2 1)^[2] 0 :=
    bigTheta_top (Ω := Ω) (n := 2) (k := 2) (j := 1) (by omega)
  rw [h1, h2]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [theta_zero (by omega) L, theta_two_one_Omega1_of_ladder L]
  have hdom : Ω 1 * Ω 1 < dom Ω 2 0 := by
    have hlt : bigTheta Ω 2 2 1 < thetaSup Ω 2 1 := lt_thetaSup L (by omega) 2
    rw [h2] at hlt
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hlt
    rw [theta_zero (by omega) L, theta_two_one_Omega1_of_ladder L] at hlt
    simpa [dom] using hlt
  exact (thetaLim_eq_of_lt_dom L (by decide : (0 : ℕ) < 2) hdom).symm

/-- The relative Feferman–Schütte ordinal above `τ ∈ E₁`:
`relGammaZero τ := thetaLim (baseΩ τ) 0 (baseΩ τ 1 * baseΩ τ 1)`. At `τ = 1`, this is `Γ₀`. -/
noncomputable def relGammaZero (τ : O) : O :=
  thetaLim (baseΩ τ) 0 (baseΩ τ 1 * baseΩ τ 1)

theorem relGammaZero_eq_bigTheta {τ : O} (hτ : IsE1 τ) :
    relGammaZero τ = bigTheta (baseΩ τ) 2 2 0 :=
  (bigTheta_two_two_zero_eq_of_ladder (baseLadder hτ)).symm

theorem relGammaZero_one_eq_gamma0 : relGammaZero 1 = Γ₀ := by
  rw [relGammaZero_eq_bigTheta (.inl rfl), baseΩ_one]
  exact HeightThetaGammaZero.bigTheta_std_two_two_zero_eq_gamma0

private theorem sub_zero_of_sub_one {Ω : ℕ → O} {y x : O} (h : Sub Ω 1 y x) : Sub Ω 0 y x := by
  induction h with
  | refl => exact Sub.refl
  | summand h1 h2 _ ih => exact Sub.summand h1 h2 ih
  | app hk hlt _ ih => exact Sub.app (Nat.zero_le _) hlt ih

private theorem starLim_zero_Omega1_sq_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    starLim Ω 0 (Ω 1 * Ω 1) = 0 := by
  have hsq : Ω 1 * Ω 1 = thetaLim Ω 1 (Ω 1) := (thetaLim_one_Omega1_of_ladder L).symm
  have hΩ1 : Ω 1 = nest Ω 1 1 := by
    rw [nest, if_neg (lt_irrefl _), thetaLim_zero L 1]
  have hT1 : TLim Ω 1 (Ω 1) := by
    rw [← thetaLim_zero L 1]; exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))
  have hTsq : TLim Ω 1 (Ω 1 * Ω 1) := by
    rw [hsq]; exact .high le_rfl ((L.lt_succ 1).trans (L.lt_succ 2)) hT1
  rcases starLim_mem L hTsq with hz | hmem
  · exact hz
  · exfalso
    have hpos : 0 < starLim Ω 0 (Ω 1 * Ω 1) := (L.pos 0).trans_le hmem.2.2.1
    have hlt1 : starLim Ω 0 (Ω 1 * Ω 1) < Ω 1 := hmem.2.2.2
    have hsub0 : Sub Ω 0 (starLim Ω 0 (Ω 1 * Ω 1)) (thetaLim Ω 1 (Ω 1)) :=
      hsq ▸ sub_zero_of_sub_one hmem.1
    have hdom : Ω 1 < thetaLimSup Ω 2 := (L.lt_succ 1).trans (Omega_lt_thetaLimSup L 1)
    rcases Sub.app_cases L hsub0 hdom with heq | ⟨_, hs'⟩
    · exact hlt1.not_ge (heq ▸ Omega_le_thetaLim L 1 _)
    · have hs'' : Sub Ω 0 (starLim Ω 0 (Ω 1 * Ω 1)) (nest Ω 1 1) := hΩ1 ▸ hs'
      exact not_sub_nest_of_lt_Omega_one_of_ladder L le_rfl le_rfl hpos hlt1 hs''

/-- Basic placement of `relGammaZero τ` for every `τ ∈ E₁`:
`IsEps (relGammaZero τ)` and `relPhiTwo τ < relGammaZero τ < relTowerID τ 1 < infOp τ`. -/
theorem relGammaZero_spec {τ : O} (hτ : IsE1 τ) :
    IsEps (relGammaZero τ) ∧
    relPhiTwo τ < relGammaZero τ ∧
    relGammaZero τ < relTowerID τ 1 ∧
    relGammaZero τ < infOp τ := by
  let L := baseLadder hτ
  have hdom : baseΩ τ 1 * baseΩ τ 1 < thetaLimSup (baseΩ τ) 1 :=
    Omega1_sq_lt_thetaLimSup_of_ladder L
  have hge : baseΩ τ 1 ≤ baseΩ τ 1 * baseΩ τ 1 :=
    Ordinal.le_mul_left (baseΩ τ 1) (L.pos 1)
  have heps : IsEps (relGammaZero τ) := ((thetaLim_epsilon_iff L hdom).2 hge).1
  have hφ_lt : relPhiTwo τ < relGammaZero τ := by
    unfold relPhiTwo relGammaZero
    have hdom2 : baseΩ τ 1 * 2 < thetaLimSup (baseΩ τ) 1 := by
      have h := WilkenBridgeRelativeFirstBand.omega1_mul_nat_lt_thetaLimSup L 2
      simpa using h
    have harg : baseΩ τ 1 * 2 < baseΩ τ 1 * baseΩ τ 1 :=
      mul_lt_mul_of_pos_left
        ((show (2 : O) < ω by simpa using Ordinal.natCast_lt_omega0 2).trans (omega0_lt_Omega_succ L))
        (L.pos 1)
    have hst : starLim (baseΩ τ) 0 (baseΩ τ 1 * 2) < relGammaZero τ := by
      have hst0 : starLim (baseΩ τ) 0 (baseΩ τ 1 * 2) = 0 := by
        have hT1 : TLim (baseΩ τ) 1 (baseΩ τ 1) := by
          rw [← thetaLim_zero L 1]; exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))
        have hle := starLim_add_le (m := 0) L hT1 hT1
        rw [← Ordinal.mul_two] at hle
        have h0 : starLim (baseΩ τ) 0 (baseΩ τ 1) = 0 := by
          have hnest1 : baseΩ τ 1 = nest (baseΩ τ) 1 1 := by
            rw [nest, if_neg (lt_irrefl _), thetaLim_zero L 1]
          rw [hnest1]
          rcases starLim_mem L (hnest1 ▸ hT1) with hz | hmem
          · exact hz
          · exfalso
            have hpos := (L.pos 0).trans_le hmem.2.2.1
            have hsub0 : Sub (baseΩ τ) 0 (starLim (baseΩ τ) 0 (nest (baseΩ τ) 1 1))
                (nest (baseΩ τ) 1 1) := by
              have H : ∀ x, Sub (baseΩ τ) 1 (starLim (baseΩ τ) 0 (nest (baseΩ τ) 1 1)) x →
                  Sub (baseΩ τ) 0 (starLim (baseΩ τ) 0 (nest (baseΩ τ) 1 1)) x := by
                intro x hs
                induction hs with
                | refl => exact Sub.refl
                | summand h1 h2 _ ih => exact Sub.summand h1 h2 ih
                | app hk hlt _ ih => exact Sub.app (Nat.zero_le _) hlt ih
              exact H _ hmem.1
            exact not_sub_nest_of_lt_Omega_one_of_ladder L le_rfl le_rfl hpos hmem.2.2.2 hsub0
        rw [h0, max_self] at hle
        exact le_antisymm hle zero_le
      rw [hst0]; exact thetaLim_pos L 0 _
    exact (thetaLim_lt_thetaLim_iff L hdom2 hdom).2 (.inl ⟨harg, hst⟩)
  have hlt1 : relGammaZero τ < relTowerID τ 1 := by
    unfold relGammaZero relTowerID
    rw [thetaSup_eq_thetaLim_nest_of_ladder L 1]
    exact (thetaLim_lt_thetaLim_iff L hdom (nest_lt_thetaLimSup_of_ladder L (by omega))).2
      (.inl ⟨Omega1_sq_lt_nest21_of_ladder L,
        (starLim_zero_Omega1_sq_of_ladder L).symm ▸ thetaLim_pos L 0 _⟩)
  exact ⟨heps, hφ_lt, hlt1, hlt1.trans (relTowerID_lt_infOp hτ 1)⟩

end AllBaseLevelOneAndGammaZero

/-! ### 2. Exact All-Base `muBase τ` Throughout the Binary Veblen Band and at `relGammaZero τ` -/

section AllBaseBinaryVeblenMu

private theorem sub_opow_log_lt_local {y : O} (hy : 0 < y) : y - (ω : O) ^ (log ω y) < y := by
  let p : O := (ω : O) ^ (log ω y)
  have hple : p ≤ y := opow_log_le_self ω hy.ne'
  have hp_pos : 0 < p := opow_pos _ omega0_pos
  have hlt : y < p * ω := by
    rw [← opow_add_one]
    exact Ordinal.lt_opow_succ_log_self one_lt_omega0 y
  by_contra hge
  push Not at hge
  have hadd : p + y = y :=
    le_antisymm ((add_le_add_right hge p).trans_eq (Ordinal.add_sub_cancel_of_le hple)) le_add_self
  have hmul : ∀ n : ℕ, p * (n : O) + y = y := by
    intro n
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

/-- For any ladder `L : Ladder Ω` and any `e < Ω 1` with `TLim Ω 0 e`,
`starLim Ω 0 (thetaLim Ω 1 e) ≤ e`. -/
private theorem starLim_zero_thetaLim_one_le {Ω : ℕ → O} (L : Ladder Ω) {e : O}
    (heΩ : e < Ω 1) (heT : TLim Ω 0 e) :
    starLim Ω 0 (thetaLim Ω 1 e) ≤ e := by
  have heT1 : TLim Ω 1 e := TLim_mono L heT 1 (by decide)
  have hTth : TLim Ω 1 (thetaLim Ω 1 e) :=
    .high le_rfl ((heΩ.trans (L.lt_succ 1)).trans (L.lt_succ 2)) heT1
  rcases starLim_mem L hTth with hz | hmem
  · rw [hz]; exact zero_le
  · have hdom : e < thetaLimSup Ω 2 := (heΩ.trans (L.lt_succ 1)).trans (Omega_lt_thetaLimSup L 1)
    rcases Sub.app_cases L hmem.1 hdom with heq | ⟨_, hs'⟩
    · exact (hmem.2.2.2.not_ge (heq.symm ▸ Omega_le_thetaLim L 1 e)).elim
    · exact Sub.le_of_lt_Omega L hs' heΩ

/-- For every `τ ∈ E₁` and every `γ < infOp τ`, `baseΩ τ 1 * γ` is in `TLim 0` and `TLim 1`,
lies strictly below `baseΩ τ 1 * baseΩ τ 1 < thetaLimSup (baseΩ τ) 1`, and has
`starLim (baseΩ τ) 0 (baseΩ τ 1 * γ) ≤ γ`. -/
theorem omega1_mul_tlim_and_starLim {τ : O} (hτ : IsE1 τ) {γ : O} (hγ : γ < infOp τ) :
    TLim (baseΩ τ) 0 (baseΩ τ 1 * γ) ∧
    TLim (baseΩ τ) 1 (baseΩ τ 1 * γ) ∧
    baseΩ τ 1 * γ < baseΩ τ 1 * baseΩ τ 1 ∧
    baseΩ τ 1 * γ < thetaLimSup (baseΩ τ) 1 ∧
    starLim (baseΩ τ) 0 (baseΩ τ 1 * γ) ≤ γ := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have hγΩ : γ < Ω 1 := hγ.trans (oneInf_lt L)
  have hsq : Ω 1 * γ < Ω 1 * Ω 1 := mul_lt_mul_of_pos_left hγΩ (L.pos 1)
  have hdom : Ω 1 * γ < thetaLimSup Ω 1 := hsq.trans (Omega1_sq_lt_thetaLimSup_of_ladder L)
  have hmain : ∀ x, x < infOp τ →
      TLim Ω 0 (Ω 1 * x) ∧ TLim Ω 1 (Ω 1 * x) ∧ starLim Ω 0 (Ω 1 * x) ≤ x := by
    intro x
    induction x using Ordinal.lt_wf.induction with
    | h x ih =>
      intro hx
      rcases eq_zero_or_pos x with rfl | hxpos
      · rw [mul_zero]
        refine ⟨.lowΩ (L.pos 0), .lowΩ (L.pos 1), ?_⟩
        rcases starLim_mem L (TLim.lowΩ (L.pos 1) : TLim Ω 1 0) with hz | hmem
        · rw [hz]
        · exact ((L.pos 0).not_ge
            (hmem.2.2.1.trans (starLim_le_self (m := 0) L (.lowΩ (L.pos 1)) (L.pos 1)))).elim
      · let e := log ω x
        let p := (ω : O) ^ e
        let r := x - p
        have hple : p ≤ x := opow_log_le_self ω hxpos.ne'
        have hx_eq : p + r = x := Ordinal.add_sub_cancel_of_le hple
        have hr_lt : r < x := sub_opow_log_lt_local hxpos
        have he_le : e ≤ x := log_le_self ω x
        have heW : e < infOp τ := he_le.trans_lt hx
        have heΩ : e < Ω 1 := heW.trans (oneInf_lt L)
        have heT0 : TLim Ω 0 e := (TLim_zero_iff_lt_oneInf L heΩ).2 heW
        have heT1 : TLim Ω 1 e := TLim_mono L heT0 1 (by decide)
        have hp_eq : Ω 1 * p = thetaLim Ω 1 e := (thetaLim_one_lt_Omega1_of_ladder L heΩ).symm
        have hTp0 : TLim Ω 0 (Ω 1 * p) := by
          rw [hp_eq]; exact .high (by decide) ((heΩ.trans (L.lt_succ 1)).trans (L.lt_succ 2)) heT0
        have hTp1 : TLim Ω 1 (Ω 1 * p) := by
          rw [hp_eq]; exact .high le_rfl ((heΩ.trans (L.lt_succ 1)).trans (L.lt_succ 2)) heT1
        obtain ⟨hTr0, hTr1, hst_r⟩ := ih r hr_lt (hr_lt.trans hx)
        have hmul_eq : Ω 1 * x = Ω 1 * p + Ω 1 * r := by
          rw [← mul_add, hx_eq]
        refine ⟨hmul_eq ▸ .add hTp0 hTr0, hmul_eq ▸ .add hTp1 hTr1, ?_⟩
        rw [hmul_eq]
        have hle := starLim_add_le (m := 0) L hTp1 hTr1
        have hst_p : starLim Ω 0 (Ω 1 * p) ≤ e := by
          rw [hp_eq]; exact starLim_zero_thetaLim_one_le L heΩ heT0
        exact hle.trans (max_le (hst_p.trans he_le) (hst_r.trans hr_lt.le))
  obtain ⟨hT0, hT1, hst⟩ := hmain γ hγ
  exact ⟨hT0, hT1, hsq, hdom, hst⟩

/-- For every `τ ∈ E₁`, `γ < infOp τ`, and `η < infOp τ`, `baseΩ τ 1 * γ + η < thetaLimSup (baseΩ τ) 1`. -/
theorem omega1_mul_add_lt_thetaLimSup {τ : O} (hτ : IsE1 τ) {γ η : O}
    (hγ : γ < infOp τ) (hη : η < infOp τ) :
    baseΩ τ 1 * γ + η < thetaLimSup (baseΩ τ) 1 := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have hηΩ : η < Ω 1 := hη.trans (oneInf_lt L)
  have hsq : Ω 1 * γ < Ω 1 * Ω 1 := (omega1_mul_tlim_and_starLim hτ hγ).2.2.1
  have hlt_sq : Ω 1 * γ + η < Ω 1 * Ω 1 :=
    isPrincipal_add_Omega1_sq L hsq (hηΩ.trans (by simpa using mul_lt_mul_of_pos_left (L.one_lt 0) (L.pos 1)))
  exact hlt_sq.trans (Omega1_sq_lt_thetaLimSup_of_ladder L)

/-- Every ordinal `e` whose Cantor normal form summands are all `< α` (with `IsPrincipal (· + ·) α`
and `0 < α`) satisfies `e < α`. -/
private theorem lt_of_summands_lt {α : O} (hαP : IsPrincipal (· + ·) α) (hαpos : 0 < α) :
    ∀ e : O, (∀ c, Summand c e → (ω : O) ^ c < α) → e < α := by
  intro e
  induction e using Ordinal.lt_wf.induction with
  | h e ih =>
    intro hS
    rcases eq_zero_or_pos e with rfl | hepos
    · exact hαpos
    · let c := log ω e
      let p := (ω : O) ^ c
      let r := e - p
      have hple : p ≤ e := opow_log_le_self ω hepos.ne'
      have hpeq : p + r = e := Ordinal.add_sub_cancel_of_le hple
      have hrlt : r < e := sub_opow_log_lt_local hepos
      have hp_lt : p < α := by
        apply hS c
        rw [← hpeq]
        have hr_bound : r < (ω : O) ^ (c + 1) := by
          have h1 : p + r < (ω : O) ^ (c + 1) := by
            rw [hpeq]; exact Ordinal.lt_opow_succ_log_self one_lt_omega0 e
          exact le_add_self.trans_lt h1
        exact summand_add_left (summand_opow_self c) hr_bound
      have hr_lt : r < α := by
        apply ih r hrlt
        intro d hd
        apply hS d
        rw [← hpeq]
        exact summand_add_right hd
      rw [← hpeq]
      exact hαP hp_lt hr_lt

/-- **Unconditional All-Base Strict Parameter Bound:**
for every `τ ∈ E₁`, every `0 < γ < infOp τ`, and every `η < infOp τ`,
`γ < thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η)` (even for `γ ≥ relGammaZero τ`!). -/
theorem gamma_lt_thetaLim_mul_add {τ : O} (hτ : IsE1 τ) {γ η : O}
    (hγpos : 0 < γ) (hγ : γ < infOp τ) (hη : η < infOp τ) :
    γ < thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η) := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  let ξ := Ω 1 * γ + η
  let α := thetaLim Ω 0 ξ
  have hdom : ξ < thetaLimSup Ω 1 := omega1_mul_add_lt_thetaLimSup hτ hγ hη
  have hge : Ω 1 ≤ ξ := (Ordinal.le_mul_left (Ω 1) hγpos).trans le_self_add
  have hαep : IsEps α := ((thetaLim_epsilon_iff L hdom).2 hge).1
  have hαP : IsPrincipal (· + ·) α := principal_of_eps hαep
  have hαlim : IsSuccLimit α := isSuccLimit_of_eps hαep
  have hα0 : Ω 0 ≤ α := Omega_le_thetaLim L 0 ξ
  have hω_lt_α : (ω : O) < α := by
    have h1 : (1 : O) < α := one_lt_of_eps hαep
    calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one ω).symm
      _ < (ω : O) ^ α := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
      _ = α := hαep
  rcases lt_or_ge γ ω with hγω | hωγ
  · exact hγω.trans hω_lt_α
  · let e := log ω γ
    have he_le : e ≤ γ := log_le_self ω γ
    have heW : e < infOp τ := he_le.trans_lt hγ
    have heΩ : e < Ω 1 := heW.trans (oneInf_lt L)
    have hTγ1 : TLim Ω 1 (Ω 1 * γ) := (omega1_mul_tlim_and_starLim hτ hγ).2.1
    have hTη1 : TLim Ω 1 η := .lowΩ (hη.trans (oneInf_lt L))
    have hTξ1 : TLim Ω 1 ξ := .add hTγ1 hTη1
    have hst_lt : starLim Ω 0 ξ < α := starLim_lt_thetaLim L hdom
    have hG := starLim_isGreatest L hTξ1
    have hdom_e : e < thetaLimSup Ω 2 := (heΩ.trans (L.lt_succ 1)).trans (Omega_lt_thetaLimSup L 1)
    have hth_eq : thetaLim Ω 1 e = (ω : O) ^ (Ω 1 + e) := by
      rw [thetaLim_one_lt_Omega1_of_ladder L heΩ, opow_add, mu_eps_succ L 0]
    have hsum_top : Summand (Ω 1 + e) ξ := by
      let r := γ - (ω : O) ^ e
      have hγ_eq : (ω : O) ^ e + r = γ := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω hγpos.ne')
      have hξ_eq : ξ = (ω : O) ^ (Ω 1 + e) + (Ω 1 * r + η) := by
        dsimp only [ξ]
        rw [← hγ_eq, mul_add, add_assoc, opow_add, mu_eps_succ L 0]
      rw [hξ_eq]
      have hrem_lt : Ω 1 * r + η < (ω : O) ^ (Ω 1 + e + 1) := by
        have hr_lt : r < (ω : O) ^ (e + 1) := by
          have h1 : (ω : O) ^ e + r < (ω : O) ^ (e + 1) := by
            rw [hγ_eq]; exact Ordinal.lt_opow_succ_log_self one_lt_omega0 γ
          exact le_add_self.trans_lt h1
        have h1 : Ω 1 * r < (ω : O) ^ (Ω 1 + e + 1) := by
          rw [add_assoc, opow_add, mu_eps_succ L 0]
          exact mul_lt_mul_of_pos_left hr_lt (L.pos 1)
        have h2 : η < (ω : O) ^ (Ω 1 + e + 1) := by
          have hηΩ : η < Ω 1 := hη.trans (oneInf_lt L)
          have hle1 : Ω 1 ≤ (ω : O) ^ (Ω 1 + e + 1) :=
            calc Ω 1 = (ω : O) ^ Ω 1 := (mu_eps_succ L 0).symm
              _ ≤ (ω : O) ^ (Ω 1 + e + 1) :=
                (Ordinal.isNormal_opow one_lt_omega0).monotone (le_self_add.trans le_self_add)
          exact hηΩ.trans_le hle1
        exact isPrincipal_add_omega0_opow (Ω 1 + e + 1) h1 h2
      exact summand_add_left (summand_opow_self _) hrem_lt
    have he_lt_α : e < α := by
      refine lt_of_summands_lt hαP ((L.pos 0).trans_le hα0) e fun c hc => ?_
      by_cases hlt0 : (ω : O) ^ c < Ω 0
      · exact hlt0.trans_le hα0
      · push Not at hlt0
        have hlt1 : (ω : O) ^ c < Ω 1 := (summand_le hc).trans_lt heΩ
        have hsub_e : Sub Ω 1 ((ω : O) ^ c) e := Sub.of_summand hc Sub.refl
        have hsub_th : Sub Ω 1 ((ω : O) ^ c) ((ω : O) ^ (Ω 1 + e)) := by
          rw [← hth_eq]
          exact Sub.app le_rfl hdom_e hsub_e
        have hsub_ξ : Sub Ω 1 ((ω : O) ^ c) ξ := Sub.of_summand hsum_top hsub_th
        have hmem : (ω : O) ^ c ∈ PSet Ω 1 0 ξ :=
          ⟨hsub_ξ, isPrincipal_add_omega0_opow c, hlt0, hlt1⟩
        exact (hG.2 (Or.inr hmem)).trans_lt hst_lt
    have he1_lt : e + 1 < α := hαlim.add_one_lt he_lt_α
    calc γ < (ω : O) ^ (e + 1) := Ordinal.lt_opow_succ_log_self one_lt_omega0 γ
      _ < (ω : O) ^ α := (Ordinal.isNormal_opow one_lt_omega0).strictMono he1_lt
      _ = α := hαep

/-- **Exact All-Base Wilken `muBase τ` Throughout the Binary Veblen Band:**
for every Wilken base `τ ∈ E₁`, every `0 < γ < infOp τ`, and every `η < infOp τ`,
`muBase τ (thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η)) = ω ^ γ`. -/
theorem muBase_thetaLim_mul_add {τ : O} (hτ : IsE1 τ) {γ η : O}
    (hγpos : 0 < γ) (hγ : γ < infOp τ) (hη : η < infOp τ) :
    muBase τ (thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η)) = (ω : O) ^ γ := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  let ξ := Ω 1 * γ + η
  let α := thetaLim Ω 0 ξ
  have hdom : ξ < thetaLimSup Ω 1 := omega1_mul_add_lt_thetaLimSup hτ hγ hη
  have hηΩ : η < Ω 1 := hη.trans (oneInf_lt L)
  have hge : Ω 1 ≤ ξ := (Ordinal.le_mul_left (Ω 1) hγpos).trans le_self_add
  have hαep : IsEps α := ((thetaLim_epsilon_iff L hdom).2 hge).1
  have hTξ0 : TLim Ω 0 ξ :=
    .add (omega1_mul_tlim_and_starLim hτ hγ).1 ((TLim_zero_iff_lt_oneInf L hηΩ).2 hη)
  have hαW : α < infOp τ := (theta0_data L hdom hTξ0).2
  have hγα : γ < α := gamma_lt_thetaLim_mul_add hτ hγpos hγ hη
  let M := baseLadder (.inr hαep : IsE1 α)
  obtain ⟨k, hk⟩ := exists_lim_nat γ
  have hlim_le : limPart γ ≤ γ := le_self_add.trans_eq (limPart_add_mod γ)
  have hlim_lt : limPart γ < baseΩ α 0 := by
    rw [baseΩ_zero]; exact hlim_le.trans_lt hγα
  have hd := theta0_argD L hdom (dvd_mul_right (Ω 1) γ) hηΩ
  have har : argD Ω α = Ω 1 * (limPart γ + (k : O)) := by
    dsimp only [α, ξ]; rw [hd]; conv_lhs => rw [hk]
  have hit : iotaT Ω (baseΩ α) (limPart γ) = limPart γ :=
    iotaT_eq L M (by simpa only [baseΩ_zero, infOp] using hαW) (IT.par hlim_lt)
  unfold muBase
  rw [muOp_eq L (omega0_dvd_limPart γ) har, hit, chi_of_lt hlim_lt, Nat.cast_zero, add_zero, ← hk]

/-- **Exact All-Base Wilken `muBase τ` at `relGammaZero τ` (`χ = 1` jump):**
for every Wilken base `τ ∈ E₁`,
`muBase τ (relGammaZero τ) = ω ^ (relGammaZero τ + 1) = relGammaZero τ * ω`. -/
theorem muBase_relGammaZero {τ : O} (hτ : IsE1 τ) :
    muBase τ (relGammaZero τ) = (ω : O) ^ (relGammaZero τ + 1) ∧
    muBase τ (relGammaZero τ) = relGammaZero τ * ω := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  let α := relGammaZero τ
  obtain ⟨hαep, _, _, hαW⟩ := relGammaZero_spec hτ
  let M := baseLadder (.inr hαep : IsE1 α)
  have hdom : Ω 1 * Ω 1 + 0 < thetaLimSup Ω 1 := by
    rw [add_zero]; exact Omega1_sq_lt_thetaLimSup_of_ladder L
  have hd := theta0_argD L hdom (dvd_mul_right (Ω 1) (Ω 1)) (L.pos 1)
  rw [add_zero] at hd
  have hω_dvd : (ω : O) ∣ Ω 1 :=
    principal_dvd_of_le isPrincipal_add_omega0 omega0_ne_zero (L.principal 1)
      (L.pos 1).ne' (omega0_lt_Omega_succ L).le
  have har : argD Ω α = Ω 1 * (Ω 1 + ((0 : ℕ) : O)) := by
    dsimp only [α, relGammaZero]
    rw [Nat.cast_zero, add_zero, hd]
  have hIT_Ω1 : IT Ω (baseΩ α) 1 (Ω 1) α := by
    have h0 : (0 : O) < thetaLimSup Ω 2 := (L.pos 2).trans (Omega_lt_thetaLimSup L 1)
    have hpar0 : IT Ω (baseΩ α) 0 0 0 := IT.par (M.pos 0)
    have hth := IT.theta h0 hpar0
    rwa [thetaLim_zero L 1, thetaLim_zero M 0, baseΩ_zero] at hth
  have hit : iotaT Ω (baseΩ α) (Ω 1) = α :=
    iotaT_eq L M (by simpa only [baseΩ_zero, infOp] using hαW) hIT_Ω1
  have hchi : chi (baseΩ α) α = 1 := by
    simpa only [baseΩ_zero] using chi_Omega0 (Ω := baseΩ α)
  have h1 : muBase τ α = (ω : O) ^ (α + 1) := by
    unfold muBase
    rw [muOp_eq L hω_dvd har, hit, hchi, Nat.cast_one, Nat.cast_zero, add_zero]
  have h2 : muBase τ α = α * ω := by
    rw [h1, opow_add_one, hαep]
  exact ⟨h1, h2⟩

end AllBaseBinaryVeblenMu

/-! ### 3. Exhaustive All-Base Decomposition Below `relGammaZero τ` & Exact `IsLeast` Thresholds -/

section AllBaseGammaZeroThresholds

/-- For every `τ ∈ E₁`, `0 < γ < relGammaZero τ`, and `η < relGammaZero τ`,
`thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η) < relGammaZero τ`. -/
theorem thetaLim_mul_add_lt_relGammaZero {τ : O} (hτ : IsE1 τ) {γ η : O}
    (hγ : γ < relGammaZero τ) (hη : η < relGammaZero τ) :
    thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η) < relGammaZero τ := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have hΓW : relGammaZero τ < infOp τ := (relGammaZero_spec hτ).2.2.2
  have hγW : γ < infOp τ := hγ.trans hΓW
  have hηW : η < infOp τ := hη.trans hΓW
  have hηΩ : η < Ω 1 := hηW.trans (oneInf_lt L)
  have hdom1 : Ω 1 * γ + η < thetaLimSup Ω 1 := omega1_mul_add_lt_thetaLimSup hτ hγW hηW
  have hdom2 : Ω 1 * Ω 1 < thetaLimSup Ω 1 := Omega1_sq_lt_thetaLimSup_of_ladder L
  have harg : Ω 1 * γ + η < Ω 1 * Ω 1 :=
    isPrincipal_add_Omega1_sq L (omega1_mul_tlim_and_starLim hτ hγW).2.2.1
      (hηΩ.trans (by simpa using mul_lt_mul_of_pos_left (L.one_lt 0) (L.pos 1)))
  have hst : starLim Ω 0 (Ω 1 * γ + η) < relGammaZero τ := by
    have hTγ1 : TLim Ω 1 (Ω 1 * γ) := (omega1_mul_tlim_and_starLim hτ hγW).2.1
    have hle := starLim_add_le (m := 0) L hTγ1 (TLim.lowΩ hηΩ)
    have h1 : starLim Ω 0 (Ω 1 * γ) ≤ γ := (omega1_mul_tlim_and_starLim hτ hγW).2.2.2.2
    have h2 : starLim Ω 0 η ≤ η := starLim_le_self (m := 0) L (.lowΩ hηΩ) hηΩ
    exact (hle.trans (max_le (h1.trans (le_max_left γ η)) (h2.trans (le_max_right γ η)))).trans_lt
      (max_lt hγ hη)
  exact (thetaLim_lt_thetaLim_iff L hdom1 hdom2).2 (.inl ⟨harg, hst⟩)

/-- **Exhaustive All-Base Decomposition Below `relGammaZero τ`:**
for every `τ ∈ E₁` and every epsilon `α` with `τ < α < relGammaZero τ`, there exist
`0 < γ < α` and `η < α` such that `α = thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η)` and
`muBase τ α = ω ^ γ < α`. -/
theorem eps_lt_relGammaZero_decomp {τ α : O} (hτ : IsE1 τ)
    (hτα : τ < α) (hαΓ : α < relGammaZero τ) (hαep : IsEps α) :
    ∃ γ η : O, 0 < γ ∧ γ < α ∧ η < α ∧
      α = thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η) ∧
      muBase τ α = (ω : O) ^ γ ∧
      muBase τ α < α := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have hΓW : relGammaZero τ < infOp τ := (relGammaZero_spec hτ).2.2.2
  have hαW : α < infOp τ := hαΓ.trans hΓW
  have hαΩ : α < Ω 1 := hαW.trans (oneInf_lt L)
  have hαT0 : TLim Ω 0 α := (TLim_zero_iff_lt_oneInf L hαΩ).2 hαW
  have hα0 : Ω 0 ≤ α := by dsimp only [Ω]; rw [baseΩ_zero]; exact hτα.le
  have hαTh : IsTheta0 Ω α := ⟨hαT0, principal_of_eps hαep, hα0, hαΩ⟩
  let ξ := arg0 Ω α
  obtain ⟨hdom, hTξ1, hα_eq⟩ := hαTh.spec L
  have hξ_ge : Ω 1 ≤ ξ :=
    (thetaLim_epsilon_iff L hdom).1
      ⟨by rwa [hα_eq], by rw [hα_eq, baseΩ_zero]; exact hτα⟩
  have hξ_lt_sq : ξ < Ω 1 * Ω 1 := by
    by_contra! hge
    have hdom2 : Ω 1 * Ω 1 < thetaLimSup Ω 1 := Omega1_sq_lt_thetaLimSup_of_ladder L
    rcases hge.eq_or_lt with heq | hlt
    · exact hαΓ.ne' (by dsimp only [relGammaZero]; rw [heq, hα_eq])
    · have hgt : relGammaZero τ < α := by
        dsimp only [relGammaZero]
        rw [← hα_eq]
        exact (thetaLim_lt_thetaLim_iff L hdom2 hdom).2
          (.inl ⟨hlt, (starLim_zero_Omega1_sq_of_ladder L).symm ▸ (hα_eq.symm ▸ (L.pos 0).trans_le hαTh.2.2.1)⟩)
      exact hαΓ.not_gt hgt
  let γ := ξ / Ω 1
  let η := ξ % Ω 1
  have hξ_decomp : Ω 1 * γ + η = ξ := Ordinal.div_add_mod ξ (Ω 1)
  have hγpos : 0 < γ := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, mul_zero, zero_add] at hξ_decomp
    exact hξ_ge.not_gt (hξ_decomp ▸ Ordinal.mod_lt ξ (L.pos 1).ne')
  have hγΩ : γ < Ω 1 := by
    by_contra! hge
    exact hξ_lt_sq.not_ge ((mul_le_mul_right hge (Ω 1)).trans (Ordinal.mul_div_le ξ (Ω 1)))
  have hηΩ : η < Ω 1 := Ordinal.mod_lt ξ (L.pos 1).ne'
  have hst_lt : starLim Ω 0 ξ < α := hα_eq ▸ starLim_lt_thetaLim L hdom
  have hG := starLim_isGreatest L (TLim_mono L hTξ1 1 (by decide))
  have hαP : IsPrincipal (· + ·) α := principal_of_eps hαep
  have hη_lt_α : η < α := by
    refine lt_of_summands_lt hαP ((L.pos 0).trans_le hα0) η fun c hc => ?_
    by_cases hlt0 : (ω : O) ^ c < Ω 0
    · exact hlt0.trans_le hα0
    · push Not at hlt0
      have hlt1 : (ω : O) ^ c < Ω 1 := (summand_le hc).trans_lt hηΩ
      have hc_ξ : Summand c ξ := by
        rw [← hξ_decomp]
        exact summand_add_right hc
      have hmem : (ω : O) ^ c ∈ PSet Ω 1 0 ξ :=
        ⟨Sub.of_summand hc_ξ Sub.refl, isPrincipal_add_omega0_opow c, hlt0, hlt1⟩
      exact (hG.2 (Or.inr hmem)).trans_lt hst_lt
  have hηW : η < infOp τ := hη_lt_α.trans hαW
  have hγ_lt_α : γ < α := by
    have hω_lt_α : (ω : O) < α := by
      calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one ω).symm
        _ < (ω : O) ^ α := (Ordinal.isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps hαep)
        _ = α := hαep
    rcases lt_or_ge γ ω with hγω | hωγ
    · exact hγω.trans hω_lt_α
    · let e := log ω γ
      have he_le : e ≤ γ := log_le_self ω γ
      have heΩ : e < Ω 1 := he_le.trans_lt hγΩ
      have hdom_e : e < thetaLimSup Ω 2 := (heΩ.trans (L.lt_succ 1)).trans (Omega_lt_thetaLimSup L 1)
      have hth_eq : thetaLim Ω 1 e = (ω : O) ^ (Ω 1 + e) := by
        rw [thetaLim_one_lt_Omega1_of_ladder L heΩ, opow_add, mu_eps_succ L 0]
      have hsum_top : Summand (Ω 1 + e) ξ := by
        let r := γ - (ω : O) ^ e
        have hγ_eq : (ω : O) ^ e + r = γ := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω hγpos.ne')
        have hξ_eq : ξ = (ω : O) ^ (Ω 1 + e) + (Ω 1 * r + η) := by
          rw [← hξ_decomp, ← hγ_eq, mul_add, add_assoc, opow_add, mu_eps_succ L 0]
        rw [hξ_eq]
        have hrem_lt : Ω 1 * r + η < (ω : O) ^ (Ω 1 + e + 1) := by
          have hr_lt : r < (ω : O) ^ (e + 1) := by
            have h1 : (ω : O) ^ e + r < (ω : O) ^ (e + 1) := by
              rw [hγ_eq]; exact Ordinal.lt_opow_succ_log_self one_lt_omega0 γ
            exact le_add_self.trans_lt h1
          have h1 : Ω 1 * r < (ω : O) ^ (Ω 1 + e + 1) := by
            rw [add_assoc, opow_add, mu_eps_succ L 0]
            exact mul_lt_mul_of_pos_left hr_lt (L.pos 1)
          have h2 : η < (ω : O) ^ (Ω 1 + e + 1) := by
            have hle1 : Ω 1 ≤ (ω : O) ^ (Ω 1 + e + 1) :=
              calc Ω 1 = (ω : O) ^ Ω 1 := (mu_eps_succ L 0).symm
                _ ≤ (ω : O) ^ (Ω 1 + e + 1) :=
                  (Ordinal.isNormal_opow one_lt_omega0).monotone (le_self_add.trans le_self_add)
            exact hηΩ.trans_le hle1
          exact isPrincipal_add_omega0_opow (Ω 1 + e + 1) h1 h2
        exact summand_add_left (summand_opow_self _) hrem_lt
      have he_lt_α : e < α := by
        refine lt_of_summands_lt hαP ((L.pos 0).trans_le hα0) e fun c hc => ?_
        by_cases hlt0 : (ω : O) ^ c < Ω 0
        · exact hlt0.trans_le hα0
        · push Not at hlt0
          have hlt1 : (ω : O) ^ c < Ω 1 := (summand_le hc).trans_lt heΩ
          have hsub_th : Sub Ω 1 ((ω : O) ^ c) ((ω : O) ^ (Ω 1 + e)) := by
            rw [← hth_eq]
            exact Sub.app le_rfl hdom_e (Sub.of_summand hc Sub.refl)
          have hmem : (ω : O) ^ c ∈ PSet Ω 1 0 ξ :=
            ⟨Sub.of_summand hsum_top hsub_th, isPrincipal_add_omega0_opow c, hlt0, hlt1⟩
          exact (hG.2 (Or.inr hmem)).trans_lt hst_lt
      have he1_lt : e + 1 < α := (isSuccLimit_of_eps hαep).add_one_lt he_lt_α
      calc γ < (ω : O) ^ (e + 1) := Ordinal.lt_opow_succ_log_self one_lt_omega0 γ
        _ < (ω : O) ^ α := (Ordinal.isNormal_opow one_lt_omega0).strictMono he1_lt
        _ = α := hαep
  have hγW : γ < infOp τ := hγ_lt_α.trans hαW
  have hα_eq' : α = thetaLim Ω 0 (Ω 1 * γ + η) := by rw [hξ_decomp, hα_eq]
  have hμ : muBase τ α = (ω : O) ^ γ := by
    rw [hα_eq']; exact muBase_thetaLim_mul_add hτ hγpos hγW hηW
  have hμ_lt : muBase τ α < α := by
    rw [hμ]; exact ((Ordinal.isNormal_opow one_lt_omega0).strictMono hγ_lt_α).trans_eq hαep
  exact ⟨γ, η, hγpos, hγ_lt_α, hη_lt_α, hα_eq', hμ, hμ_lt⟩

/-- **Exact All-Base `IsLeast` Threshold for Every `1 ≤ γ < relGammaZero τ`:**
for every `τ ∈ E₁` and every `1 ≤ γ < relGammaZero τ`,
`thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ)` is the exact least epsilon `α ∈ (τ, infOp τ)` with
`ω ^ γ ≤ muBase τ α` (generalizing `relPhiTwo_isLeast_muBase_gt_omega` from `γ = 2` to all
`1 ≤ γ < relGammaZero τ`). -/
theorem thetaLim_mul_isLeast_muBase_ge_opow {τ γ : O} (hτ : IsE1 τ)
    (hγ1 : (1 : O) ≤ γ) (hγΓ : γ < relGammaZero τ) :
    IsLeast {α : O | τ < α ∧ α < infOp τ ∧ IsEps α ∧ (ω : O) ^ γ ≤ muBase τ α}
      (thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ)) := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  let e := thetaLim Ω 0 (Ω 1 * γ)
  have hΓW : relGammaZero τ < infOp τ := (relGammaZero_spec hτ).2.2.2
  have hγpos : 0 < γ := zero_lt_one.trans_le hγ1
  have hγW : γ < infOp τ := hγΓ.trans hΓW
  have h0W : (0 : O) < infOp τ := (thetaLim_pos L 0 _).trans hΓW
  have hdom : Ω 1 * γ < thetaLimSup Ω 1 := (omega1_mul_tlim_and_starLim hτ hγW).2.2.2.1
  have he_ep : IsEps e := ((thetaLim_epsilon_iff L hdom).2 (Ordinal.le_mul_left (Ω 1) hγpos)).1
  have he_lt_Γ : e < relGammaZero τ := by
    simpa only [add_zero] using
      thetaLim_mul_add_lt_relGammaZero hτ hγΓ ((L.pos 0).trans_le (Omega_le_thetaLim L 0 _))
  have he_W : e < infOp τ := he_lt_Γ.trans hΓW
  have hτ_lt_e : τ < e := by
    have hge0 : Ω 0 ≤ e := Omega_le_thetaLim L 0 _
    dsimp only [Ω] at hge0
    rw [baseΩ_zero] at hge0
    rcases hge0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have h1 : relTowerID τ 0 ≤ e := by
        unfold relTowerID
        rw [thetaSup_eq_thetaLim_nest_of_ladder L 0]
        have hnest11 : nest Ω 1 1 = Ω 1 := by
          rw [nest, if_neg (lt_irrefl _), thetaLim_zero L 1]
        rw [hnest11]
        have hle_mul : Ω 1 ≤ Ω 1 * γ := Ordinal.le_mul_left (Ω 1) hγpos
        rcases hle_mul.eq_or_lt with h1eq | h1lt
        · rw [h1eq]
        · have h0st : starLim Ω 0 (Ω 1) = 0 := by
            have hT1 : TLim Ω 1 (Ω 1) := by
              dsimp only [Ω]
              rw [← thetaLim_zero L 1]
              exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))
            rcases starLim_mem L (hnest11 ▸ hT1) with hz | hmem
            · rw [← hnest11]; exact hz
            · exfalso
              exact not_sub_nest_of_lt_Omega_one_of_ladder L le_rfl le_rfl
                ((L.pos 0).trans_le hmem.2.2.1) hmem.2.2.2 (sub_zero_of_sub_one hmem.1)
          exact ((thetaLim_lt_thetaLim_iff L (Omega_lt_thetaLimSup L 0) hdom).2
            (.inl ⟨h1lt, h0st.symm ▸ thetaLim_pos L 0 _⟩)).le
      exact (lt_relTowerID hτ 0).not_ge (h1.trans heq.symm.le)
  have hμ_e : muBase τ e = (ω : O) ^ γ := by
    simpa only [add_zero] using muBase_thetaLim_mul_add hτ hγpos hγW h0W
  refine ⟨⟨hτ_lt_e, he_W, he_ep, hμ_e.ge⟩, ?_⟩
  rintro α ⟨hτα, _, hαep, hμ_ge⟩
  by_contra! hα_lt_e
  have hαΓ : α < relGammaZero τ := hα_lt_e.trans he_lt_Γ
  obtain ⟨γ', η', hγ'pos, hγ'α, hη'α, hα_eq, hμ_α, _⟩ :=
    eps_lt_relGammaZero_decomp hτ hτα hαΓ hαep
  have hγ_le_γ' : γ ≤ γ' :=
    (Ordinal.opow_le_opow_iff_right one_lt_omega0).1 (hμ_α ▸ hμ_ge)
  have hdom' : Ω 1 * γ' + η' < thetaLimSup Ω 1 :=
    omega1_mul_add_lt_thetaLimSup hτ (hγ'α.trans (hαΓ.trans hΓW)) (hη'α.trans (hαΓ.trans hΓW))
  have harg_le : Ω 1 * γ ≤ Ω 1 * γ' + η' :=
    (mul_le_mul_right hγ_le_γ' (Ω 1)).trans le_self_add
  rcases harg_le.eq_or_lt with harg_eq | harg_lt
  · exact hα_lt_e.ne (by rw [hα_eq, ← harg_eq])
  · have hst_lt : starLim Ω 0 (Ω 1 * γ) < α :=
      ((omega1_mul_tlim_and_starLim hτ hγW).2.2.2.2.trans hγ_le_γ').trans_lt hγ'α
    have he_lt_α : e < α := by
      rw [hα_eq]
      exact (thetaLim_lt_thetaLim_iff L hdom hdom').2 (.inl ⟨harg_lt, hα_eq ▸ hst_lt⟩)
    exact hα_lt_e.not_gt he_lt_α

/-- **Exact All-Base `IsLeast` Characterization of `relGammaZero τ`:**
for every Wilken base `τ ∈ E₁`, `relGammaZero τ` is the exact least epsilon `α ∈ (τ, infOp τ)`
with `α ≤ muBase τ α` (equivalently `α * ω ≤ muBase τ α`). -/
theorem relGammaZero_isLeast_self_le_muBase {τ : O} (hτ : IsE1 τ) :
    IsLeast {α : O | τ < α ∧ α < infOp τ ∧ IsEps α ∧ α ≤ muBase τ α} (relGammaZero τ) := by
  obtain ⟨hΓep, hφΓ, _, hΓW⟩ := relGammaZero_spec hτ
  have hτΓ : τ < relGammaZero τ :=
    (lt_relTowerID hτ 0).trans ((relPhiTwo_spec hτ).2.1.trans hφΓ)
  refine ⟨⟨hτΓ, hΓW, hΓep, ?_⟩, ?_⟩
  · rw [(muBase_relGammaZero hτ).2]
    exact Ordinal.le_mul_left _ omega0_pos
  · rintro α ⟨hτα, _, hαep, hle⟩
    by_contra! hlt
    obtain ⟨_, _, _, _, _, _, _, hμ_lt⟩ := eps_lt_relGammaZero_decomp hτ hτα hlt hαep
    exact hle.not_gt hμ_lt

end AllBaseGammaZeroThresholds

/-! ### 4. Coupled Native-vs-Wilken & `HEIGHT` (`Stops` / `Rich`) All-Base Bridge Through `relGammaZero τ` -/

section CoupledBridgeAndStops

/-- Unconditionally for every `τ ∈ E₁`, `muBase τ (relGammaZero τ) < nextEps (relGammaZero τ)`. -/
theorem muBase_relGammaZero_lt_nextEps {τ : O} (hτ : IsE1 τ) :
    muBase τ (relGammaZero τ) < nextEps (relGammaZero τ) := by
  rw [(muBase_relGammaZero hτ).1]
  have hE := nextEps_isEps (relGammaZero τ)
  have hlim : IsSuccLimit (nextEps (relGammaZero τ)) := isSuccLimit_of_eps hE
  calc (ω : O) ^ (relGammaZero τ + 1)
      < (ω : O) ^ nextEps (relGammaZero τ) :=
        (Ordinal.isNormal_opow one_lt_omega0).strictMono (hlim.add_one_lt (lt_nextEps _))
    _ = nextEps (relGammaZero τ) := hE

/-- **Unconditional All-Base First-through-`relGammaZero` Native/Wilken Coupling:**
for every `τ ∈ E₁` and every epsilon `α` with `τ < α < relGammaZero τ` and
`α < firstIndex τ p 1`, unconditionally `relKappa τ α = α`, `muBase τ α < α < nextEps α`,
and `relLh τ α < nextEps α`. -/
theorem rel_mu_bridge_below_relGammaZero_unconditional {τ α : O} (hτ : IsE1 τ)
    (hτα : τ < α) (hαΓ : α < relGammaZero τ)
    (hα1 : α < firstIndex τ (addIndec_of_isE1 hτ) 1) (hαep : IsEps α) :
    relKappa τ α = α ∧
    relLh τ α < nextEps α ∧
    muBase τ α < α ∧
    muBase τ α < nextEps α := by
  let p := addIndec_of_isE1 hτ
  obtain ⟨_, _, hfix⟩ := relKappa_eq_self_of_eps_le_firstIndex_one p hτα hα1.le hαep
  have hL := relLh_lt_nextEps_of_eps_lt_firstIndex_one p hτα hα1 hαep
  obtain ⟨_, _, _, _, _, _, _, hμ_lt⟩ := eps_lt_relGammaZero_decomp hτ hτα hαΓ hαep
  exact ⟨hfix, hL, hμ_lt, hμ_lt.trans (lt_nextEps α)⟩

/-- **Conditional All-Base `HEIGHT` (`Stops` + `Rich`) Placement at `relGammaZero τ`:**
(explicitly conditional on the native-vs-Wilken upper bound `relMuAt τ α ≤ muBase τ α` on
`(τ, relGammaZero τ)`): for every `τ ∈ E₁`,
`relGammaZero τ ≤ firstIndex τ p 1`, `relKappa τ (relGammaZero τ) = relGammaZero τ`, and
`RelStops τ (relGammaZero τ)`. -/
theorem relGammaZero_le_firstIndex_one_of_relMuAt_le_muBase {τ : O} (hτ : IsE1 τ)
    (hupper : ∀ α : O, τ < α → α < relGammaZero τ → IsEps α →
      relMuAt τ α ≤ muBase τ α) :
    let p := addIndec_of_isE1 hτ
    relGammaZero τ ≤ firstIndex τ p 1 ∧
    relKappa τ (relGammaZero τ) = relGammaZero τ ∧
    RelStops τ (relGammaZero τ) := by
  intro p
  obtain ⟨hΓep, hφΓ, _, _⟩ := relGammaZero_spec hτ
  have hτΓ : τ < relGammaZero τ :=
    (lt_relTowerID hτ 0).trans ((relPhiTwo_spec hτ).2.1.trans hφΓ)
  have hle : relGammaZero τ ≤ firstIndex τ p 1 := by
    by_contra! hlt
    obtain ⟨hτ1, h1ep⟩ := DotLinkSixLimitHosts.firstIndex_base_epsilon p 1
    have hμ_ge : nextEps (firstIndex τ p 1) ≤ relMuAt τ (firstIndex τ p 1) := by
      have hspec := DotLinkSixRelativeThresholdLeast.firstIndex_succ_isLeast_relative_mu p 0
      have h0 := HeightAllLevelTowerBridge.firstIndex_zero_of_eps h1ep
        (addIndec_of_isE1 (.inr h1ep))
      rw [← h0]
      exact hspec.1.2.2
    have hμ_le : relMuAt τ (firstIndex τ p 1) ≤ muBase τ (firstIndex τ p 1) :=
      hupper (firstIndex τ p 1) hτ1 hlt h1ep
    obtain ⟨_, _, _, _, _, _, _, hμ_lt⟩ := eps_lt_relGammaZero_decomp hτ hτ1 hlt h1ep
    exact (lt_nextEps (firstIndex τ p 1)).not_ge (hμ_lt.le.trans' (hμ_ge.trans hμ_le))
  obtain ⟨_, _, hfix⟩ := relKappa_eq_self_of_eps_le_firstIndex_one p hτΓ hle hΓep
  have hcut : relGammaZero τ < indexCut τ p :=
    hle.trans_lt (index_lt_cut p 1)
  have hstops : RelStops τ (relGammaZero τ) := by
    rw [← hfix]
    exact (relStops_relKappa_of_isSuccLimit (isSuccLimit_of_eps hΓep)
      (fun η hη => has_before_indexCut p (hη.trans hcut))).2.2.2
  exact ⟨hle, hfix, hstops⟩

/-- **Conditional Strict Placement & Next-Epsilon `RelStops` Above `relGammaZero τ`:**
if additionally `relMuAt τ (relGammaZero τ) ≤ muBase τ (relGammaZero τ)`, then strictly
`relGammaZero τ < firstIndex τ p 1`, `relLh τ (relGammaZero τ) < nextEps (relGammaZero τ)`,
`relKappa τ (nextEps (relGammaZero τ)) = nextEps (relGammaZero τ)`, and
`RelStops τ (nextEps (relGammaZero τ))`. -/
theorem relGammaZero_lt_firstIndex_one_of_relMuAt_le_muBase {τ : O} (hτ : IsE1 τ)
    (hupper : ∀ α : O, τ < α → α ≤ relGammaZero τ → IsEps α →
      relMuAt τ α ≤ muBase τ α) :
    let p := addIndec_of_isE1 hτ
    relGammaZero τ < firstIndex τ p 1 ∧
    relLh τ (relGammaZero τ) < nextEps (relGammaZero τ) ∧
    relKappa τ (nextEps (relGammaZero τ)) = nextEps (relGammaZero τ) ∧
    RelStops τ (nextEps (relGammaZero τ)) := by
  intro p
  obtain ⟨hle, hfix, _⟩ :=
    relGammaZero_le_firstIndex_one_of_relMuAt_le_muBase hτ (fun α h1 h2 h3 => hupper α h1 h2.le h3)
  obtain ⟨hΓep, hφΓ, _, _⟩ := relGammaZero_spec hτ
  have hτΓ : τ < relGammaZero τ :=
    (lt_relTowerID hτ 0).trans ((relPhiTwo_spec hτ).2.1.trans hφΓ)
  have hlt : relGammaZero τ < firstIndex τ p 1 := by
    refine hle.lt_of_ne fun heq => ?_
    have hμ_ge : nextEps (relGammaZero τ) ≤ relMuAt τ (relGammaZero τ) := by
      have hspec := DotLinkSixRelativeThresholdLeast.firstIndex_succ_isLeast_relative_mu p 0
      rw [← heq] at hspec
      have h0 := HeightAllLevelTowerBridge.firstIndex_zero_of_eps hΓep
        (addIndec_of_isE1 (.inr hΓep))
      rw [← h0]
      exact hspec.1.2.2
    have hμ_lt : relMuAt τ (relGammaZero τ) < nextEps (relGammaZero τ) :=
      (hupper _ hτΓ le_rfl hΓep).trans_lt (muBase_relGammaZero_lt_nextEps hτ)
    exact hμ_lt.not_ge hμ_ge
  have hL : relLh τ (relGammaZero τ) < nextEps (relGammaZero τ) :=
    relLh_lt_nextEps_of_eps_lt_firstIndex_one p hτΓ hlt hΓep
  have hnext_lt : nextEps (relGammaZero τ) < firstIndex τ p 1 :=
    DotLinkSixLimitHosts.firstIndex_succ_gt_nextEps p 0 hlt
  have hτnext : τ < nextEps (relGammaZero τ) := hτΓ.trans (lt_nextEps _)
  obtain ⟨_, _, hfix_next⟩ :=
    relKappa_eq_self_of_eps_le_firstIndex_one p hτnext hnext_lt.le (nextEps_isEps _)
  have hstops_next : RelStops τ (nextEps (relGammaZero τ)) := by
    rw [← hfix_next]
    exact (relStops_relKappa_of_isSuccLimit (isSuccLimit_of_eps (nextEps_isEps _))
      (fun η hη => has_before_indexCut p (hη.trans (hnext_lt.trans (index_lt_cut p 1))))).2.2.2
  exact ⟨hlt, hL, hfix_next, hstops_next⟩

end CoupledBridgeAndStops

/-! ### 5. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmegaMul3 : NONote := ⟨.oadd nOne.val 3 .zero, by decide⟩
private def nPowOmegaMul3 : NONote := ⟨.oadd nOmegaMul3.val 1 .zero, by decide⟩
private def nPowOmegaMul3End : NONote :=
  ⟨.oadd nOmegaMul3.val 1 (.oadd nOne.val 3 nOne.val), by decide⟩
private def nPowOmegaMul3Past : NONote :=
  ⟨.oadd nOmegaMul3.val 1 (.oadd nOne.val 3 nTwo.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω · 3)) = ω ^ (ω · 3) + ω · 3 + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaMul3 :
    endpoint nPowOmegaMul3.val = nPowOmegaMul3End.val := by decide

theorem r1calc_interval_omegaPowOmegaMul3_at_wall :
    intervalCheck nPowOmegaMul3 nPowOmegaMul3End = true := by decide

theorem r1calc_interval_omegaPowOmegaMul3_past_wall :
    intervalCheck nPowOmegaMul3 nPowOmegaMul3Past = false := by decide

end R1CalculatorChecks

end

end LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero

#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.opow_omega_lt_Omega_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.mul_lt_Omega_succ
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.theta_two_one_lt_Omega1_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.theta_two_one_Omega1_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.thetaLim_one_lt_Omega1_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.thetaLim_one_Omega1_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.Omega1_sq_lt_nest21_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.bigTheta_two_two_zero_eq_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.relGammaZero_eq_bigTheta
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.relGammaZero_one_eq_gamma0
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.relGammaZero_spec
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.omega1_mul_tlim_and_starLim
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.omega1_mul_add_lt_thetaLimSup
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.gamma_lt_thetaLim_mul_add
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.muBase_thetaLim_mul_add
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.muBase_relGammaZero
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.thetaLim_mul_add_lt_relGammaZero
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.eps_lt_relGammaZero_decomp
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.thetaLim_mul_isLeast_muBase_ge_opow
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.relGammaZero_isLeast_self_le_muBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.muBase_relGammaZero_lt_nextEps
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.rel_mu_bridge_below_relGammaZero_unconditional
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.relGammaZero_le_firstIndex_one_of_relMuAt_le_muBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.relGammaZero_lt_firstIndex_one_of_relMuAt_le_muBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.r1calc_endpoint_omegaPowOmegaMul3
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.r1calc_interval_omegaPowOmegaMul3_at_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero.r1calc_interval_omegaPowOmegaMul3_past_wall
