/-
Copyright (c) 2026 LogicUnity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower
import LogicUnity.CrossRepo.RnSharpGammaZero
import LogicUnity.CrossRepo.WilkenBridgeTransfiniteVeblenZeroWalls

/-!
# Exact Repaired-Wilken Walls and Native Bridge at `Γ₀`, `svoStep (k + 1)`, and `SVO`

This module extends the `WILKEN-BRIDGE` exact repaired-Wilken wall calibration from the
binary Veblen zero-spine (`0 < γ < Γ₀`) and BHO donor tower (`LVO = donor 3`, `donor (n+2)`)
to the entire finite-arity Veblen spine `svoStep (k + 1)` (`k = 0` is `Γ₀`, `k = 1` is the
Ackermann ordinal `φ(1,0,0,0)`, …) and its supremum, the Small Veblen Ordinal
`SVO = smallVeblenOrdinal`.

## Main Results

1. **Exact `lambdaOp`:**
   - `svoStep_succ_lambda_exact`: for `a = svoStep (k + 1)`,
     `zetaDeg stdΩ a = 0` and `lambdaOp stdΩ (baseΩ a) a = a ^ (k + 2)`.
   - `gamma0_lambda_exact`: `lambdaOp stdΩ (baseΩ Γ₀) Γ₀ = Γ₀ ^ 2`.
   - `smallVeblenOrdinal_lambda_exact`: for `a = smallVeblenOrdinal`,
     `zetaDeg stdΩ a = 0` and `lambdaOp stdΩ (baseΩ a) a = a ^ ω`.

2. **Exact Repaired-Wilken Local Tracking Pairs on `lambdaOp`:**
   - `svoStep_succ_repaired_lambda_pair`:
     `trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a ^ (k + 2), a * (k + 1))`.
   - `gamma0_repaired_lambda_pair`:
     `trackingPair [Γ₀] (lambdaOp stdΩ (baseΩ Γ₀) Γ₀) = (Γ₀ ^ 2, Γ₀)`.
   - `smallVeblenOrdinal_repaired_lambda_pair`:
     `trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a ^ ω, a * ω + 1)`.

3. **Exact Repaired-Wilken Global Walls:**
   - `gamma0_repaired_global_wall_exact`:
     `(trackingPair [] Γ₀).total = Γ₀ ^ 2 * (ω + 1) + Γ₀` (matching `RnSharpGammaZero`'s `G₀` bound).
   - `svoStep_succ_repaired_global_wall_exact`:
     `(trackingPair [] a).total = a * (a ^ (a ^ k) * ω) + a ^ (k + 2) + a * (k + 1)`.
   - `svoStep_ge_two_repaired_global_wall_exact` (`k ≥ 0`, `a = svoStep (k + 2)`):
     `(trackingPair [] a).total = a ^ (a ^ (k + 1)) * ω + a ^ (k + 3) + a * (k + 2)`.
   - `smallVeblenOrdinal_repaired_global_wall_exact`:
     `(trackingPair [] a).total = a ^ (a ^ ω) + a ^ ω + a * ω + 1`.

4. **Unconditional Native Wall Lower Bounds & Strict/Terminal Dichotomies:**
   - `svoStep_succ_repaired_wall_le_native`: unconditionally `(trackingPair [] a).total ≤ lhVal a`,
     with strict `<` whenever `muBase 1 a < muVal R a`.
   - `gamma0_repaired_wall_le_native`: unconditionally `Γ₀ ^ 2 * (ω + 1) + Γ₀ = (trackingPair [] Γ₀).total ≤ lhVal Γ₀`
     and `(trackingPair [] Γ₀).total ≤ g0Value`.
   - `smallVeblenOrdinal_repaired_wall_le_native`: unconditionally
     `(trackingPair [] a).total ≤ lhVal a`, strict `<` whenever `muBase 1 a < muVal R a`,
     and tight terminal sandwich `lhVal a < (trackingPair [] a).total + a` whenever
     `muVal R a = muBase 1 a`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion (kappaVal lhVal kappaVal_zero kappaVal_one)
open RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open RnCarlsonRow2Recurrence (muVal nuVal nuVal_le_nuVal_iff nuVal_mem_nuSet)
open FiniteArityVeblen (svoStep)
open Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenHeight
  (towerID nuWidth nuWidth_endpoint powerCap powerWidthIdx_mul
   successor_power_exact_width_nonterminal successor_power_terminal_residue
   terminalCap liftChart lowerChart chart_adjunction)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open DotWilkenBridgeEpsilonGridIdentity (first_sector_epsilon_grid_identity eps_first_sector_bho_inf)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope singleton_scope_mu primary_floor)
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base)
open DotWilkenBridgeNextEpsilonCone
  (epsilon_scope_local_principal_before_next repaired_principal_nu_next_epsilon
   mu_le_next_epsilon_through_BHO)
open DotWilkenBridgePowerCapBaseChange (nonterminal_limit_cap_exact terminal_limit_root_wall)
open DotWilkenBridgeRelativeWallAdd
  (relativeWallIndex relativeWall_lt_base relativeWall_add_base relativeWall_principal_grid)
open WilkenBridgeRelativeSvoAndLvo
  (relSvoStep relSvoStep_spec relSvoStep_base_one_eq relSVO relSVO_spec relSVO_base_one_eq
   muBase_relSvoStep_succ muBase_relSVO chi_opow_succ chi_opow_limit)
open WilkenBridgeBHODonorFanTower
  (below_BHO_epsilon_bridge svoStep_succ_bridge smallVeblenOrdinal_bridge)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W84CorrectedGlobalKappaDepth (rootState)
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W99UniformFiniteKappaTail (global_nat)
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)
open Wilken2021W211KappaPrincipalRays (public_same_principal_band_sum)

noncomputable section
set_option maxHeartbeats 2400000

/-! ### Section 1: Exact `lambdaOp` at `svoStep (k + 1)` and `smallVeblenOrdinal` -/

private theorem relTowerID_one_eq : HeightRelBaseWilkenMuTower.relTowerID 1 1 = towerID 1 := by
  unfold HeightRelBaseWilkenMuTower.relTowerID
  rw [baseΩ_one, DotWilkenHeight.towerID_eq_thetaSup]

private theorem omega_lt_of_eps {a : O} (ha : IsEps a) : (ω : O) < a := by
  calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
    _ < (ω : O) ^ a := (Ordinal.isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps ha)
    _ = a := ha

private theorem isPrincipal_opow_of_eps {a β : O} (ha : IsEps a) :
    IsAddPrincipal (a ^ β) := by
  have heq : a ^ β = (ω : O) ^ (a * β) := by
    conv_lhs => rw [← ha]
    rw [← Ordinal.opow_mul]
  rw [heq]
  exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩

private theorem omega_dvd_opow_of_eps {a β : O} (ha : IsEps a) (hβ : 0 < β) :
    (ω : O) ∣ a ^ β := by
  have hP := isPrincipal_opow_of_eps (β := β) ha
  have hle : (ω : O) ≤ a ^ β := by
    have h1 : (1 : O) ≤ β := Order.one_le_iff_pos.2 hβ
    calc (ω : O) ≤ a := (omega_lt_of_eps ha).le
      _ = a ^ (1 : O) := (Ordinal.opow_one a).symm
      _ ≤ a ^ β := Ordinal.opow_le_opow_right (one_lt_of_eps ha).pos h1
  exact principal_dvd_of_le isPrincipal_add_omega0 omega0_ne_zero hP.1 hP.2 hle

private theorem svoStep_succ_isTheta0 (k : ℕ) :
    IsTheta0 stdΩ (svoStep (k + 1)) := by
  let a := svoStep (k + 1)
  have hEq : relSvoStep 1 (k + 1) = a := relSvoStep_base_one_eq (k + 1)
  have hSpec := relSvoStep_spec (.inl rfl) (k + 1)
  have haE : IsEps a := hEq ▸ hSpec.1
  have haW : a < oneInf stdΩ := by
    have h := hSpec.2.2.2.2
    rw [hEq] at h
    simpa only [infOp, baseΩ_one] using h
  exact ⟨(TLim_zero_iff_lt_oneInf stdLadder (haW.trans (oneInf_lt stdLadder))).2 haW,
    principal_of_eps haE, stdΩ_zero ▸ (one_lt_of_eps haE).le, haW.trans (oneInf_lt stdLadder)⟩

private theorem smallVeblenOrdinal_isTheta0 :
    IsTheta0 stdΩ smallVeblenOrdinal := by
  let a := smallVeblenOrdinal
  have hEq : relSVO 1 = a := relSVO_base_one_eq
  have hSpec := relSVO_spec (.inl rfl)
  have haE : IsEps a := hEq ▸ hSpec.1
  have haW : a < oneInf stdΩ := by
    have h := hSpec.2.2.1.trans hSpec.2.2.2.2
    rw [hEq] at h
    simpa only [infOp, baseΩ_one] using h
  exact ⟨(TLim_zero_iff_lt_oneInf stdLadder (haW.trans (oneInf_lt stdLadder))).2 haW,
    principal_of_eps haE, stdΩ_zero ▸ (one_lt_of_eps haE).le, haW.trans (oneInf_lt stdLadder)⟩

/-- Exact `zetaDeg` and `lambdaOp` on the entire finite-arity Veblen spine `svoStep (k + 1)`
(`k = 0` is `Γ₀`, `k = 1` is Ackermann `φ(1,0,0,0)`):
`zetaDeg stdΩ a = 0` and `lambdaOp stdΩ (baseΩ a) a = a ^ (k + 2)`. -/
theorem svoStep_succ_lambda_exact (k : ℕ) :
    let a := svoStep (k + 1)
    zetaDeg stdΩ a = 0 ∧ lambdaOp stdΩ (baseΩ a) a = a ^ ((k + 2 : ℕ) : O) := by
  intro a
  have hEq : relSvoStep 1 (k + 1) = a := relSvoStep_base_one_eq (k + 1)
  have hSpec := relSvoStep_spec (.inl rfl) (k + 1)
  have haE : IsEps a := hEq ▸ hSpec.1
  let M := baseLadder (.inr haE : IsE1 a)
  have haDef : a = thetaLim stdΩ 0 (stdΩ 1 ^ ((k + 2 : ℕ) : O)) := by
    rw [← hEq]; unfold relSvoStep; rw [baseΩ_one]
  have hdom : stdΩ 1 ^ ((k + 2 : ℕ) : O) < thetaLimSup stdΩ 1 := by
    have hkΩ : ((k + 2 : ℕ) : O) < stdΩ 1 :=
      (Ordinal.natCast_lt_omega0 (k + 2)).trans (omega0_lt_Omega_succ stdLadder)
    have h1 : stdΩ 1 ^ ((k + 2 : ℕ) : O) < stdΩ 1 ^ stdΩ 1 :=
      (Ordinal.isNormal_opow (stdLadder.one_lt 0)).strictMono hkΩ
    exact h1.trans (WilkenBridgeRelativeSvoAndLvo.opow_Omega1_lt_thetaLimSup_of_ladder stdLadder)
  have hZ : arg0 stdΩ a = stdΩ 1 ^ ((k + 2 : ℕ) : O) := by
    rw [haDef, arg0_thetaLim stdLadder hdom]
  have hpow : stdΩ 1 ^ ((k + 2 : ℕ) : O) = stdΩ 1 * stdΩ 1 ^ ((k + 1 : ℕ) : O) := by
    have hexp : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by
      have : 1 + (k + 1) = k + 2 := by omega
      exact_mod_cast this
    rw [← hexp, Ordinal.opow_add, Ordinal.opow_one]
  have hdvd : stdΩ 1 ∣ arg0 stdΩ a := by
    rw [hZ, hpow]; exact dvd_mul_right (stdΩ 1) _
  have hmod0 : arg0 stdΩ a % stdΩ 1 = 0 := Ordinal.mod_eq_zero_of_dvd hdvd
  have hargD : argD stdΩ a = stdΩ 1 ^ ((k + 2 : ℕ) : O) := by
    have F := lvl_add_mod0 (Ω := stdΩ) (arg0 stdΩ a)
    change argD stdΩ a + arg0 stdΩ a % stdΩ 1 = arg0 stdΩ a at F
    rwa [hmod0, add_zero, hZ] at F
  have hargD_ne : argD stdΩ a ≠ 0 := by
    rw [hargD]; exact (Ordinal.opow_pos _ (stdLadder.pos 1)).ne'
  have hzeta : zetaDeg stdΩ a = 0 := zetaDeg_eq_zero_iff.2 (.inr (.inl hmod0))
  refine ⟨hzeta, ?_⟩
  rw [(lemma_3_14a stdLadder M (baseΩ_zero a) (svoStep_succ_isTheta0 k) hargD_ne).2,
    hzeta, add_zero]
  have hMu : muOp stdΩ (baseΩ a) a = (ω : O) ^ (a ^ ((k + 1 : ℕ) : O) + 1) := by
    have h := (muBase_relSvoStep_succ (.inl rfl) k).1
    rw [hEq] at h
    simpa only [muBase, baseΩ_one] using h
  have hk1_pos : (0 : O) < ((k + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos k
  have hdvdω : (ω : O) ∣ a ^ ((k + 1 : ℕ) : O) := omega_dvd_opow_of_eps haE hk1_pos
  have hk_lt_a : (k : O) < a := (Ordinal.natCast_lt_omega0 k).trans (omega_lt_of_eps haE)
  have hchi : chi (baseΩ a) (a ^ ((k + 1 : ℕ) : O)) = 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using chi_opow_succ haE hk_lt_a
  have hlog : logend ((ω : O) ^ (a ^ ((k + 1 : ℕ) : O) + 1)) =
      a ^ ((k + 1 : ℕ) : O) + ((1 : ℕ) : O) := by
    rw [Nat.cast_one, mu_log_pow]
  rw [hMu, rhoOp_eq hdvdω hlog, hchi, Nat.sub_self, Nat.cast_zero, add_zero, baseΩ_zero]
  have hexp : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by
    have : 1 + (k + 1) = k + 2 := by omega
    exact_mod_cast this
  calc a * a ^ ((k + 1 : ℕ) : O)
      = a ^ (1 : O) * a ^ ((k + 1 : ℕ) : O) := by rw [Ordinal.opow_one]
    _ = a ^ ((1 : O) + ((k + 1 : ℕ) : O)) := (Ordinal.opow_add a 1 _).symm
    _ = a ^ ((k + 2 : ℕ) : O) := by rw [hexp]

/-- Exact `lambdaOp` at `Γ₀ = svoStep 1`: `lambdaOp stdΩ (baseΩ Γ₀) Γ₀ = Γ₀ ^ 2`. -/
theorem gamma0_lambda_exact :
    zetaDeg stdΩ Γ₀ = 0 ∧ lambdaOp stdΩ (baseΩ Γ₀) Γ₀ = (Γ₀ : O) ^ (2 : O) := by
  have h := svoStep_succ_lambda_exact 0
  have hG : svoStep 1 = Γ₀ := by
    rw [← relSvoStep_base_one_eq 1, WilkenBridgeRelativeSvoAndLvo.relSvoStep_one_eq_relGammaZero,
      WilkenBridgeRelativeGammaZero.relGammaZero_one_eq_gamma0]
  rw [hG] at h
  simpa only [zero_add, Nat.cast_ofNat] using h

/-- Exact `zetaDeg` and `lambdaOp` at the Small Veblen Ordinal `SVO = smallVeblenOrdinal`:
`zetaDeg stdΩ SVO = 0` and `lambdaOp stdΩ (baseΩ SVO) SVO = SVO ^ ω`. -/
theorem smallVeblenOrdinal_lambda_exact :
    let a := smallVeblenOrdinal
    zetaDeg stdΩ a = 0 ∧ lambdaOp stdΩ (baseΩ a) a = a ^ (ω : O) := by
  intro a
  have hEq : relSVO 1 = a := relSVO_base_one_eq
  have hSpec := relSVO_spec (.inl rfl)
  have haE : IsEps a := hEq ▸ hSpec.1
  let M := baseLadder (.inr haE : IsE1 a)
  have haDef : a = thetaLim stdΩ 0 (stdΩ 1 ^ (ω : O)) := by
    rw [← hEq]; unfold relSVO; rw [baseΩ_one]
  have hdom : stdΩ 1 ^ (ω : O) < thetaLimSup stdΩ 1 := by
    have h1 : stdΩ 1 ^ (ω : O) < stdΩ 1 ^ stdΩ 1 :=
      (Ordinal.isNormal_opow (stdLadder.one_lt 0)).strictMono (omega0_lt_Omega_succ stdLadder)
    exact h1.trans (WilkenBridgeRelativeSvoAndLvo.opow_Omega1_lt_thetaLimSup_of_ladder stdLadder)
  have hZ : arg0 stdΩ a = stdΩ 1 ^ (ω : O) := by
    rw [haDef, arg0_thetaLim stdLadder hdom]
  have hpow : stdΩ 1 ^ (ω : O) = stdΩ 1 * stdΩ 1 ^ (ω : O) := by
    conv_lhs => rw [← Ordinal.one_add_omega0]
    rw [Ordinal.opow_add, Ordinal.opow_one]
  have hdvd : stdΩ 1 ∣ arg0 stdΩ a := by
    rw [hZ, hpow]; exact dvd_mul_right (stdΩ 1) _
  have hmod0 : arg0 stdΩ a % stdΩ 1 = 0 := Ordinal.mod_eq_zero_of_dvd hdvd
  have hargD : argD stdΩ a = stdΩ 1 ^ (ω : O) := by
    have F := lvl_add_mod0 (Ω := stdΩ) (arg0 stdΩ a)
    change argD stdΩ a + arg0 stdΩ a % stdΩ 1 = arg0 stdΩ a at F
    rwa [hmod0, add_zero, hZ] at F
  have hargD_ne : argD stdΩ a ≠ 0 := by
    rw [hargD]; exact (Ordinal.opow_pos _ (stdLadder.pos 1)).ne'
  have hzeta : zetaDeg stdΩ a = 0 := zetaDeg_eq_zero_iff.2 (.inr (.inl hmod0))
  refine ⟨hzeta, ?_⟩
  rw [(lemma_3_14a stdLadder M (baseΩ_zero a) smallVeblenOrdinal_isTheta0 hargD_ne).2,
    hzeta, add_zero]
  have hMu : muOp stdΩ (baseΩ a) a = (ω : O) ^ (a ^ (ω : O)) := by
    have h := (muBase_relSVO (.inl rfl)).1
    rw [hEq] at h
    simpa only [muBase, baseΩ_one] using h
  have hdvdω : (ω : O) ∣ a ^ (ω : O) := omega_dvd_opow_of_eps haE omega0_pos
  have hlog : logend ((ω : O) ^ (a ^ (ω : O))) = a ^ (ω : O) + ((0 : ℕ) : O) := by
    rw [Nat.cast_zero, add_zero, mu_log_pow]
  rw [hMu, rhoOp_eq hdvdω hlog, Nat.zero_sub, Nat.cast_zero, add_zero, baseΩ_zero]
  calc a * a ^ (ω : O)
      = a ^ (1 : O) * a ^ (ω : O) := by rw [Ordinal.opow_one]
    _ = a ^ ((1 : O) + (ω : O)) := (Ordinal.opow_add a 1 ω).symm
    _ = a ^ (ω : O) := by rw [Ordinal.one_add_omega0]

/-! ### Section 2: Exact Repaired-Wilken Local Tracking Pairs on `lambdaOp` -/

private theorem trackingPair_mul_nat_succ {a : O} (E : IsEps a) (H : a ≤ towerID 1)
    (m : ℕ) (hcap : a * ((m + 1 : ℕ) : O) ≤ lambdaOp stdΩ (baseΩ a) a) :
    trackingPair [a] (a * ((m + 1 : ℕ) : O)) = (a * ((m + 1 : ℕ) : O), 0) := by
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have ap : 0 < a := (one_lt_of_eps E).pos
  let T := singletonScope a E ai
  have hTcap : T.stack.cap = lambdaOp stdΩ (baseΩ a) a := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = lambdaOp stdΩ (baseΩ a) a
    rw [primary_floor, baseΩ_one]
  have hlam_ins : lambdaOp stdΩ (baseΩ a) a < infOp a := by
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  induction m with
  | zero =>
    have h1 : a * ((0 + 1 : ℕ) : O) = a := by simp
    rw [h1] at hcap ⊢
    let s : State primaryBlock := ⟨T.stack, a, T.legal, hTcap.symm ▸ hcap, lt_infOp (.inr E)⟩
    exact (tracking_pair_from_state s (by change [a] ≠ []; simp)).trans
      (repaired_singleton_base E H s rfl rfl)
  | succ m ih =>
    have hm_le : a * ((m + 1 : ℕ) : O) ≤ a * ((m + 2 : ℕ) : O) :=
      mul_le_mul_right (by exact_mod_cast Nat.le_succ (m + 1)) a
    have hih := ih (hm_le.trans hcap)
    have hsum : a * ((m + 2 : ℕ) : O) = a + a * ((m + 1 : ℕ) : O) := by
      have hexp : ((m + 2 : ℕ) : O) = 1 + ((m + 1 : ℕ) : O) := by
        have : m + 2 = 1 + (m + 1) := by omega
        exact_mod_cast this
      rw [hexp, mul_add, mul_one]
    have hPa : IsAddPrincipal a := ⟨principal_of_eps E, ap.ne'⟩
    have hmpos : 0 < a * ((m + 1 : ℕ) : O) := mul_pos ap (by exact_mod_cast Nat.succ_pos m)
    have hband : a + a * ((m + 1 : ℕ) : O) < a * ω := by
      rw [← hsum]
      exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (m + 2)) ap
    have hV : ValidKappa [a] (a + a * ((m + 1 : ℕ) : O)) := by
      apply Or.inr
      refine ⟨T, by simp, Or.inl ⟨?_, ?_⟩⟩
      · change a + a * ((m + 1 : ℕ) : O) ≤ T.stack.cap
        rw [← hsum, hTcap]; exact hcap
      · rw [← hsum]; exact hcap.trans_lt hlam_ins
    have hsplit := public_same_principal_band_sum hPa hmpos hband hV
    have hbase : trackingPair [a] a = (a, 0) := by
      have h1 : a ≤ a * ((m + 2 : ℕ) : O) := by
        simpa only [mul_one] using mul_le_mul_right (by exact_mod_cast Nat.succ_pos (m + 1) : (1 : O) ≤ ((m + 2 : ℕ) : O)) a
      have hle : a ≤ T.stack.cap := hTcap.symm ▸ (h1.trans hcap)
      let s : State primaryBlock := ⟨T.stack, a, T.legal, hle, lt_infOp (.inr E)⟩
      exact (tracking_pair_from_state s (by change [a] ≠ []; simp)).trans
        (repaired_singleton_base E H s rfl rfl)
    rw [hsum, hsplit, hbase, hih]
    simp [Pair.total]

private theorem opow_lt_nextEps_of_lt {a β : O} (E : IsEps a) (hβ : β < a) :
    a ^ β < nextEps a := by
  have heq : a ^ β = (ω : O) ^ (a * β) := by
    conv_lhs => rw [← E]
    rw [← Ordinal.opow_mul]
  rw [heq]
  have hmul : a * β < nextEps a :=
    (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (hβ.trans (lt_nextEps a))
  calc (ω : O) ^ (a * β) < (ω : O) ^ nextEps a :=
        (Ordinal.isNormal_opow one_lt_omega0).strictMono hmul
    _ = nextEps a := nextEps_isEps a

/-- Exact repaired-Wilken local tracking pair on `lambdaOp` along the finite-arity Veblen spine:
for every `k : ℕ` and `a = svoStep (k + 1)`,
`trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a ^ (k + 2), a * (k + 1))`. -/
theorem svoStep_succ_repaired_lambda_pair (k : ℕ) :
    let a := svoStep (k + 1)
    trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) =
      (a ^ ((k + 2 : ℕ) : O), a * ((k + 1 : ℕ) : O)) := by
  intro a
  have hEq : relSvoStep 1 (k + 1) = a := relSvoStep_base_one_eq (k + 1)
  have hSpec := relSvoStep_spec (.inl rfl) (k + 1)
  have E : IsEps a := hEq ▸ hSpec.1
  have H : a ≤ towerID 1 := by
    have h := hSpec.2.2.2.1
    rw [hEq, relTowerID_one_eq] at h
    exact h.le
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have ap : 0 < a := (one_lt_of_eps E).pos
  have hlam : lambdaOp stdΩ (baseΩ a) a = a ^ ((k + 2 : ℕ) : O) :=
    (svoStep_succ_lambda_exact k).2
  let T := singletonScope a E ai
  have hTcap : T.stack.cap = a ^ ((k + 2 : ℕ) : O) := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = a ^ ((k + 2 : ℕ) : O)
    rw [primary_floor, baseΩ_one, hlam]
  have hins : a ^ ((k + 2 : ℕ) : O) < infOp a := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  let s : State primaryBlock := ⟨T.stack, a ^ ((k + 2 : ℕ) : O), T.legal, hTcap.ge, hins⟩
  have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
  change trackingPair [a] (a ^ ((k + 2 : ℕ) : O)) = localCountableFix s at F
  rw [hlam, F]
  have Ps : IsAddPrincipal s.x := isPrincipal_opow_of_eps E
  have upper : a < a ^ ((k + 2 : ℕ) : O) := by
    calc a = a ^ (1 : O) := (Ordinal.opow_one a).symm
      _ < a ^ ((k + 2 : ℕ) : O) :=
        (Ordinal.isNormal_opow (one_lt_of_eps E)).strictMono (by exact_mod_cast (by omega : 1 < k + 2))
  have hk2_lt_a : ((k + 2 : ℕ) : O) < a :=
    (Ordinal.natCast_lt_omega0 (k + 2)).trans (omega_lt_of_eps E)
  have B : a ^ ((k + 2 : ℕ) : O) < nextEps a := opow_lt_nextEps_of_lt E hk2_lt_a
  have N : ¬ IsEps s.x := fun he => B.not_ge (nextEps_le_of_lt_eps upper he)
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal) upper s.inside Ps N
  let t := cutCall s _ J.1 J.2
  have htx : t.dst.x = a * ((k + 1 : ℕ) : O) := by
    change log ω ((a ^ ((k + 2 : ℕ) : O)) / a) = a * ((k + 1 : ℕ) : O)
    have hpow : a ^ ((k + 2 : ℕ) : O) = a * a ^ ((k + 1 : ℕ) : O) := by
      have hexp : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by
        have : 1 + (k + 1) = k + 2 := by omega
        exact_mod_cast this
      rw [← hexp, Ordinal.opow_add, Ordinal.opow_one]
    have hpow2 : a ^ ((k + 1 : ℕ) : O) = (ω : O) ^ (a * ((k + 1 : ℕ) : O)) := by
      conv_lhs => rw [← E]
      rw [← Ordinal.opow_mul]
    rw [hpow, Ordinal.mul_div_cancel _ ap.ne', hpow2, log_opow one_lt_omega0]
  have hmul_le_lam : a * ((k + 1 : ℕ) : O) ≤ lambdaOp stdΩ (baseΩ a) a := by
    rw [hlam]
    have hpow : a ^ ((k + 2 : ℕ) : O) = a * a ^ ((k + 1 : ℕ) : O) := by
      have hexp : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by
        have : 1 + (k + 1) = k + 2 := by omega
        exact_mod_cast this
      rw [← hexp, Ordinal.opow_add, Ordinal.opow_one]
    rw [hpow]
    have hk1_le : ((k + 1 : ℕ) : O) ≤ a ^ ((k + 1 : ℕ) : O) :=
      ((Ordinal.natCast_lt_omega0 (k + 1)).trans (omega_lt_of_eps E)).le.trans
        (by
          calc a = a ^ (1 : O) := (Ordinal.opow_one a).symm
            _ ≤ a ^ ((k + 1 : ℕ) : O) :=
              Ordinal.opow_le_opow_right ap (by exact_mod_cast Nat.succ_pos k))
    exact mul_le_mul_right hk1_le a
  have ht_eq : localCountableFix t.dst = (a * ((k + 1 : ℕ) : O), 0) := by
    have Ft := tracking_pair_from_state t.dst (by change [a] ≠ []; simp)
    change trackingPair [a] t.dst.x = localCountableFix t.dst at Ft
    rw [← Ft, htx]
    exact trackingPair_mul_nat_succ E H k hmul_le_lam
  have k1 := epsilon_scope_local_principal_before_next (C := primaryBlock) (s := s)
    rfl rfl rfl E H Ps upper B
  have D := congrArg Prod.snd
    (fixed_log (fun y h => (globalFix y (h.trans primaryBlock.small)).2) s Ps upper N)
  change (localCountableFix s).2 = (localCountableFix t.dst).total at D
  rw [ht_eq] at D
  exact Prod.ext k1 (D.trans (add_zero _))

/-- Exact repaired-Wilken local tracking pair on `lambdaOp` at `Γ₀ = svoStep 1`:
`trackingPair [Γ₀] (lambdaOp stdΩ (baseΩ Γ₀) Γ₀) = (Γ₀ ^ 2, Γ₀)`. -/
theorem gamma0_repaired_lambda_pair :
    trackingPair [Γ₀] (lambdaOp stdΩ (baseΩ Γ₀) Γ₀) = ((Γ₀ : O) ^ (2 : O), Γ₀) := by
  have h := svoStep_succ_repaired_lambda_pair 0
  have hG : svoStep 1 = Γ₀ := by
    rw [← relSvoStep_base_one_eq 1, WilkenBridgeRelativeSvoAndLvo.relSvoStep_one_eq_relGammaZero,
      WilkenBridgeRelativeGammaZero.relGammaZero_one_eq_gamma0]
  rw [hG] at h
  simpa only [zero_add, Nat.cast_ofNat, Nat.cast_one, mul_one] using h

private theorem globalFix_one_total : (trackingPair [] (1 : O)).total = 1 := by
  have oCt : ((1 : ℕ) : O) < ω₁ := by
    rw [Nat.cast_one]
    exact (one_lt_of_eps (opow_infOp (.inl rfl))).trans
      (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  have h1 : globalFix (1 : O) (Nat.cast_one (R := O) ▸ oCt) = (1, 0) := by
    simpa only [Nat.cast_one] using global_nat 1 oCt
  rw [trackingPair, if_pos rfl, dif_pos (Nat.cast_one (R := O) ▸ oCt), h1]
  simp [Pair.total]

private theorem globalFix_eq_primaryBlock_unit_local {β : O} (βp : 0 < β) (βI : β < infOp 1) :
    let u : State primaryBlock := ⟨.unit, β, trivial,
      by change β ≤ infOp primaryBlock.floor; rw [primary_floor]; exact βI.le,
      by change β < infOp primaryBlock.floor; rw [primary_floor]; exact βI⟩
    localCountableFix u = trackingPair [] β := by
  intro u
  have βCt : β < ω₁ := βI.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  have hseg : upsilonSeg β = (0, 0) := upsilonSeg_eq_zero_iff.2 (by rwa [upsilon_one])
  rw [trackingPair, if_pos rfl, dif_pos βCt, globalFix_unfold βCt βp.ne']
  have hB : Wilken2021W84CorrectedGlobalKappaDepth.blockOf β βCt = primaryBlock := by
    unfold Wilken2021W84CorrectedGlobalKappaDepth.blockOf primaryBlock
    simp [hseg]
  have hcongr : ∀ (B : Block) (h : B = primaryBlock) (s1 : State B) (s2 : State primaryBlock),
      s1.stack = .unit → s2.stack = .unit → s1.x = s2.x →
      localCountableFix s1 = localCountableFix s2 := by
    rintro _ rfl ⟨st1, x1, l1, c1, i1⟩ ⟨st2, x2, l2, c2, i2⟩ h1 h2 hx
    dsimp only at h1 h2 hx
    subst h1 h2 hx
    rfl
  exact (hcongr _ hB (rootState β βCt) u rfl rfl rfl).symm

/-- Exact repaired-Wilken local tracking pair on `lambdaOp` at the Small Veblen Ordinal
`SVO = smallVeblenOrdinal`:
`trackingPair [SVO] (lambdaOp stdΩ (baseΩ SVO) SVO) = (SVO ^ ω, SVO * ω + 1)`. -/
theorem smallVeblenOrdinal_repaired_lambda_pair :
    let a := smallVeblenOrdinal
    trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a ^ (ω : O), a * ω + 1) := by
  intro a
  have hEq : relSVO 1 = a := relSVO_base_one_eq
  have hSpec := relSVO_spec (.inl rfl)
  have E : IsEps a := hEq ▸ hSpec.1
  have H : a ≤ towerID 1 := by
    have h := hSpec.2.2.1.trans hSpec.2.2.2.1
    rw [hEq, relTowerID_one_eq] at h
    exact h.le
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have ap : 0 < a := (one_lt_of_eps E).pos
  have hlam : lambdaOp stdΩ (baseΩ a) a = a ^ (ω : O) := smallVeblenOrdinal_lambda_exact.2
  let T := singletonScope a E ai
  have hTcap : T.stack.cap = a ^ (ω : O) := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = a ^ (ω : O)
    rw [primary_floor, baseΩ_one, hlam]
  have hins : a ^ (ω : O) < infOp a := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  -- Step 1: evaluate `trackingPair [a] (a * ω) = (a * ω, 1)`.
  have hω_lt_a : (ω : O) < a := omega_lt_of_eps E
  have haω_le_pow : a * ω ≤ a ^ (ω : O) := by
    calc a * ω ≤ a * a := mul_le_mul_right hω_lt_a.le a
      _ = a ^ (2 : O) := by
          have h2 : (1 : O) + 1 = 2 := by norm_num
          rw [← h2, Ordinal.opow_add, Ordinal.opow_one]
      _ ≤ a ^ (ω : O) := Ordinal.opow_le_opow_right ap (Ordinal.natCast_lt_omega0 2).le
  have hpair_aω : trackingPair [a] (a * ω) = (a * ω, 1) := by
    let s0 : State primaryBlock := ⟨T.stack, a * ω, T.legal, hTcap.symm ▸ haω_le_pow,
      haω_le_pow.trans_lt hins⟩
    have F0 := tracking_pair_from_state s0 (by change [a] ≠ []; simp)
    change trackingPair [a] (a * ω) = localCountableFix s0 at F0
    rw [F0]
    have P0 : (ω : O) ^ (a + 1) = a * ω := by rw [Ordinal.opow_add_one, E]
    have Ps0 : IsAddPrincipal s0.x := by
      change IsAddPrincipal (a * ω)
      rw [← P0]
      exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
    have upper0 : a < a * ω := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 ap
    have B0 : a * ω < nextEps a :=
      (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (hω_lt_a.trans (lt_nextEps a))
    have N0 : ¬ IsEps s0.x := fun he => B0.not_ge (nextEps_le_of_lt_eps upper0 he)
    let J0 := current_quotient_guard (reference_policy s0.stack.bases (s0.stack.bases_E s0.legal))
      (s0.stack.baseE s0.legal) (s0.stack.countable_base s0.legal) upper0 s0.inside Ps0 N0
    let t0 := cutCall s0 _ J0.1 J0.2
    have htx0 : t0.dst.x = 1 := by
      change log ω ((a * ω) / a) = 1
      rw [Ordinal.mul_div_cancel _ ap.ne']
      exact (congrArg (log ω) (Ordinal.opow_one ω).symm).trans (log_opow one_lt_omega0 1)
    have h1a : (1 : O) < a := one_lt_of_eps E
    have h1I : (1 : O) < infOp 1 := h1a.trans ai
    let U : State primaryBlock := ⟨.unit, t0.dst.x, trivial,
      by change t0.dst.x ≤ infOp primaryBlock.floor; rw [primary_floor, htx0]; exact h1I.le,
      by change t0.dst.x < infOp primaryBlock.floor; rw [primary_floor, htx0]; exact h1I⟩
    have herase : localCountableFix t0.dst = localCountableFix U :=
      repaired_erase_above t0.dst.x t0.dst U a rfl rfl rfl (htx0.symm ▸ h1a)
    have hU_eq : localCountableFix U = trackingPair [] 1 := by
      have hcongr : ∀ (s1 s2 : State primaryBlock),
          s1.stack = .unit → s2.stack = .unit → s1.x = s2.x →
          localCountableFix s1 = localCountableFix s2 := by
        rintro ⟨st1, x1, l1, c1, i1⟩ ⟨st2, x2, l2, c2, i2⟩ h1 h2 hx
        dsimp only at h1 h2 hx
        subst h1 h2 hx
        rfl
      let U' : State primaryBlock := ⟨.unit, 1, trivial,
        by change (1 : O) ≤ infOp primaryBlock.floor; rw [primary_floor]; exact h1I.le,
        by change (1 : O) < infOp primaryBlock.floor; rw [primary_floor]; exact h1I⟩
      exact (hcongr U U' rfl rfl htx0).trans (globalFix_eq_primaryBlock_unit_local zero_lt_one h1I)
    have k0 := epsilon_scope_local_principal_before_next (C := primaryBlock) (s := s0)
      rfl rfl rfl E H Ps0 upper0 B0
    have D0 := congrArg Prod.snd
      (fixed_log (fun y h => (globalFix y (h.trans primaryBlock.small)).2) s0 Ps0 upper0 N0)
    change (localCountableFix s0).2 = (localCountableFix t0.dst).total at D0
    rw [herase, hU_eq, globalFix_one_total] at D0
    exact Prod.ext k0 D0
  -- Step 2: evaluate `trackingPair [a] (a ^ ω) = (a ^ ω, a * ω + 1)`.
  let s : State primaryBlock := ⟨T.stack, a ^ (ω : O), T.legal, hTcap.ge, hins⟩
  have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
  change trackingPair [a] (a ^ (ω : O)) = localCountableFix s at F
  rw [hlam, F]
  have Ps : IsAddPrincipal s.x := isPrincipal_opow_of_eps E
  have upper : a < a ^ (ω : O) := by
    calc a = a ^ (1 : O) := (Ordinal.opow_one a).symm
      _ < a ^ (ω : O) := (Ordinal.isNormal_opow (one_lt_of_eps E)).strictMono one_lt_omega0
  have B : a ^ (ω : O) < nextEps a := opow_lt_nextEps_of_lt E hω_lt_a
  have N : ¬ IsEps s.x := fun he => B.not_ge (nextEps_le_of_lt_eps upper he)
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal) upper s.inside Ps N
  let t := cutCall s _ J.1 J.2
  have htx : t.dst.x = a * ω := by
    change log ω ((a ^ (ω : O)) / a) = a * ω
    have hpow : a ^ (ω : O) = a * a ^ (ω : O) := by
      conv_lhs => rw [← Ordinal.one_add_omega0]
      rw [Ordinal.opow_add, Ordinal.opow_one]
    have hpow2 : a ^ (ω : O) = (ω : O) ^ (a * ω) := by
      conv_lhs => rw [← E]
      rw [← Ordinal.opow_mul]
    rw [hpow, Ordinal.mul_div_cancel _ ap.ne', hpow2, log_opow one_lt_omega0]
  have ht_eq : localCountableFix t.dst = (a * ω, 1) := by
    have Ft := tracking_pair_from_state t.dst (by change [a] ≠ []; simp)
    change trackingPair [a] t.dst.x = localCountableFix t.dst at Ft
    rw [← Ft, htx]
    exact hpair_aω
  have k1 := epsilon_scope_local_principal_before_next (C := primaryBlock) (s := s)
    rfl rfl rfl E H Ps upper B
  have D := congrArg Prod.snd
    (fixed_log (fun y h => (globalFix y (h.trans primaryBlock.small)).2) s Ps upper N)
  change (localCountableFix s).2 = (localCountableFix t.dst).total at D
  rw [ht_eq] at D
  exact Prod.ext k1 D

/-! ### Section 3: Exact Repaired-Wilken Global Walls at `Γ₀`, `svoStep (k + 1)`, and `SVO` -/

private theorem repaired_nu_at_principal_muBase {a : O} (E : IsEps a) (H : a ≤ towerID 1)
    (hP : IsAddPrincipal (muBase 1 a)) (hM1 : 1 < muBase 1 a) :
    fixedOps.nu [a] (muBase 1 a) = a * muBase 1 a := by
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  let S := singletonScope a E ai
  have SM := singleton_scope_mu E ai
  exact repaired_principal_nu_next_epsilon E H hP hM1 le_rfl
    (mu_le_next_epsilon_through_BHO E H) S SM

/-- Exact repaired-Wilken global wall along the entire finite-arity Veblen spine:
for every `k : ℕ` and `a = svoStep (k + 1)`,
`(trackingPair [] a).total = a * (a ^ (a ^ k) * ω) + a ^ (k + 2) + a * (k + 1)`. -/
theorem svoStep_succ_repaired_global_wall_exact (k : ℕ) :
    let a := svoStep (k + 1)
    fixedOps.nu [a] (muBase 1 a) = a * (a ^ (a ^ (k : O)) * ω) ∧
    (trackingPair [] a).total =
      a * (a ^ (a ^ (k : O)) * ω) + a ^ ((k + 2 : ℕ) : O) + a * ((k + 1 : ℕ) : O) := by
  intro a
  have hEq : relSvoStep 1 (k + 1) = a := relSvoStep_base_one_eq (k + 1)
  have hSpec := relSvoStep_spec (.inl rfl) (k + 1)
  have E : IsEps a := hEq ▸ hSpec.1
  have H : a ≤ towerID 1 := by
    have h := hSpec.2.2.2.1
    rw [hEq, relTowerID_one_eq] at h
    exact h.le
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have ap : 0 < a := (one_lt_of_eps E).pos
  have hMu1 : muBase 1 a = (ω : O) ^ (a ^ ((k + 1 : ℕ) : O) + 1) := by
    have h := (muBase_relSvoStep_succ (.inl rfl) k).1
    rwa [hEq] at h
  have hMu2 : muBase 1 a = a ^ (a ^ (k : O)) * ω := by
    have h := (muBase_relSvoStep_succ (.inl rfl) k).2
    rwa [hEq] at h
  have hP : IsAddPrincipal (muBase 1 a) := by
    rw [hMu1]; exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have hM1 : 1 < muBase 1 a := by
    rw [hMu1]
    have hpos : (0 : O) < a ^ ((k + 1 : ℕ) : O) + 1 := zero_lt_one.trans_le le_add_self
    exact (Ordinal.opow_zero (ω : O)).symm.trans_lt
      ((Ordinal.isNormal_opow one_lt_omega0).strictMono hpos)
  have hnu : fixedOps.nu [a] (muBase 1 a) = a * (a ^ (a ^ (k : O)) * ω) := by
    rw [repaired_nu_at_principal_muBase E H hP hM1, hMu2]
  have hkap : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  refine ⟨hnu, ?_⟩
  rw [global_epsilon_wall_formula E ai hM1, hkap, hnu, svoStep_succ_repaired_lambda_pair k]
  simp only [Pair.total]
  have hnuP : IsPrincipal (· + ·) (a * (a ^ (a ^ (k : O)) * ω)) := by
    rw [← hMu2, hMu1, ← E, ← Ordinal.opow_add]
    exact isPrincipal_add_omega0_opow _
  have ha_lt : a < a * (a ^ (a ^ (k : O)) * ω) := by
    rw [← hMu2]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hM1 ap
  have habs : a + a * (a ^ (a ^ (k : O)) * ω) = a * (a ^ (a ^ (k : O)) * ω) :=
    isPrincipal_add_iff_add_left_eq_self.1 hnuP a ha_lt
  calc a + (a * (a ^ (a ^ (k : O)) * ω) + (a ^ ((k + 2 : ℕ) : O) + a * ((k + 1 : ℕ) : O)))
      = (a + a * (a ^ (a ^ (k : O)) * ω)) + a ^ ((k + 2 : ℕ) : O) + a * ((k + 1 : ℕ) : O) := by
          simp only [add_assoc]
    _ = a * (a ^ (a ^ (k : O)) * ω) + a ^ ((k + 2 : ℕ) : O) + a * ((k + 1 : ℕ) : O) := by
          rw [habs]

/-- **Exact Repaired-Wilken Global Wall at `Γ₀ = svoStep 1`:**
`(trackingPair [] Γ₀).total = Γ₀ ^ 2 * (ω + 1) + Γ₀`, matching `RnSharpGammaZero`'s `G₀` bound. -/
theorem gamma0_repaired_global_wall_exact :
    fixedOps.nu [Γ₀] (muBase 1 Γ₀) = (Γ₀ : O) ^ (2 : O) * ω ∧
    (trackingPair [] Γ₀).total = (Γ₀ : O) ^ (2 : O) * (ω + 1) + Γ₀ := by
  have h := svoStep_succ_repaired_global_wall_exact 0
  have hG : svoStep 1 = Γ₀ := by
    rw [← relSvoStep_base_one_eq 1, WilkenBridgeRelativeSvoAndLvo.relSvoStep_one_eq_relGammaZero,
      WilkenBridgeRelativeGammaZero.relGammaZero_one_eq_gamma0]
  rw [hG] at h
  have hsq : (Γ₀ : O) * ((Γ₀ : O) * ω) = (Γ₀ : O) ^ (2 : O) * ω := by
    have h2 : (1 : O) + 1 = 2 := by norm_num
    rw [← mul_assoc, ← h2, Ordinal.opow_add, Ordinal.opow_one]
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_zero, Ordinal.opow_zero, Ordinal.opow_one, hsq] using h.1
  · have hw : (trackingPair [] Γ₀).total = (Γ₀ : O) ^ (2 : O) * ω + (Γ₀ : O) ^ (2 : O) + Γ₀ := by
      simpa only [zero_add, Nat.cast_zero, Ordinal.opow_zero, Ordinal.opow_one, Nat.cast_ofNat,
        Nat.cast_one, mul_one, hsq] using h.2
    rw [hw, mul_add, mul_one]

/-- **Simplified Repaired-Wilken Global Wall on the Higher Finite-Arity Spine (`k ≥ 0`, `a = svoStep (k + 2)`):**
starting at the Ackermann ordinal `φ(1,0,0,0) = svoStep 2` (`k = 0`), the leading `a *` absorbs
into `a ^ (a ^ (k + 1))`, giving:
`(trackingPair [] a).total = a ^ (a ^ (k + 1)) * ω + a ^ (k + 3) + a * (k + 2)`. -/
theorem svoStep_ge_two_repaired_global_wall_exact (k : ℕ) :
    let a := svoStep (k + 2)
    fixedOps.nu [a] (muBase 1 a) = a ^ (a ^ ((k + 1 : ℕ) : O)) * ω ∧
    (trackingPair [] a).total =
      a ^ (a ^ ((k + 1 : ℕ) : O)) * ω + a ^ ((k + 3 : ℕ) : O) + a * ((k + 2 : ℕ) : O) := by
  intro a
  have h := svoStep_succ_repaired_global_wall_exact (k + 1)
  have hEq : relSvoStep 1 (k + 2) = a := relSvoStep_base_one_eq (k + 2)
  have E : IsEps a := hEq ▸ (relSvoStep_spec (.inl rfl) (k + 2)).1
  have habs_exp : (1 : O) + a ^ ((k + 1 : ℕ) : O) = a ^ ((k + 1 : ℕ) : O) := by
    have hP := isPrincipal_opow_of_eps (β := ((k + 1 : ℕ) : O)) E
    have h1_lt : (1 : O) < a ^ ((k + 1 : ℕ) : O) := by
      calc (1 : O) < a := one_lt_of_eps E
        _ = a ^ (1 : O) := (Ordinal.opow_one a).symm
        _ ≤ a ^ ((k + 1 : ℕ) : O) :=
          Ordinal.opow_le_opow_right (one_lt_of_eps E).pos (by exact_mod_cast Nat.succ_pos k)
    exact isPrincipal_add_iff_add_left_eq_self.1 hP.1 1 h1_lt
  have habs : a * (a ^ (a ^ ((k + 1 : ℕ) : O)) * ω) = a ^ (a ^ ((k + 1 : ℕ) : O)) * ω := by
    calc a * (a ^ (a ^ ((k + 1 : ℕ) : O)) * ω)
        = (a ^ (1 : O) * a ^ (a ^ ((k + 1 : ℕ) : O))) * ω := by rw [Ordinal.opow_one, mul_assoc]
      _ = a ^ ((1 : O) + a ^ ((k + 1 : ℕ) : O)) * ω := by rw [Ordinal.opow_add]
      _ = a ^ (a ^ ((k + 1 : ℕ) : O)) * ω := by rw [habs_exp]
  refine ⟨?_, ?_⟩
  · exact h.1.trans habs
  · have h2 := h.2
    change (trackingPair [] a).total =
      a * (a ^ (a ^ ((k + 1 : ℕ) : O)) * ω) + a ^ ((k + 3 : ℕ) : O) + a * ((k + 2 : ℕ) : O) at h2
    rwa [habs] at h2

/-- **Exact Repaired-Wilken Global Wall at the Small Veblen Ordinal `SVO = smallVeblenOrdinal`:**
`fixedOps.nu [SVO] (muBase 1 SVO) = SVO ^ (SVO ^ ω)` and
`(trackingPair [] SVO).total = SVO ^ (SVO ^ ω) + SVO ^ ω + SVO * ω + 1`. -/
theorem smallVeblenOrdinal_repaired_global_wall_exact :
    let a := smallVeblenOrdinal
    fixedOps.nu [a] (muBase 1 a) = a ^ (a ^ (ω : O)) ∧
    (trackingPair [] a).total = a ^ (a ^ (ω : O)) + a ^ (ω : O) + a * ω + 1 := by
  intro a
  have hEq : relSVO 1 = a := relSVO_base_one_eq
  have hSpec := relSVO_spec (.inl rfl)
  have E : IsEps a := hEq ▸ hSpec.1
  have H : a ≤ towerID 1 := by
    have h := hSpec.2.2.1.trans hSpec.2.2.2.1
    rw [hEq, relTowerID_one_eq] at h
    exact h.le
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have ap : 0 < a := (one_lt_of_eps E).pos
  have hMu1 : muBase 1 a = (ω : O) ^ (a ^ (ω : O)) := by
    have h := (muBase_relSVO (.inl rfl)).1
    rwa [hEq] at h
  have hMu2 : muBase 1 a = a ^ (a ^ (ω : O)) := by
    have h := (muBase_relSVO (.inl rfl)).2
    rwa [hEq] at h
  have hP : IsAddPrincipal (muBase 1 a) := by
    rw [hMu1]; exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have hM1 : 1 < muBase 1 a := by
    rw [hMu1]
    exact (Ordinal.opow_zero (ω : O)).symm.trans_lt
      ((Ordinal.isNormal_opow one_lt_omega0).strictMono (Ordinal.opow_pos _ ap))
  have habs_exp : (1 : O) + a ^ (ω : O) = a ^ (ω : O) := by
    have hPω := isPrincipal_opow_of_eps (β := (ω : O)) E
    have h1_lt : (1 : O) < a ^ (ω : O) := by
      calc (1 : O) < a := one_lt_of_eps E
        _ = a ^ (1 : O) := (Ordinal.opow_one a).symm
        _ ≤ a ^ (ω : O) := Ordinal.opow_le_opow_right ap one_lt_omega0.le
    exact isPrincipal_add_iff_add_left_eq_self.1 hPω.1 1 h1_lt
  have habs_mul : a * a ^ (a ^ (ω : O)) = a ^ (a ^ (ω : O)) := by
    calc a * a ^ (a ^ (ω : O))
        = a ^ (1 : O) * a ^ (a ^ (ω : O)) := by rw [Ordinal.opow_one]
      _ = a ^ ((1 : O) + a ^ (ω : O)) := (Ordinal.opow_add a 1 _).symm
      _ = a ^ (a ^ (ω : O)) := by rw [habs_exp]
  have hnu : fixedOps.nu [a] (muBase 1 a) = a ^ (a ^ (ω : O)) := by
    rw [repaired_nu_at_principal_muBase E H hP hM1, hMu2, habs_mul]
  have hkap : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  refine ⟨hnu, ?_⟩
  rw [global_epsilon_wall_formula E ai hM1, hkap, hnu, smallVeblenOrdinal_repaired_lambda_pair]
  simp only [Pair.total]
  have ha_lt : a < a ^ (a ^ (ω : O)) := by
    calc a = a ^ (1 : O) := (Ordinal.opow_one a).symm
      _ < a ^ (a ^ (ω : O)) :=
        (Ordinal.isNormal_opow (one_lt_of_eps E)).strictMono
          ((one_lt_of_eps E).trans_le
            (by
              calc a = a ^ (1 : O) := (Ordinal.opow_one a).symm
                _ ≤ a ^ (ω : O) := Ordinal.opow_le_opow_right ap one_lt_omega0.le))
  have habs_add : a + a ^ (a ^ (ω : O)) = a ^ (a ^ (ω : O)) :=
    isPrincipal_add_iff_add_left_eq_self.1 (hMu2 ▸ hP.1) a ha_lt
  calc a + (a ^ (a ^ (ω : O)) + (a ^ (ω : O) + (a * ω + 1)))
      = (a + a ^ (a ^ (ω : O))) + a ^ (ω : O) + a * ω + 1 := by simp only [add_assoc]
    _ = a ^ (a ^ (ω : O)) + a ^ (ω : O) + a * ω + 1 := by rw [habs_add]

/-! ### Section 4: Unconditional Native Wall Lower Bounds & Strict/Terminal Dichotomies -/

private theorem relativeWallIndex_mul_nat {a : O} (E : IsEps a) (m : ℕ) :
    relativeWallIndex a (a * (m : O)) = a * (m : O) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact relativeWall_lt_base E (one_lt_of_eps E).pos
  | succ m ih =>
    have hlt : a * (m : O) < nextEps a :=
      (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a)
        ((Ordinal.natCast_lt_omega0 m).trans ((omega_lt_of_eps E).trans (lt_nextEps a)))
    rw [Nat.cast_succ, mul_add_one, relativeWall_add_base E hlt, ih]

private theorem relativeWallIndex_opow_succ {a : O} (E : IsEps a) (k : ℕ) :
    relativeWallIndex a (a ^ ((k + 2 : ℕ) : O)) =
      a ^ ((k + 2 : ℕ) : O) + a * ((k + 1 : ℕ) : O) := by
  have hpow : a ^ ((k + 2 : ℕ) : O) = a * (ω : O) ^ (a * ((k + 1 : ℕ) : O)) := by
    have hexp : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by
      have : 1 + (k + 1) = k + 2 := by omega
      exact_mod_cast this
    have hpow2 : a ^ ((k + 1 : ℕ) : O) = (ω : O) ^ (a * ((k + 1 : ℕ) : O)) := by
      conv_lhs => rw [← E]
      rw [← Ordinal.opow_mul]
    rw [← hexp, Ordinal.opow_add, Ordinal.opow_one, hpow2]
  have hlt : a * (ω : O) ^ (a * ((k + 1 : ℕ) : O)) < nextEps a := by
    rw [← hpow]
    exact opow_lt_nextEps_of_lt E ((Ordinal.natCast_lt_omega0 (k + 2)).trans (omega_lt_of_eps E))
  rw [hpow, relativeWall_principal_grid E hlt, relativeWallIndex_mul_nat E (k + 1)]

/-- **Unconditional Finite-Arity Veblen Wall Lower Bound & Strict-`μ` Dichotomy (`∀ k : ℕ`):**
at every `a = svoStep (k + 1)` (`k = 0` is `Γ₀`, `k = 1` is Ackermann `φ(1,0,0,0)`):
- `(trackingPair [] a).total ≤ lhVal a` unconditionally,
- if `muBase 1 a < muVal R a`, then `(trackingPair [] a).total < lhVal a` strictly. -/
theorem svoStep_succ_repaired_wall_le_native {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    let a := svoStep (k + 1)
    (trackingPair [] a).total ≤ lhVal a ∧
    (muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a) := by
  intro a
  have hEq : relSvoStep 1 (k + 1) = a := relSvoStep_base_one_eq (k + 1)
  have hSpec := relSvoStep_spec (.inl rfl) (k + 1)
  have hE : IsEps a := hEq ▸ hSpec.1
  have hH : a < towerID 1 := by
    have h := hSpec.2.2.2.1
    rw [hEq, relTowerID_one_eq] at h
    exact h
  obtain ⟨_, haA, hK, _, hMuLe, _, hNu, _⟩ := below_BHO_epsilon_bridge hR hH hE
  obtain ⟨a1, ai⟩ := admissible_epsilon hE
  let η : O := a ^ ((k + 1 : ℕ) : O)
  let q : O := (ω : O) ^ (η + 1)
  have hW : muBase 1 a = q := by
    have h := (muBase_relSvoStep_succ (.inl rfl) k).1
    rwa [hEq] at h
  have hQLe : q ≤ muVal R a := hW.symm.trans_le hMuLe
  have hk1_pos : (0 : O) < ((k + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos k
  have hη_eq : η = (ω : O) ^ (a * ((k + 1 : ℕ) : O)) := by
    change a ^ ((k + 1 : ℕ) : O) = _
    conv_lhs => rw [← hE]
    rw [← Ordinal.opow_mul]
  have hLim : IsSuccLimit η := by
    rw [hη_eq]
    exact isSuccLimit_omega0_opow (mul_pos a1.pos hk1_pos)
  have hNt : (ω : O) ^ η < muVal R a :=
    ((Ordinal.isNormal_opow one_lt_omega0).strictMono (lt_add_one η)).trans_le hQLe
  have haη : a * η = a ^ ((k + 2 : ℕ) : O) := by
    have hexp : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by
      have : 1 + (k + 1) = k + 2 := by omega
      exact_mod_cast this
    calc a * η = a ^ (1 : O) * a ^ ((k + 1 : ℕ) : O) := by rw [Ordinal.opow_one]
      _ = a ^ ((1 : O) + ((k + 1 : ℕ) : O)) := (Ordinal.opow_add a 1 _).symm
      _ = a ^ ((k + 2 : ℕ) : O) := by rw [hexp]
  have hRW : relativeWallIndex a (a * η) = a ^ ((k + 2 : ℕ) : O) + a * ((k + 1 : ℕ) : O) := by
    rw [haη]; exact relativeWallIndex_opow_succ hE k
  have hS : ∃ j, relativeWallIndex a (a * η) = a * (j + 1) := by
    refine ⟨a ^ ((k + 1 : ℕ) : O) + (k : O), ?_⟩
    rw [hRW, ← haη]
    change a * a ^ ((k + 1 : ℕ) : O) + a * ((k + 1 : ℕ) : O) =
      a * (a ^ ((k + 1 : ℕ) : O) + (k : O) + 1)
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
  have hPc := (nonterminal_limit_cap_exact hR haA hE hLim hNt).1 hS
  have hPW := powerWidthIdx_mul hR haA hE hNt
  rw [hK, ← powerCap, hPc, hRW] at hPW
  have hWallEq : (trackingPair [] a).total =
      nuVal R a q + (a ^ ((k + 2 : ℕ) : O) + a * ((k + 1 : ℕ) : O)) := by
    have hG := svoStep_succ_repaired_global_wall_exact k
    have hNuEq : nuVal R a q = fixedOps.nu [a] (muBase 1 a) := by
      rw [← hW]; exact hNu (muBase 1 a) le_rfl
    rw [hG.2, hNuEq, hG.1, add_assoc]
  have hStrictOf : q < muVal R a → (trackingPair [] a).total < lhVal a := by
    intro hQLt
    have hWidth := successor_power_exact_width_nonterminal hR haA hE hQLt
    rw [← hPW, hK] at hWidth
    have hStepLt : nuVal R a q + (a ^ ((k + 2 : ℕ) : O) + a * ((k + 1 : ℕ) : O)) <
        nuVal R a (q + 1) := by
      rw [← nuWidth_endpoint hR haA hE hQLt, hWidth]
      exact (add_lt_add_iff_left _).2 (lt_add_of_pos_right _ a1.pos)
    have hMono : nuVal R a (q + 1) ≤ nuVal R a (muVal R a) :=
      (nuVal_le_nuVal_iff hR a1 haA ai (Order.add_one_le_of_lt hQLt) le_rfl).2
        (Order.add_one_le_of_lt hQLt)
    have hLeLh : nuVal R a (muVal R a) ≤ lhVal a :=
      (nuVal_mem_nuSet hR a1 haA ai (le_rfl : muVal R a ≤ muVal R a)).1.2
    rw [hWallEq]
    exact hStepLt.trans_le (hMono.trans hLeLh)
  refine ⟨?_, fun hLt => hStrictOf (hW ▸ hLt)⟩
  rcases hQLe.lt_or_eq with hQLt | hQEq
  · exact (hStrictOf hQLt).le
  · obtain ⟨r, _, hRes⟩ := successor_power_terminal_residue hR haA hE hQEq
    rw [← hPW] at hRes
    rw [hWallEq, hRes]
    exact le_self_add

/-- **Unconditional `Γ₀` Bridge Corollary (matching `RnSharpGammaZero`'s `G₀` bound):**
`Γ₀ ^ 2 * (ω + 1) + Γ₀ = (trackingPair [] Γ₀).total ≤ lhVal Γ₀` and
`(trackingPair [] Γ₀).total ≤ RnSharpGammaZero.g0Value`, with strict `< lhVal Γ₀`
whenever `muBase 1 Γ₀ < muVal R Γ₀`. -/
theorem gamma0_repaired_wall_le_native {R : Rows} (hR : presents (· ≤ 2) false R) :
    (Γ₀ : O) ^ (2 : O) * (ω + 1) + Γ₀ = (trackingPair [] Γ₀).total ∧
    (trackingPair [] Γ₀).total ≤ lhVal Γ₀ ∧
    (trackingPair [] Γ₀).total ≤ RnGammaZero.g0Value ∧
    (muBase 1 Γ₀ < muVal R Γ₀ → (trackingPair [] Γ₀).total < lhVal Γ₀) := by
  have hG : svoStep 1 = Γ₀ := by
    rw [← relSvoStep_base_one_eq 1, WilkenBridgeRelativeSvoAndLvo.relSvoStep_one_eq_relGammaZero,
      WilkenBridgeRelativeGammaZero.relGammaZero_one_eq_gamma0]
  have hW := gamma0_repaired_global_wall_exact.2
  have hL := svoStep_succ_repaired_wall_le_native hR 0
  rw [hG] at hL
  refine ⟨hW.symm, hL.1, ?_, hL.2⟩
  rw [hW]
  exact RnSharpGammaZero.g0_exact_wilken_lower_bound

private theorem relativeWallIndex_svo_omega {a : O} (E : IsEps a) :
    relativeWallIndex a (a ^ (ω : O)) = a ^ (ω : O) + a * ω + 1 := by
  have hω_lt : (ω : O) < a := omega_lt_of_eps E
  have h1 : a * ω = a * (ω : O) ^ (1 : O) := by rw [Ordinal.opow_one]
  have h1_lt : a * (ω : O) ^ (1 : O) < nextEps a := by
    rw [← h1]
    exact (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (hω_lt.trans (lt_nextEps a))
  have hRW_aω : relativeWallIndex a (a * ω) = a * ω + 1 := by
    rw [h1, relativeWall_principal_grid E h1_lt, relativeWall_lt_base E (one_lt_of_eps E)]
  have hpow : a ^ (ω : O) = a * (ω : O) ^ (a * ω) := by
    have hpow2 : a ^ (ω : O) = (ω : O) ^ (a * ω) := by
      conv_lhs => rw [← E]
      rw [← Ordinal.opow_mul]
    calc a ^ (ω : O) = a ^ ((1 : O) + ω) := by rw [Ordinal.one_add_omega0]
      _ = a * a ^ (ω : O) := by rw [Ordinal.opow_add, Ordinal.opow_one]
      _ = a * (ω : O) ^ (a * ω) := by rw [hpow2]
  have hpow_lt : a * (ω : O) ^ (a * ω) < nextEps a := by
    rw [← hpow]
    exact opow_lt_nextEps_of_lt E hω_lt
  rw [hpow, relativeWall_principal_grid E hpow_lt, hRW_aω, ← hpow, add_assoc]

/-- **Unconditional Small Veblen Ordinal (`SVO`) Wall Lower Bound & Sharp Dichotomy:**
for `a = smallVeblenOrdinal`:
- `(trackingPair [] a).total ≤ lhVal a` unconditionally,
- if `muBase 1 a < muVal R a`, then `(trackingPair [] a).total < lhVal a` strictly,
- if `muVal R a = muBase 1 a`, then `lhVal a < (trackingPair [] a).total + a` (tight `< a` sandwich). -/
theorem smallVeblenOrdinal_repaired_wall_le_native {R : Rows} (hR : presents (· ≤ 2) false R) :
    let a := smallVeblenOrdinal
    (trackingPair [] a).total ≤ lhVal a ∧
    (muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a) ∧
    (muVal R a = muBase 1 a → lhVal a < (trackingPair [] a).total + a) := by
  intro a
  have hEq : relSVO 1 = a := relSVO_base_one_eq
  have hSpec := relSVO_spec (.inl rfl)
  have hE : IsEps a := hEq ▸ hSpec.1
  have hH : a < towerID 1 := by
    have h := hSpec.2.2.1.trans hSpec.2.2.2.1
    rw [hEq, relTowerID_one_eq] at h
    exact h
  obtain ⟨_, haA, hK, _, hMuLe, _, hNu, _⟩ := below_BHO_epsilon_bridge hR hH hE
  obtain ⟨a1, ai⟩ := admissible_epsilon hE
  let η : O := a ^ (ω : O)
  let q : O := (ω : O) ^ η
  have hW : muBase 1 a = q := by
    have h := (muBase_relSVO (.inl rfl)).1
    rwa [hEq] at h
  have hQLe : q ≤ muVal R a := hW.symm.trans_le hMuLe
  have hη_eq : η = (ω : O) ^ (a * ω) := by
    change a ^ (ω : O) = _
    conv_lhs => rw [← hE]
    rw [← Ordinal.opow_mul]
  have hLim : IsSuccLimit η := by
    rw [hη_eq]
    exact isSuccLimit_omega0_opow (mul_pos a1.pos omega0_pos)
  have haη : a * η = a ^ (ω : O) := by
    calc a * η = a ^ (1 : O) * a ^ (ω : O) := by rw [Ordinal.opow_one]
      _ = a ^ ((1 : O) + ω) := (Ordinal.opow_add a 1 ω).symm
      _ = a ^ (ω : O) := by rw [Ordinal.one_add_omega0]
  have hRW : relativeWallIndex a (a * η) = a ^ (ω : O) + a * ω + 1 := by
    rw [haη]; exact relativeWallIndex_svo_omega hE
  let w : O := a ^ (ω : O) + a * ω + 1
  have hNotGrid : ¬ ∃ j, relativeWallIndex a (a * η) = a * (j + 1) := by
    rintro ⟨j, hj⟩
    rw [hRW] at hj
    have hmodL : (a ^ (ω : O) + a * ω + 1) % a = 1 := by
      have hmul : a ^ (ω : O) + a * ω = a * (a ^ (ω : O) + ω) := by
        rw [mul_add, haη]
      rw [hmul, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt a1]
    have hmodR : (a * (j + 1)) % a = 0 := Ordinal.mod_eq_zero_of_dvd (dvd_mul_right a (j + 1))
    have h10 : (1 : O) = 0 := by rw [← hmodL, hj, hmodR]
    exact one_ne_zero h10
  have hWallEq : (trackingPair [] a).total = nuVal R a q + w := by
    have hG := smallVeblenOrdinal_repaired_global_wall_exact
    have hNuEq : nuVal R a q = fixedOps.nu [a] (muBase 1 a) := by
      rw [← hW]; exact hNu (muBase 1 a) le_rfl
    rw [hG.2, hNuEq, hG.1]
    simp only [w, a, add_assoc]
  have hStrictOf : q < muVal R a → (trackingPair [] a).total < lhVal a := by
    intro hQLt
    have hPc := (nonterminal_limit_cap_exact hR haA hE hLim hQLt).2 hNotGrid
    have hPW := powerWidthIdx_mul hR haA hE hQLt
    rw [hK, ← powerCap, hPc, hRW] at hPW
    have hStepLt : nuVal R a q + w < nuVal R a (q + 1) := by
      rw [← nuWidth_endpoint hR haA hE hQLt, ← hPW]
      exact (add_lt_add_iff_left _).2 (lt_add_of_pos_right w a1.pos)
    have hMono : nuVal R a (q + 1) ≤ nuVal R a (muVal R a) :=
      (nuVal_le_nuVal_iff hR a1 haA ai (Order.add_one_le_of_lt hQLt) le_rfl).2
        (Order.add_one_le_of_lt hQLt)
    have hLeLh : nuVal R a (muVal R a) ≤ lhVal a :=
      (nuVal_mem_nuSet hR a1 haA ai (le_rfl : muVal R a ≤ muVal R a)).1.2
    rw [hWallEq]
    exact hStepLt.trans_le (hMono.trans hLeLh)
  have hTermBounds : q = muVal R a →
      (trackingPair [] a).total ≤ lhVal a ∧ lhVal a < (trackingPair [] a).total + a := by
    intro hQEq
    obtain ⟨w0, hw0, hlo, hhi⟩ := terminal_limit_root_wall hR haA hE hLim hQEq
    have hw0_eq : w0 = w := hw0.trans hRW
    rw [hw0_eq] at hlo hhi
    have hvle : nuVal R a q ≤ lhVal a :=
      (nuVal_mem_nuSet hR a1 haA ai hQEq.le).1.2
    have hLiftW : liftChart R a (nuVal R a q) w = nuVal R a q + w := by
      unfold liftChart
      have hmul : a ^ (ω : O) + a * ω = a * (a ^ (ω : O) + ω) := by
        rw [mul_add, haη]
      have hdiv : w / a = a ^ (ω : O) + ω := by
        change (a ^ (ω : O) + a * ω + 1) / a = a ^ (ω : O) + ω
        rw [hmul, Ordinal.mul_add_div _ a1.pos.ne', Ordinal.div_eq_zero_of_lt a1, add_zero]
      have hmod : w % a = 1 := by
        change (a ^ (ω : O) + a * ω + 1) % a = 1
        rw [hmul, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt a1]
      have hK1 : kappaVal R 1 = 1 := kappaVal_one hR
      rw [hK, hdiv, hmod, hK1, ← hmul, add_assoc]
    have hLiftWa : liftChart R a (nuVal R a q) (w + a) = nuVal R a q + (w + a) := by
      unfold liftChart
      have hwa : w + a = a * (a ^ (ω : O) + ω + 1) := by
        have h1a : (1 : O) + a = a :=
          isPrincipal_add_iff_add_left_eq_self.1 (principal_of_eps hE) 1 a1
        calc w + a = a ^ (ω : O) + a * ω + (1 + a) := by simp only [w, add_assoc]
          _ = a ^ (ω : O) + a * ω + a := by rw [h1a]
          _ = a * (a ^ (ω : O) + ω) + a := by rw [mul_add, haη]
          _ = a * (a ^ (ω : O) + ω + 1) := by rw [mul_add_one]
      have hdiv : (w + a) / a = a ^ (ω : O) + ω + 1 := by
        rw [hwa, Ordinal.mul_div_cancel _ a1.pos.ne']
      have hmod : (w + a) % a = 0 := by
        rw [hwa]; exact Ordinal.mod_eq_zero_of_dvd (dvd_mul_right a _)
      have hK0 : kappaVal R 0 = 0 := kappaVal_zero hR
      rw [hK, hdiv, hmod, hK0, add_zero, ← hwa]
    constructor
    · rw [hWallEq, ← hLiftW]
      exact (chart_adjunction hR haA hE hvle).2 hlo
    · rw [hWallEq, add_assoc, ← hLiftWa]
      by_contra hnot
      rw [not_lt] at hnot
      exact hhi.not_ge ((chart_adjunction hR haA hE hvle).1 hnot)
  refine ⟨?_, fun hLt => hStrictOf (hW ▸ hLt), fun hEqMu => (hTermBounds (hW.symm.trans hEqMu.symm)).2⟩
  rcases hQLe.lt_or_eq with hQLt | hQEq
  · exact (hStrictOf hQLt).le
  · exact (hTermBounds hQEq).1

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def nThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaPlus1 : ONote := ONote.oadd nOne 1 nOne
private def nPowOmega : ONote := ONote.oadd nOmega 1 ONote.zero
private def nPowOmegaEnd : ONote := ONote.oadd nOmega 1 nOmegaPlus1
private def nPowOmegaPlus1 : ONote := ONote.oadd nOmegaPlus1 1 ONote.zero
private def nPowOmegaPlus1End : ONote := ONote.oadd nOmegaPlus1 1 (ONote.oadd nOne 1 nTwo)
private def nGamma0Shadow : ONote := ONote.oadd nThree 1 (ONote.oadd nTwo 1 nOmega)
private def nGamma0ShadowEnd : ONote := ONote.oadd nThree 1 (ONote.oadd nTwo 1 nOmegaPlus1)

/-- `< ε₀` shadow of `SVO`'s local tracking tail `a ^ ω + a * ω + 1` (`a ↦ 1`):
`endpoint (ω ^ ω) = ω ^ ω + ω + 1`. -/
theorem r1_shadow_svo_limit_power :
    endpoint nPowOmega = nPowOmegaEnd ∧
      intervalCheck ⟨nPowOmega, by decide⟩ ⟨nPowOmegaEnd, by decide⟩ = true := by decide

/-- `< ε₀` shadow of `Γ₀` / `svoStep`'s successor-power `μ`-threshold `ω ^ (ω + 1)`:
`endpoint (ω ^ (ω + 1)) = ω ^ (ω + 1) + ω + 2`. -/
theorem r1_shadow_gamma0_succ_power :
    endpoint nPowOmegaPlus1 = nPowOmegaPlus1End ∧
      intervalCheck ⟨nPowOmegaPlus1, by decide⟩ ⟨nPowOmegaPlus1End, by decide⟩ = true := by decide

/-- `< ε₀` shadow of `Γ₀`'s exact wall `Γ₀ ^ 2 * (ω + 1) + Γ₀ = Γ₀ ^ 2 * ω + Γ₀ ^ 2 + Γ₀`
(`Γ₀ ↦ ω`, giving `ω ^ 3 + ω ^ 2 + ω`):
`endpoint (ω ^ 3 + ω ^ 2 + ω) = ω ^ 3 + ω ^ 2 + ω + 1`. -/
theorem r1_shadow_gamma0_wall :
    endpoint nGamma0Shadow = nGamma0ShadowEnd ∧
      intervalCheck ⟨nGamma0Shadow, by decide⟩ ⟨nGamma0ShadowEnd, by decide⟩ = true := by decide

end R1CalculatorChecks

end
end LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls

#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.svoStep_succ_lambda_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.gamma0_lambda_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.smallVeblenOrdinal_lambda_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.svoStep_succ_repaired_lambda_pair
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.gamma0_repaired_lambda_pair
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.smallVeblenOrdinal_repaired_lambda_pair
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.svoStep_succ_repaired_global_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.gamma0_repaired_global_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.svoStep_ge_two_repaired_global_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.smallVeblenOrdinal_repaired_global_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.svoStep_succ_repaired_wall_le_native
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.gamma0_repaired_wall_le_native
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.smallVeblenOrdinal_repaired_wall_le_native
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.r1_shadow_svo_limit_power
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.r1_shadow_gamma0_succ_power
#print axioms LogicUnity.CrossRepo.WilkenBridgeGamma0SvoWalls.r1_shadow_gamma0_wall
