import LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand
import LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo
import LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower
import LogicUnity.CrossRepo.WilkenBridgeFirstBandLimitWalls
import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import LogicUnity.CrossRepo.HeightChainUpperExact
import LogicUnity.CrossRepo.RelativeEdgeStopsPure
import LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus
import LogicUnity.CrossRepo.HeightStopsKappaOrbits
import LogicUnity.CrossRepo.HeightStopsNextEpsIter
import R1Calculator

/-!
# WILKEN-BRIDGE: Exact Post-Fixed-Point First Veblen Band `(b, postPhiTwo b]` Across the Pure-`R₂` Core

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

## Overview

For any epsilon ordinal `b < oneInf stdΩ` satisfying `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`
(a sharp condition satisfied by `Γ₀`, `SVO`, `LVO`, `BHO = towerID 1`, and every higher
Wilken tower landmark `towerID (n + 1)` — note that at `φ(2, 0)` itself, `arg0 = stdΩ 1 * 2`
so the next `φ(2, ·)`-fixed point is `φ(2, 1) = thetaLim stdΩ 0 (stdΩ 1 * 2 + 1)`, whereas
once `stdΩ 1 * 2 + b ≤ arg0 stdΩ b` the offset `+ b` is exact):

1. **Exact post-`b` first Veblen band collapse (`Section 1`):**
   - `postEps b η := nextEpsIter (nextEps b) η` and `postPhiTwo b := thetaLim stdΩ 0 (stdΩ 1 * 2 + b)`.
   - `postPhiTwo_spec` & `postPhiTwo_lt_towerID_succ`: `b < nextEps b < postPhiTwo b < oneInf stdΩ`,
     and whenever `b < towerID (n + 1)`, `postPhiTwo b < towerID (n + 1)`.
   - `thetaLim_postFirstBand`: `∀ η < postPhiTwo b, thetaLim stdΩ 0 (stdΩ 1 + (b + η)) = postEps b η`.
   - `postPhiTwo_isLeast_fixed_point`: `postPhiTwo b` is the exact least fixed point of
     `η ↦ postEps b η`.
   - `postFirstBand_arg_data`, `muBase_postFirstBand`, `muBase_eq_omega_in_postBand`:
     for **every** `η < postPhiTwo b` (successor and limit epsilons alike),
     `argD stdΩ (postEps b η) = stdΩ 1`, `argE stdΩ (postEps b η) = b + η`, and
     `muBase 1 (postEps b η) = ω`.
   - `zetaDeg_postFirstBand` & `lambdaOp_postFirstBand`:
     for **every** `η < postPhiTwo b` (including `η = 0`, where `IsSupPt stdΩ (stdΩ 1) b`
     holds and `zetaDeg = 0 = logend 0`),
     `zetaDeg stdΩ (postEps b η) = logend η` and
     `lambdaOp stdΩ (baseΩ (postEps b η)) (postEps b η) = postEps b η + logend η`.
   - `postPhiTwo_arg_data`, `muBase_postPhiTwo`, `postPhiTwo_isLeast_muBase_gt_omega`:
     at `postPhiTwo b`, `argD = stdΩ 1 * 2`, `argE = b`, `muBase 1 (postPhiTwo b) = ω ^ 2`,
     and `postPhiTwo b` is the exact least epsilon `a ∈ (b, oneInf stdΩ)` with `ω < muBase 1 a`.

2. **Landmark instantiations & unconditional pure-`R₂` native bridge (`Section 2`):**
   - Instantiates `b = Γ₀` (`relGammaZero 1`), `SVO` (`relSVO 1`), `LVO` (`relLVO 1`),
     and `towerID (n + 1)` for all `n : ℕ`.
   - Below `BHO = towerID 1`: combines with `below_BHO_epsilon_bridge` for full native /
     repaired-Wilken closure on `(b, postPhiTwo b]` for `b = Γ₀, SVO, LVO`.
   - Strictly above `BHO = towerID 1`: at the first limit epsilon
     `e_ω := postEps (towerID 1) ω = nextEpsIter (nextEps (towerID 1)) ω`, proves
     unconditionally `towerID 1 < e_ω < postPhiTwo (towerID 1) < towerID 2 = nativeChainIndex 2 < A`,
     `kappaVal R e_ω = e_ω`, `Min1 (R 1) e_ω`, `OpenWall R e_ω`, `Stops R e_ω`,
     `muBase 1 e_ω = ω ≤ muVal R e_ω`, `zetaDeg stdΩ e_ω = 1`, and
     `lambdaOp stdΩ (baseΩ e_ω) e_ω = e_ω + 1` (while `muVal R e_ω ≤ ω` and exact native
     `lhVal e_ω` above `BHO` remain open).

3. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 3`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight (towerID nativeChainIndex towerID_eq_thetaSup towerID_lt_W
  nativeChainIndex_lt_A)
open HeightRichWilkenMuTowerExact (arg0_lt_nest_of_lt_towerID)
open HeightTowerLocChains (isEps_thetaSup thetaSup_eq_thetaLim_nest nest_lt_thetaLimSup)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightStopsNextEpsIter (nextEpsIter nextEpsIter_zero nextEpsIter_add_one
  nextEpsIter_limit nextEpsIter_strictMono nextEpsIter_isEps nextEpsIter_nat_eq_iterate)
open HeightStopsExactKappaAlpha1Plus (kappaVal_eq_self_iff_eps_walls_lt)
open HeightStopsKappaOrbits (nextEps_lt_A epsFixKappa_iSup_of_lt_A)
open HeightCoreThetaDichotomy (min1_iff_openWall stops_of_min1_of_isSuccLimit)
open RnKappaIndex (Min1)
open RnTopPointUnconditional (OpenWall)
open RoadmapHeight (Stops)
open RnKappaRecursion (kappaVal lhVal kappaVal_lt_coreBound lhVal_strictMono)
open RnCarlsonRow2Recurrence (muVal nuVal omega0_le_muVal)
open Wilken2021W22Witness (theta0_argD theta0_data low_theta_eq_opow)
open Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps)
open WilkenBridgeRelativeGammaZero (relGammaZero relGammaZero_spec)
open WilkenBridgeRelativeSvoAndLvo (relSVO relSVO_spec relLVO relLVO_spec
  opow_Omega1_lt_thetaLimSup_of_ladder opow_Omega1_lt_nest21_of_ladder)
open WilkenBridgeBHODonorFanTower (below_BHO_epsilon_bridge)
open HeightRelBaseWilkenMuTower (relTowerID_one_eq_towerID)

noncomputable section
set_option maxHeartbeats 2000000

/-! ### Section 1: General Post-Fixed-Point First Veblen Band `(b, postPhiTwo b]` -/

section GeneralPostBand

/-- Post-`b` epsilon enumeration starting at `nextEps b`:
`postEps b 0 = nextEps b`, `postEps b (η + 1) = nextEps (postEps b η)`,
and `postEps b η = ⨆ γ < η, postEps b γ` at limits. -/
def postEps (b η : O) : O :=
  nextEpsIter (nextEps b) η

/-- The post-`b` first Veblen fixed point `thetaLim stdΩ 0 (stdΩ 1 * 2 + b)`. -/
def postPhiTwo (b : O) : O :=
  thetaLim stdΩ 0 (stdΩ 1 * 2 + b)

@[simp]
theorem postEps_zero (b : O) : postEps b 0 = nextEps b :=
  nextEpsIter_zero (nextEps b)

theorem postEps_add_one (b η : O) : postEps b (η + 1) = nextEps (postEps b η) :=
  nextEpsIter_add_one (nextEps b) η

theorem postEps_limit (b : O) {η : O} (hη : IsSuccLimit η) :
    postEps b η = ⨆ γ : Set.Iio η, postEps b γ.1 :=
  nextEpsIter_limit (nextEps b) hη

theorem postEps_strictMono (b : O) : StrictMono (postEps b) :=
  nextEpsIter_strictMono (nextEps b)

theorem postEps_isEps (b η : O) : IsEps (postEps b η) :=
  nextEpsIter_isEps (nextEps_isEps b) η

theorem lt_postEps (b η : O) : b < postEps b η := by
  have h0 : nextEps b ≤ postEps b η := by
    rw [← postEps_zero b]
    exact (postEps_strictMono b).monotone zero_le
  exact (lt_nextEps b).trans_le h0

theorem postEps_nat (b : O) (k : ℕ) : postEps b (k : O) = nextEps^[k + 1] b := by
  unfold postEps
  rw [nextEpsIter_nat_eq_iterate, Function.iterate_succ_apply]

/-- Every epsilon ordinal strictly above `b` is of the form `postEps b η`. -/
theorem exists_postEps_eq_of_eps_gt {b α : O} (hbα : b < α) (hα : IsEps α) :
    ∃ η : O, postEps b η = α := by
  let S : Set O := {η : O | α ≤ postEps b η}
  have hSne : S.Nonempty := ⟨α, (postEps_strictMono b).le_apply⟩
  obtain ⟨η, hηge, hηmin⟩ := WellFounded.has_min Ordinal.lt_wf S hSne
  refine ⟨η, le_antisymm ?_ hηge⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨γ, rfl⟩ | hlim
  · rw [postEps_zero]
    exact nextEps_le_of_lt_eps hbα hα
  · rw [Order.succ_eq_add_one, postEps_add_one]
    have hlt : postEps b γ < α := lt_of_not_ge fun hge => hηmin γ hge (Order.lt_succ γ)
    exact nextEps_le_of_lt_eps hlt hα
  · rw [postEps_limit b hlim]
    exact Ordinal.iSup_le fun γ => (lt_of_not_ge fun hge => hηmin γ.1 hge γ.2).le

private theorem omega1_term_std : TLim stdΩ 1 (stdΩ 1) := by
  rw [← thetaLim_zero stdLadder 1]
  exact .high le_rfl (stdLadder.pos 3) (.lowΩ (stdLadder.pos 1))

private theorem omega1_mul_two_term_std : TLim stdΩ 1 (stdΩ 1 * 2) := by
  rw [Ordinal.mul_two]
  exact TLim.add omega1_term_std omega1_term_std

private theorem band_dom_std {x : O} (hx : x < stdΩ 1) :
    stdΩ 1 + x < thetaLimSup stdΩ 1 :=
  dom_add stdLadder omega1_term_std hx
    (stdLadder.principal 2 (stdLadder.lt_succ 1) (hx.trans (stdLadder.lt_succ 1)))

private theorem band2_dom_std {x : O} (hx : x < stdΩ 1) :
    stdΩ 1 * 2 + x < thetaLimSup stdΩ 1 := by
  have h2 : stdΩ 1 * 2 < stdΩ 2 := by
    rw [Ordinal.mul_two]
    exact stdLadder.principal 2 (stdLadder.lt_succ 1) (stdLadder.lt_succ 1)
  exact dom_add stdLadder omega1_mul_two_term_std hx
    (stdLadder.principal 2 h2 (hx.trans (stdLadder.lt_succ 1)))

private theorem starLim_omega1_add_le {x : O} (hx : x < stdΩ 1) :
    starLim stdΩ 0 (stdΩ 1 + x) ≤ x := by
  have h := starLim_add_low stdLadder omega1_term_std hx
  rwa [starLim_Omega1 stdLadder, max_eq_right zero_le] at h

private theorem starLim_omega1_mul_two_add_le {x : O} (hx : x < stdΩ 1) :
    starLim stdΩ 0 (stdΩ 1 * 2 + x) ≤ x := by
  have h := starLim_add_low stdLadder omega1_mul_two_term_std hx
  have h2 : starLim stdΩ 0 (stdΩ 1 * 2) = 0 := by
    rw [Ordinal.mul_two]
    have hle := starLim_add_le (m := 0) stdLadder omega1_term_std omega1_term_std
    rw [starLim_Omega1 stdLadder, max_self] at hle
    exact le_antisymm hle zero_le
  rwa [h2, max_eq_right zero_le] at h

private theorem b_eq_thetaLim_arg0 {b : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ) :
    thetaLim stdΩ 0 (arg0 stdΩ b) = b ∧ arg0 stdΩ b < thetaLimSup stdΩ 1 := by
  have hb1 : (1 : O) < b := one_lt_of_eps hbE
  have hbi : b < infOp 1 := by rwa [infOp_one]
  have θ0 := evalTheta (.inl rfl : IsE1 (1 : O)) (epsP₁₉ hbE) hb1.le hbi
  rw [baseΩ_one] at θ0
  exact ⟨(θ0.spec stdLadder).2.2, (θ0.spec stdLadder).1⟩

private theorem thetaLim_omega1_add_lt_base {b r : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hr : r < b) :
    thetaLim stdΩ 0 (stdΩ 1 + r) < b := by
  have hbΩ : b < stdΩ 1 := hbW.trans (oneInf_lt stdLadder)
  have hrΩ : r < stdΩ 1 := hr.trans hbΩ
  have hdom : stdΩ 1 + r < thetaLimSup stdΩ 1 := band_dom_std hrΩ
  obtain ⟨hbeq, hbdom⟩ := b_eq_thetaLim_arg0 hbE hbW
  rw [← hbeq]
  refine (thetaLim_lt_thetaLim_iff stdLadder hdom hbdom).2 (.inl ⟨?_, ?_⟩)
  · have h1 : stdΩ 1 + r < stdΩ 1 * 2 := by
      rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 hrΩ
    exact h1.trans_le (le_self_add.trans hbArg)
  · rw [hbeq]
    exact (starLim_omega1_add_le hrΩ).trans_lt hr

private theorem thetaLim_omega1_mul_two_add_lt_base {b r : O} (hbE : IsEps b)
    (hbW : b < oneInf stdΩ) (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hr : r < b) :
    thetaLim stdΩ 0 (stdΩ 1 * 2 + r) < b := by
  have hbΩ : b < stdΩ 1 := hbW.trans (oneInf_lt stdLadder)
  have hrΩ : r < stdΩ 1 := hr.trans hbΩ
  have hdom : stdΩ 1 * 2 + r < thetaLimSup stdΩ 1 := band2_dom_std hrΩ
  obtain ⟨hbeq, hbdom⟩ := b_eq_thetaLim_arg0 hbE hbW
  rw [← hbeq]
  refine (thetaLim_lt_thetaLim_iff stdLadder hdom hbdom).2 (.inl ⟨?_, ?_⟩)
  · exact ((add_lt_add_iff_left _).2 hr).trans_le hbArg
  · rw [hbeq]
    exact (starLim_omega1_mul_two_add_le hrΩ).trans_lt hr

/-- Basic placement of `postPhiTwo b := thetaLim stdΩ 0 (stdΩ 1 * 2 + b)`. -/
theorem postPhiTwo_spec {b : O} (hbW : b < oneInf stdΩ) :
    IsEps (postPhiTwo b) ∧
    b < postPhiTwo b ∧
    nextEps b < postPhiTwo b ∧
    postPhiTwo b < oneInf stdΩ := by
  have hbΩ : b < stdΩ 1 := hbW.trans (oneInf_lt stdLadder)
  have hdom : stdΩ 1 * 2 + b < thetaLimSup stdΩ 1 := band2_dom_std hbΩ
  have heps : IsEps (postPhiTwo b) := by
    have hge : stdΩ 1 ≤ stdΩ 1 * 2 + b := by
      calc stdΩ 1 = stdΩ 1 * 1 := (mul_one _).symm
        _ ≤ stdΩ 1 * 2 := mul_le_mul_right (by norm_num) _
        _ ≤ stdΩ 1 * 2 + b := le_self_add
    exact ((thetaLim_epsilon_iff stdLadder hdom).2 hge).1
  have hlt_b : b < postPhiTwo b :=
    lt_thetaLim_add stdLadder (dvd_mul_right (stdΩ 1) 2) hbΩ hdom
  have hlt_ne : nextEps b < postPhiTwo b := by
    have hle : nextEps b ≤ postPhiTwo b := nextEps_le_of_lt_eps hlt_b heps
    refine lt_of_le_of_ne hle fun heq => ?_
    have hdom1 : stdΩ 1 + b < thetaLimSup stdΩ 1 := band_dom_std hbΩ
    have hge1 : nextEps b ≤ thetaLim stdΩ 0 (stdΩ 1 + b) :=
      nextEps_le_of_lt_eps (lt_thetaLim_add stdLadder (dvd_refl (stdΩ 1)) hbΩ hdom1)
        ((thetaLim_epsilon_iff stdLadder hdom1).2 le_self_add).1
    have hlt12 : thetaLim stdΩ 0 (stdΩ 1 + b) < postPhiTwo b := by
      refine (thetaLim_lt_thetaLim_iff stdLadder hdom1 hdom).2 (.inl ⟨?_, ?_⟩)
      · have h1 : stdΩ 1 + b < stdΩ 1 * 2 := by
          rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 hbΩ
        exact h1.trans_le le_self_add
      · exact (starLim_omega1_add_le hbΩ).trans_lt hlt_b
    exact (hge1.trans_lt hlt12).ne heq
  have hW : postPhiTwo b < oneInf stdΩ := by
    have hω1_0 : TLim stdΩ 0 (stdΩ 1) := by
      rw [← thetaLim_zero stdLadder 1]
      exact .high (by decide) (stdLadder.pos 3) (.lowΩ (stdLadder.pos 0))
    have hω1_2 : TLim stdΩ 0 (stdΩ 1 * 2) := by
      rw [Ordinal.mul_two]; exact .add hω1_0 hω1_0
    have hbT : TLim stdΩ 0 b := (TLim_zero_iff_lt_oneInf stdLadder hbΩ).2 hbW
    exact (theta0_data stdLadder hdom (.add hω1_2 hbT)).2
  exact ⟨heps, hlt_b, hlt_ne, hW⟩

private theorem omega0_lt_stdΩ1_aux : (ω : O) < stdΩ 1 := by
  have h1 : (1 : O) < stdΩ 1 := stdLadder.one_lt 0
  have hlt := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
  rw [Ordinal.opow_one, Wilken2021W22Witness.omega_hi_eps stdLadder 0] at hlt
  exact hlt

private theorem omega1_mul_three_lt_nest_one (n : ℕ) : stdΩ 1 * 3 < nest stdΩ (n + 2) 1 := by
  have h3_lt_sq : stdΩ 1 * 3 < stdΩ 1 * stdΩ 1 :=
    (Ordinal.isNormal_mul_right (stdLadder.pos 1)).strictMono
      ((natCast_lt_omega0 3).trans omega0_lt_stdΩ1_aux)
  have hsq_le_opow : stdΩ 1 * stdΩ 1 ≤ stdΩ 1 ^ stdΩ 1 := by
    have h2 : stdΩ 1 * stdΩ 1 = stdΩ 1 ^ (2 : O) := by
      rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
    rw [h2]
    exact Ordinal.opow_le_opow_right (stdLadder.pos 1)
      ((natCast_lt_omega0 2).trans omega0_lt_stdΩ1_aux).le
  have hlt21 : stdΩ 1 * 3 < nest stdΩ 2 1 :=
    (h3_lt_sq.trans_le hsq_le_opow).trans (opow_Omega1_lt_nest21_of_ladder stdLadder)
  cases n with
  | zero => exact hlt21
  | succ m =>
    have hlt_tid : towerID 1 < towerID (m + 2) := by
      rw [← HeightChainUpper.index 1, ← HeightChainUpper.index (m + 2)]
      exact AnswerCoreChainFixed.nativeChainIndex_strictMono (by omega)
    have harg1 : arg0 stdΩ (towerID 1) = nest stdΩ 2 1 := by
      rw [towerID_eq_thetaSup, thetaSup_eq_thetaLim_nest 1]
      exact arg0_thetaLim stdLadder (nest_lt_thetaLimSup (by omega))
    have h21_lt : nest stdΩ 2 1 < nest stdΩ (m + 3) 1 := by
      rw [← harg1]
      exact arg0_lt_nest_of_lt_towerID (by rw [towerID_eq_thetaSup]; exact isEps_thetaSup 1) hlt_tid
    exact hlt21.trans h21_lt

/-- Whenever `b < towerID (n + 1)`, `postPhiTwo b` also stays strictly below `towerID (n + 1)`.
In particular, `b < BHO → postPhiTwo b < BHO`, and `postPhiTwo (towerID (n + 1)) < towerID (n + 2)`. -/
theorem postPhiTwo_lt_towerID_succ {b : O} {n : ℕ} (hb : b < towerID (n + 1)) :
    postPhiTwo b < towerID (n + 1) := by
  have hbW : b < oneInf stdΩ := hb.trans (towerID_lt_W (n + 1))
  have hbΩ : b < stdΩ 1 := hbW.trans (oneInf_lt stdLadder)
  have hdom : stdΩ 1 * 2 + b < thetaLimSup stdΩ 1 := band2_dom_std hbΩ
  have ht_eq : towerID (n + 1) = thetaLim stdΩ 0 (nest stdΩ (n + 2) 1) := by
    rw [towerID_eq_thetaSup, thetaSup_eq_thetaLim_nest (n + 1)]
  have hndom : nest stdΩ (n + 2) 1 < thetaLimSup stdΩ 1 := nest_lt_thetaLimSup (by omega)
  rw [ht_eq]
  refine (thetaLim_lt_thetaLim_iff stdLadder hdom hndom).2 (.inl ⟨?_, ?_⟩)
  · have h3 : stdΩ 1 * 2 + b < stdΩ 1 * 3 := by
      have h3eq : (3 : O) = 2 + 1 := by norm_num
      rw [h3eq, mul_add_one]
      exact (add_lt_add_iff_left _).2 hbΩ
    exact h3.trans (omega1_mul_three_lt_nest_one n)
  · rw [← ht_eq]
    exact (starLim_omega1_mul_two_add_le hbΩ).trans_lt hb

/-- For every `η < postPhiTwo b`, `thetaLim stdΩ 0 (stdΩ 1 + (b + η)) < postPhiTwo b`. -/
theorem thetaLim_postBand_lt_postPhiTwo {b η : O} (hbW : b < oneInf stdΩ)
    (hη : η < postPhiTwo b) :
    thetaLim stdΩ 0 (stdΩ 1 + (b + η)) < postPhiTwo b := by
  obtain ⟨hφE, hbφ, _, hφW⟩ := postPhiTwo_spec hbW
  have hbη_lt_φ : b + η < postPhiTwo b := principal_of_eps hφE hbφ hη
  have hbηΩ : b + η < stdΩ 1 := (hbη_lt_φ.trans hφW).trans (oneInf_lt stdLadder)
  have hbΩ : b < stdΩ 1 := hbW.trans (oneInf_lt stdLadder)
  have hdom1 : stdΩ 1 + (b + η) < thetaLimSup stdΩ 1 := band_dom_std hbηΩ
  have hdom2 : stdΩ 1 * 2 + b < thetaLimSup stdΩ 1 := band2_dom_std hbΩ
  refine (thetaLim_lt_thetaLim_iff stdLadder hdom1 hdom2).2 (.inl ⟨?_, ?_⟩)
  · have h1 : stdΩ 1 + (b + η) < stdΩ 1 * 2 := by
      rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 hbηΩ
    exact h1.trans_le le_self_add
  · exact (starLim_omega1_add_le hbηΩ).trans_lt hbη_lt_φ

/-- **Core post-`b` first-band collapse (under no-fixed-point hypothesis below `η`):** -/
private theorem thetaLim_postFirstBand_of_no_fixed {b : O} (hbE : IsEps b)
    (hbW : b < oneInf stdΩ) (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) :
    ∀ η < postPhiTwo b, (∀ γ ≤ η, γ < postEps b γ) →
      thetaLim stdΩ 0 (stdΩ 1 + (b + η)) = postEps b η := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη hnf
    let e := postEps b η
    obtain ⟨hφE, hbφ, _, hφW⟩ := postPhiTwo_spec hbW
    have hbη_lt_φ : b + η < postPhiTwo b := principal_of_eps hφE hbφ hη
    have hbηΩ : b + η < stdΩ 1 := (hbη_lt_φ.trans hφW).trans (oneInf_lt stdLadder)
    have hdom : stdΩ 1 + (b + η) < thetaLimSup stdΩ 1 := band_dom_std hbηΩ
    have hQt : IsEps (thetaLim stdΩ 0 (stdΩ 1 + (b + η))) :=
      ((thetaLim_epsilon_iff stdLadder hdom).2 le_self_add).1
    have hbQt : b < thetaLim stdΩ 0 (stdΩ 1 + (b + η)) :=
      le_self_add.trans_lt (lt_thetaLim_add stdLadder (dvd_refl (stdΩ 1)) hbηΩ hdom)
    obtain ⟨k, hK⟩ := exists_postEps_eq_of_eps_gt hbQt hQt
    have hlower : e ≤ thetaLim stdΩ 0 (stdΩ 1 + (b + η)) := by
      rw [← hK]
      refine (postEps_strictMono b).monotone ?_
      by_contra! hlt
      have hbk : b + k < b + η := (add_lt_add_iff_left b).2 hlt
      have hz := thetaLim_add_lt stdLadder (dvd_refl (stdΩ 1)) hbk hbηΩ hdom
      rw [ih k hlt (hlt.trans hη) (fun γ hγ => hnf γ (hγ.trans hlt.le)), hK] at hz
      exact lt_irrefl _ hz
    -- Upper bound via `Candidate`
    have he_lt_φ : e < postPhiTwo b :=
      hlower.trans_lt (thetaLim_postBand_lt_postPhiTwo hbW hη)
    have heΩ : e < stdΩ 1 := (he_lt_φ.trans hφW).trans (oneInf_lt stdLadder)
    have hηe : η < e := hnf η le_rfl
    have heE : IsEps e := postEps_isEps b η
    have hbe : b < e := lt_postEps b η
    have hbηe : b + η < e := principal_of_eps heE hbe hηe
    obtain ⟨n, hn, hd⟩ := lt_thetaLimSup_iff.1 hdom
    have heq : ∀ ξ ≤ stdΩ 1 + (b + η), thetaLim stdΩ 0 ξ = theta stdΩ n 0 ξ := fun ξ hξ =>
      thetaLim_eq stdLadder hn (hξ.trans_lt hd)
    have hcand : Candidate stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1 + (b + η)) e := by
      refine ⟨heΩ, ?_, ?_⟩
      · intro x hx
        induction hx with
        | lowΩ h => exact fun _ => h.trans (by rw [stdΩ_zero]; exact one_lt_of_eps heE)
        | lowβ h => exact fun _ => h
        | add _ _ ih1 ih2 =>
          exact fun hxΩ => principal_of_eps heE (ih1 (le_self_add.trans_lt hxΩ))
            (ih2 (le_add_self.trans_lt hxΩ))
        | @high k ξ hk hkn _ _ _ =>
          exact fun h => (h.not_ge ((stdLadder.strictMono.monotone (by omega)).trans
            (Omega_le_theta hkn stdLadder))).elim
        | @self ξ hξ _ hs =>
          intro _
          rw [← heq ξ hξ.le]
          by_cases hξΩ : ξ < stdΩ 1
          · rw [low_theta_eq_opow stdLadder 0 ξ hξΩ]
            have hlog : log ω (stdΩ 0) < e :=
              (log_le_self _ _).trans_lt (by rw [stdΩ_zero]; exact one_lt_of_eps heE)
            have hxe : ξ < e := hs hξΩ
            have hex : expoT (log ω (stdΩ 0)) ξ < e := by
              by_cases ht : EpsTail (ω ^ log ω (stdΩ 0)) ξ
              · rw [expoT_of_tail ht, ← Order.succ_eq_add_one]
                exact (isSuccLimit_of_eps heE).succ_lt hxe
              · rw [expoT_of_not_tail ht]
                exact principal_of_eps heE hlog hxe
            exact ((opow_lt_opow_iff_right one_lt_omega0).2 hex).trans_eq heE
          · have hrr : stdΩ 1 + (ξ - stdΩ 1) = ξ := Ordinal.add_sub_cancel_of_le (le_of_not_gt hξΩ)
            have hr_lt : ξ - stdΩ 1 < b + η := (add_lt_add_iff_left _).1 (hrr ▸ hξ)
            rw [← hrr]
            by_cases hrb : ξ - stdΩ 1 < b
            · exact (thetaLim_omega1_add_lt_base hbE hbW hbArg hrb).trans hbe
            · have hge_b : b ≤ ξ - stdΩ 1 := le_of_not_gt hrb
              have hrb_eq : b + ((ξ - stdΩ 1) - b) = ξ - stdΩ 1 :=
                Ordinal.add_sub_cancel_of_le hge_b
              have hdd : (ξ - stdΩ 1) - b < η := by
                have hlt' : b + ((ξ - stdΩ 1) - b) < b + η := by rwa [hrb_eq]
                exact (add_lt_add_iff_left b).1 hlt'
              rw [← hrb_eq, ih _ hdd (hdd.trans hη) (fun γ hγ => hnf γ (hγ.trans hdd.le))]
              exact postEps_strictMono b hdd
      · have hz : Hull stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1 + (b + η)) e
            (theta stdΩ n 1 0) :=
          Hull.high (by decide) hn (stdLadder.pos 3) (Hull.lowΩ (stdLadder.pos 0))
        rw [theta_zero hn stdLadder] at hz
        exact Hull.add hz (Hull.lowβ hbηe)
    exact le_antisymm ((heq _ le_rfl).trans_le (theta_le_of_candidate (by omega) hcand)) hlower

/-- **No fixed point of `postEps b` lies strictly below `postPhiTwo b`:** -/
theorem lt_postEps_of_lt_postPhiTwo {b η : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b) :
    η < postEps b η := by
  by_contra! hle
  let S : Set O := {δ : O | δ < postPhiTwo b ∧ postEps b δ ≤ δ}
  have hSne : S.Nonempty := ⟨η, hη, hle⟩
  obtain ⟨δ, ⟨hδφ, hδle⟩, hδmin⟩ := WellFounded.has_min Ordinal.lt_wf S hSne
  have hδfix : postEps b δ = δ := le_antisymm hδle (postEps_strictMono b).le_apply
  have hnf_below : ∀ γ < δ, γ < postEps b γ := fun γ hγ =>
    lt_of_not_ge fun hge => hδmin γ ⟨hγ.trans hδφ, hge⟩ hγ
  have hband_below : ∀ γ < δ, thetaLim stdΩ 0 (stdΩ 1 + (b + γ)) = postEps b γ :=
    fun γ hγ => thetaLim_postFirstBand_of_no_fixed hbE hbW hbArg γ (hγ.trans hδφ)
      (fun u hu => hnf_below u (hu.trans_lt hγ))
  obtain ⟨_, _, _, hφW⟩ := postPhiTwo_spec hbW
  have hδΩ : δ < stdΩ 1 := (hδφ.trans hφW).trans (oneInf_lt stdLadder)
  have hδE : IsEps δ := hδfix ▸ postEps_isEps b δ
  have hbδ : b < δ := hδfix ▸ lt_postEps b δ
  have hbΩ : b < stdΩ 1 := hbW.trans (oneInf_lt stdLadder)
  have hdom2 : stdΩ 1 * 2 + b < thetaLimSup stdΩ 1 := band2_dom_std hbΩ
  obtain ⟨n, hn, hd⟩ := lt_thetaLimSup_iff.1 hdom2
  have heq : ∀ ξ ≤ stdΩ 1 * 2 + b, thetaLim stdΩ 0 ξ = theta stdΩ n 0 ξ := fun ξ hξ =>
    thetaLim_eq stdLadder hn (hξ.trans_lt hd)
  have hΩ1_pos : 0 < stdΩ 1 := stdLadder.pos 1
  have hΩ1_P : IsPrincipal (· + ·) (stdΩ 1) := stdLadder.principal 1
  have hmul_add_mod : ∀ q r : O, r < stdΩ 1 → (stdΩ 1 * q + r) % stdΩ 1 = r := fun q r hr => by
    have hdiv : (stdΩ 1 * q + r) / stdΩ 1 = q := by
      rw [Ordinal.mul_add_div _ hΩ1_pos.ne', Ordinal.div_eq_zero_of_lt hr, add_zero]
    have heq' : stdΩ 1 * q + (stdΩ 1 * q + r) % stdΩ 1 = stdΩ 1 * q + r := by
      simpa only [hdiv] using Ordinal.div_add_mod (stdΩ 1 * q + r) (stdΩ 1)
    exact add_left_cancel heq'
  have hmod_lt : ∀ x, Hull stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1 * 2 + b) δ x →
      x % stdΩ 1 < δ := by
    intro x hx
    induction hx with
    | lowΩ h =>
      rw [Ordinal.mod_eq_of_lt (h.trans (stdLadder.lt_succ 0))]
      exact h.trans (by rw [stdΩ_zero]; exact one_lt_of_eps hδE)
    | lowβ h =>
      rw [Ordinal.mod_eq_of_lt (h.trans hδΩ)]
      exact h
    | @add a c _ _ iha ihc =>
      have ha : stdΩ 1 * (a / stdΩ 1) + a % stdΩ 1 = a := Ordinal.div_add_mod a (stdΩ 1)
      have hc : stdΩ 1 * (c / stdΩ 1) + c % stdΩ 1 = c := Ordinal.div_add_mod c (stdΩ 1)
      by_cases hcq : c / stdΩ 1 = 0
      · have hcmod : c % stdΩ 1 = c := by
          have hc' := hc; rw [hcq, mul_zero, zero_add] at hc'; exact hc'
        have hsum : a + c = stdΩ 1 * (a / stdΩ 1) + (a % stdΩ 1 + c % stdΩ 1) := by
          calc a + c = (stdΩ 1 * (a / stdΩ 1) + a % stdΩ 1) + c % stdΩ 1 := by rw [ha, hcmod]
            _ = stdΩ 1 * (a / stdΩ 1) + (a % stdΩ 1 + c % stdΩ 1) := add_assoc _ _ _
        have hr_lt : a % stdΩ 1 + c % stdΩ 1 < stdΩ 1 :=
          (principal_of_eps hδE iha ihc).trans hδΩ
        rw [hsum, hmul_add_mod _ _ hr_lt]
        exact principal_of_eps hδE iha ihc
      · have hcp : 0 < c / stdΩ 1 := pos_iff_ne_zero.2 hcq
        have habs : a % stdΩ 1 + stdΩ 1 * (c / stdΩ 1) = stdΩ 1 * (c / stdΩ 1) := by
          have h1 : (1 : O) + (c / stdΩ 1 - 1) = c / stdΩ 1 :=
            Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 hcp)
          calc a % stdΩ 1 + stdΩ 1 * (c / stdΩ 1)
              = a % stdΩ 1 + (stdΩ 1 + stdΩ 1 * (c / stdΩ 1 - 1)) := by
                rw [← mul_one_add, h1]
            _ = (a % stdΩ 1 + stdΩ 1) + stdΩ 1 * (c / stdΩ 1 - 1) := (add_assoc _ _ _).symm
            _ = stdΩ 1 + stdΩ 1 * (c / stdΩ 1 - 1) := by
                rw [hΩ1_P.add_eq_right (Ordinal.mod_lt a hΩ1_pos.ne')]
            _ = stdΩ 1 * (c / stdΩ 1) := by rw [← mul_one_add, h1]
        have hsum : a + c = stdΩ 1 * (a / stdΩ 1 + c / stdΩ 1) + c % stdΩ 1 := by
          calc a + c
              = (stdΩ 1 * (a / stdΩ 1) + a % stdΩ 1) +
                  (stdΩ 1 * (c / stdΩ 1) + c % stdΩ 1) := by rw [ha, hc]
            _ = stdΩ 1 * (a / stdΩ 1) + (a % stdΩ 1 + stdΩ 1 * (c / stdΩ 1)) +
                  c % stdΩ 1 := by simp only [add_assoc]
            _ = stdΩ 1 * (a / stdΩ 1) + stdΩ 1 * (c / stdΩ 1) + c % stdΩ 1 := by rw [habs]
            _ = stdΩ 1 * (a / stdΩ 1 + c / stdΩ 1) + c % stdΩ 1 := by rw [← mul_add]
        rw [hsum, hmul_add_mod _ _ (Ordinal.mod_lt c hΩ1_pos.ne')]
        exact ihc
    | @high k ξ hk hkn _ _ _ =>
      have hge : stdΩ 1 ≤ theta stdΩ n k ξ :=
        (stdLadder.strictMono.monotone (by omega : 1 ≤ k)).trans (Omega_le_theta hkn stdLadder)
      have hPth : IsPrincipal (· + ·) (theta stdΩ n k ξ) := theta_principal hkn stdLadder
      have hpos : 0 < theta stdΩ n k ξ := hΩ1_pos.trans_le hge
      obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hPth).resolve_left hpos.ne'
      change (ω : O) ^ e = theta stdΩ n k ξ at he
      have hΩ1eps : (ω : O) ^ stdΩ 1 = stdΩ 1 := Wilken2021W22Witness.omega_hi_eps stdLadder 0
      have hle_e : stdΩ 1 ≤ e :=
        (opow_le_opow_iff_right one_lt_omega0).1 (by rw [hΩ1eps, he]; exact hge)
      have hdvd : stdΩ 1 ∣ theta stdΩ n k ξ := by
        refine ⟨(ω : O) ^ (e - stdΩ 1), ?_⟩
        calc theta stdΩ n k ξ = (ω : O) ^ e := he.symm
          _ = (ω : O) ^ (stdΩ 1 + (e - stdΩ 1)) := by rw [Ordinal.add_sub_cancel_of_le hle_e]
          _ = (ω : O) ^ stdΩ 1 * (ω : O) ^ (e - stdΩ 1) := opow_add _ _ _
          _ = stdΩ 1 * (ω : O) ^ (e - stdΩ 1) := by rw [hΩ1eps]
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Ordinal.mul_mod]
      exact zero_lt_one.trans (one_lt_of_eps hδE)
    | @self ξ hξ _ ihξ =>
      have hltΩ1 : theta stdΩ n 0 ξ < stdΩ 1 := by
        rw [← heq ξ hξ.le]
        exact thetaLim_lt stdLadder (hξ.trans hdom2)
      rw [Ordinal.mod_eq_of_lt hltΩ1, ← heq ξ hξ.le]
      by_cases hξΩ1 : ξ < stdΩ 1
      · rw [low_theta_eq_opow stdLadder 0 ξ hξΩ1]
        have hlog : log ω (stdΩ 0) < δ :=
          (log_le_self _ _).trans_lt (by rw [stdΩ_zero]; exact one_lt_of_eps hδE)
        have hξδ : ξ < δ := by rwa [Ordinal.mod_eq_of_lt hξΩ1] at ihξ
        have hex : expoT (log ω (stdΩ 0)) ξ < δ := by
          by_cases ht : EpsTail (ω ^ log ω (stdΩ 0)) ξ
          · rw [expoT_of_tail ht, ← Order.succ_eq_add_one]
            exact (isSuccLimit_of_eps hδE).succ_lt hξδ
          · rw [expoT_of_not_tail ht]
            exact principal_of_eps hδE hlog hξδ
        exact ((opow_lt_opow_iff_right one_lt_omega0).2 hex).trans_eq hδE
      · by_cases hξΩ2 : ξ < stdΩ 1 * 2
        · have hgeΩ1 : stdΩ 1 ≤ ξ := le_of_not_gt hξΩ1
          have hsub : ξ - stdΩ 1 < stdΩ 1 := by
            rw [Ordinal.mul_two] at hξΩ2
            exact (add_lt_add_iff_left (stdΩ 1)).1
              ((Ordinal.add_sub_cancel_of_le hgeΩ1).trans_lt hξΩ2)
          have hmod_eq : ξ % stdΩ 1 = ξ - stdΩ 1 := by
            have h1 : stdΩ 1 * 1 + (ξ - stdΩ 1) = ξ := by
              rw [mul_one, Ordinal.add_sub_cancel_of_le hgeΩ1]
            calc ξ % stdΩ 1 = (stdΩ 1 * 1 + (ξ - stdΩ 1)) % stdΩ 1 := by rw [h1]
              _ = ξ - stdΩ 1 := hmul_add_mod 1 (ξ - stdΩ 1) hsub
          have hsub_lt_δ : ξ - stdΩ 1 < δ := hmod_eq ▸ ihξ
          have hrr : stdΩ 1 + (ξ - stdΩ 1) = ξ := Ordinal.add_sub_cancel_of_le hgeΩ1
          rw [← hrr]
          by_cases hrb : ξ - stdΩ 1 < b
          · exact (thetaLim_omega1_add_lt_base hbE hbW hbArg hrb).trans hbδ
          · have hge_b : b ≤ ξ - stdΩ 1 := le_of_not_gt hrb
            have hrb_eq : b + ((ξ - stdΩ 1) - b) = ξ - stdΩ 1 :=
              Ordinal.add_sub_cancel_of_le hge_b
            have hdd_lt : (ξ - stdΩ 1) - b < δ :=
              (Ordinal.sub_le_self (ξ - stdΩ 1) b).trans_lt hsub_lt_δ
            rw [← hrb_eq, hband_below _ hdd_lt]
            exact (postEps_strictMono b hdd_lt).trans_eq hδfix
        · have hgeΩ2 : stdΩ 1 * 2 ≤ ξ := le_of_not_gt hξΩ2
          have hrr : stdΩ 1 * 2 + (ξ - stdΩ 1 * 2) = ξ := Ordinal.add_sub_cancel_of_le hgeΩ2
          have hr_lt_b : ξ - stdΩ 1 * 2 < b := (add_lt_add_iff_left _).1 (hrr ▸ hξ)
          rw [← hrr]
          exact (thetaLim_omega1_mul_two_add_lt_base hbE hbW hbArg hr_lt_b).trans hbδ
  have hcand : Candidate stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1 * 2 + b) δ := by
    refine ⟨hδΩ, ?_, ?_⟩
    · intro x hx hxΩ
      have hm := hmod_lt x hx
      rwa [Ordinal.mod_eq_of_lt hxΩ] at hm
    · have hz : Hull stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1 * 2 + b) δ
          (theta stdΩ n 1 0) :=
        Hull.high (by decide) hn (stdLadder.pos 3) (Hull.lowΩ (stdLadder.pos 0))
      rw [theta_zero hn stdLadder] at hz
      have h2 : Hull stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1 * 2 + b) δ
          (stdΩ 1 + stdΩ 1) := Hull.add hz hz
      have h2' : Hull stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1 * 2 + b) δ (stdΩ 1 * 2) :=
        (Ordinal.mul_two (stdΩ 1)).symm ▸ h2
      exact Hull.add h2' (Hull.lowβ hbδ)
  have hle_φ : postPhiTwo b ≤ δ :=
    (heq (stdΩ 1 * 2 + b) le_rfl).trans_le (theta_le_of_candidate (by omega) hcand)
  exact hδφ.not_ge hle_φ

/-- **Exact Post-`b` First Veblen Band Collapse:**
for every `b < oneInf stdΩ` with `IsEps b` and `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`, and every
`η < postPhiTwo b`, `thetaLim stdΩ 0 (stdΩ 1 + (b + η)) = postEps b η`. -/
theorem thetaLim_postFirstBand {b η : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b) :
    thetaLim stdΩ 0 (stdΩ 1 + (b + η)) = postEps b η :=
  thetaLim_postFirstBand_of_no_fixed hbE hbW hbArg η hη
    (fun _ hγ => lt_postEps_of_lt_postPhiTwo hbE hbW hbArg (hγ.trans_lt hη))

/-- **`postPhiTwo b` is the exact least fixed point of `η ↦ postEps b η`.** -/
theorem postPhiTwo_isLeast_fixed_point {b : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) :
    IsLeast {η : O | postEps b η = η} (postPhiTwo b) := by
  have hφ_eps : IsEps (postPhiTwo b) := (postPhiTwo_spec hbW).1
  have hφ_lim : IsSuccLimit (postPhiTwo b) := isSuccLimit_of_eps hφ_eps
  have hfix : postEps b (postPhiTwo b) = postPhiTwo b := by
    apply le_antisymm
    · rw [postEps_limit b hφ_lim]
      refine Ordinal.iSup_le fun γ => ?_
      rw [← thetaLim_postFirstBand hbE hbW hbArg γ.2]
      exact (thetaLim_postBand_lt_postPhiTwo hbW γ.2).le
    · exact (postEps_strictMono b).le_apply
  refine ⟨hfix, fun η hη => ?_⟩
  by_contra! hlt
  exact (lt_postEps_of_lt_postPhiTwo hbE hbW hbArg hlt).ne' hη

/-- Exact Wilken collapsing argument decomposition throughout the post-`b` first Veblen band. -/
theorem postFirstBand_arg_data {b η : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b) :
    thetaLim stdΩ 0 (stdΩ 1 + (b + η)) = postEps b η ∧
    argD stdΩ (postEps b η) = stdΩ 1 ∧
    argE stdΩ (postEps b η) = b + η := by
  have hS : thetaLim stdΩ 0 (stdΩ 1 + (b + η)) = postEps b η :=
    thetaLim_postFirstBand hbE hbW hbArg hη
  obtain ⟨hφE, hbφ, _, hφW⟩ := postPhiTwo_spec hbW
  have hbηΩ : b + η < stdΩ 1 := ((principal_of_eps hφE hbφ hη).trans hφW).trans (oneInf_lt stdLadder)
  have hdom : stdΩ 1 + (b + η) < thetaLimSup stdΩ 1 := band_dom_std hbηΩ
  refine ⟨hS, ?_, ?_⟩
  · rw [← hS]
    exact theta0_argD stdLadder hdom (dvd_refl (stdΩ 1)) hbηΩ
  · rw [← hS, argE, arg0_thetaLim stdLadder hdom]
    exact (lvl_split0 stdLadder (dvd_refl (stdΩ 1)) hbηΩ).2

/-- **Exact `muBase 1 (postEps b η) = ω` across the entire post-`b` first Veblen band**
(for successor AND limit epsilons alike). -/
theorem muBase_postFirstBand {b η : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b) :
    muBase 1 (postEps b η) = ω := by
  obtain ⟨hS, hD, _⟩ := postFirstBand_arg_data hbE hbW hbArg hη
  obtain ⟨hφE, hbφ, _, hφW⟩ := postPhiTwo_spec hbW
  have heW : postEps b η < oneInf stdΩ :=
    (hS ▸ thetaLim_postBand_lt_postPhiTwo hbW hη).trans hφW
  let M := baseLadder (.inr (postEps_isEps b η) : IsE1 (postEps b η))
  have har : argD stdΩ (postEps b η) = stdΩ 1 * ((0 : O) + ((1 : ℕ) : O)) := by
    simpa using hD
  have hit : iotaT stdΩ (baseΩ (postEps b η)) 0 = 0 :=
    iotaT_eq stdLadder M (by simpa only [baseΩ_zero] using heW) (IT.zero M)
  unfold muBase
  rw [baseΩ_one, muOp_eq stdLadder (dvd_zero ω) har, hit, chi_of_lt (M.pos 0)]
  simp [opow_one]

/-- Equivalent form: for every epsilon `a` with `b < a < postPhiTwo b`, `muBase 1 a = ω`. -/
theorem muBase_eq_omega_in_postBand {b a : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hba : b < a) (haφ : a < postPhiTwo b)
    (haE : IsEps a) : muBase 1 a = ω := by
  obtain ⟨η, rfl⟩ := exists_postEps_eq_of_eps_gt hba haE
  exact muBase_postFirstBand hbE hbW hbArg (((postEps_strictMono b).le_apply).trans_lt haφ)

/-- **Exact `zetaDeg` across the entire post-`b` first Veblen band:**
for every `η < postPhiTwo b` (including `η = 0`, where `IsSupPt stdΩ (stdΩ 1) b` holds
and gives `0 = logend 0`), `zetaDeg stdΩ (postEps b η) = logend η`. -/
theorem zetaDeg_postFirstBand {b η : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b) :
    zetaDeg stdΩ (postEps b η) = logend η := by
  obtain ⟨_, hD, hE⟩ := postFirstBand_arg_data hbE hbW hbArg hη
  change (if IsSupPt stdΩ (argD stdΩ (postEps b η)) (argE stdΩ (postEps b η)) then 0 else
    logend (argE stdΩ (postEps b η))) = logend η
  rw [hD, hE]
  by_cases hη0 : η = 0
  · subst hη0
    rw [add_zero]
    have hsup : IsSupPt stdΩ (stdΩ 1) b := fun j hj =>
      (thetaLim_omega1_add_lt_base hbE hbW hbArg hj).le
    rw [if_pos hsup]
    exact ((Wilken2021W72FirstBandLambda.logend_zero_iff_zero_or_succ 0).2 (.inl rfl)).symm
  · have hnsup : ¬ IsSupPt stdΩ (stdΩ 1) (b + η) := by
      intro hsup
      rcases Ordinal.zero_or_succ_or_isSuccLimit η with h | ⟨γ, rfl⟩ | hlim
      · exact hη0 h
      · have hγ : γ < postPhiTwo b := (Order.lt_succ γ).trans hη
        have hlt_j : b + γ < b + Order.succ γ := (add_lt_add_iff_left b).2 (Order.lt_succ γ)
        have hle := hsup (b + γ) hlt_j
        rw [thetaLim_postFirstBand hbE hbW hbArg hγ] at hle
        have hγe : γ < postEps b γ := lt_postEps_of_lt_postPhiTwo hbE hbW hbArg hγ
        have hbe : b < postEps b γ := lt_postEps b γ
        have heE : IsEps (postEps b γ) := postEps_isEps b γ
        have hsucc_lt : b + Order.succ γ < postEps b γ := by
          rw [Order.succ_eq_add_one, ← add_assoc]
          exact (isSuccLimit_of_eps heE).add_one_lt (principal_of_eps heE hbe hγe)
        exact hsucc_lt.not_ge hle
      · have hle_sup : postEps b η ≤ b + η := by
          rw [postEps_limit b hlim]
          refine Ordinal.iSup_le fun γ => ?_
          rw [← thetaLim_postFirstBand hbE hbW hbArg (γ.2.trans hη)]
          exact hsup (b + γ.1) ((add_lt_add_iff_left b).2 γ.2)
        have hηe : η < postEps b η := lt_postEps_of_lt_postPhiTwo hbE hbW hbArg hη
        have hbe : b < postEps b η := lt_postEps b η
        have hbη_lt : b + η < postEps b η := principal_of_eps (postEps_isEps b η) hbe hηe
        exact hbη_lt.not_ge hle_sup
    rw [if_neg hnsup, Wilken2021.logend_add hη0]

/-- **Exact `lambdaOp` across the entire post-`b` first Veblen band:**
`lambdaOp stdΩ (baseΩ (postEps b η)) (postEps b η) = postEps b η + logend η`. -/
theorem lambdaOp_postFirstBand {b η : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b) :
    lambdaOp stdΩ (baseΩ (postEps b η)) (postEps b η) = postEps b η + logend η := by
  let a : O := postEps b η
  have hE : IsEps a := postEps_isEps b η
  have ha1 : (1 : O) < a := one_lt_of_eps hE
  obtain ⟨hS, _, _⟩ := postFirstBand_arg_data hbE hbW hbArg hη
  have haW : a < oneInf stdΩ :=
    (hS ▸ thetaLim_postBand_lt_postPhiTwo hbW hη).trans (postPhiTwo_spec hbW).2.2.2
  have hai : a < infOp 1 := by rwa [infOp_one]
  have θ0 := evalTheta (.inl rfl : IsE1 (1 : O)) (epsP₁₉ hE) ha1.le hai
  have θ : IsTheta0 stdΩ a := by simpa only [baseΩ_one] using θ0
  have nz := epsilon_delta_ne_zero (.inl rfl : IsE1 (1 : O)) hE ha1 θ0
  rw [baseΩ_one] at nz
  let M := baseLadder (.inr hE)
  rw [(lemma_3_14a stdLadder M (baseΩ_zero a) θ nz).2, zetaDeg_postFirstBand hbE hbW hbArg hη]
  have hmu : muOp stdΩ (baseΩ a) a = ω := by
    simpa only [muBase, baseΩ_one] using muBase_postFirstBand hbE hbW hbArg hη
  rw [hmu]
  have hlog : logend (ω : O) = 1 := by
    simpa only [opow_one] using (mu_log_pow (1 : O))
  have hlow : limPart (logend (ω : O)) < baseΩ a 0 := by
    rw [hlog, baseΩ_zero]
    exact (Ordinal.mul_div_le (1 : O) ω).trans_lt ha1
  rw [rhoOp_of_chi_zero (chi_of_lt hlow), baseΩ_zero, hlog, mul_one]

/-- Exact Wilken collapsing argument decomposition at `postPhiTwo b`. -/
theorem postPhiTwo_arg_data {b : O} (hbW : b < oneInf stdΩ) :
    arg0 stdΩ (postPhiTwo b) = stdΩ 1 * 2 + b ∧
    argD stdΩ (postPhiTwo b) = stdΩ 1 * 2 ∧
    argE stdΩ (postPhiTwo b) = b := by
  have hbΩ : b < stdΩ 1 := hbW.trans (oneInf_lt stdLadder)
  have hdom : stdΩ 1 * 2 + b < thetaLimSup stdΩ 1 := band2_dom_std hbΩ
  refine ⟨arg0_thetaLim stdLadder hdom, ?_, ?_⟩
  · exact theta0_argD stdLadder hdom (dvd_mul_right (stdΩ 1) 2) hbΩ
  · unfold postPhiTwo
    rw [argE, arg0_thetaLim stdLadder hdom]
    exact (lvl_split0 stdLadder (dvd_mul_right (stdΩ 1) 2) hbΩ).2

/-- **Exact `muBase 1 (postPhiTwo b) = ω ^ 2`.** -/
theorem muBase_postPhiTwo {b : O} (hbW : b < oneInf stdΩ) :
    muBase 1 (postPhiTwo b) = (ω : O) ^ (2 : O) := by
  obtain ⟨hφE, _, _, hφW⟩ := postPhiTwo_spec hbW
  obtain ⟨_, hD, _⟩ := postPhiTwo_arg_data hbW
  let M := baseLadder (.inr hφE : IsE1 (postPhiTwo b))
  have har : argD stdΩ (postPhiTwo b) = stdΩ 1 * ((0 : O) + ((2 : ℕ) : O)) := by
    simpa using hD
  have hit : iotaT stdΩ (baseΩ (postPhiTwo b)) 0 = 0 :=
    iotaT_eq stdLadder M (by simpa only [baseΩ_zero] using hφW) (IT.zero M)
  unfold muBase
  rw [baseΩ_one, muOp_eq stdLadder (dvd_zero ω) har, hit, chi_of_lt (M.pos 0)]
  simp

/-- **`postPhiTwo b` is the exact least epsilon `a ∈ (b, oneInf stdΩ)` with `ω < muBase 1 a`.** -/
theorem postPhiTwo_isLeast_muBase_gt_omega {b : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) :
    IsLeast {a : O | b < a ∧ a < oneInf stdΩ ∧ IsEps a ∧ (ω : O) < muBase 1 a}
      (postPhiTwo b) := by
  obtain ⟨hφE, hbφ, _, hφW⟩ := postPhiTwo_spec hbW
  have hω_lt : (ω : O) < muBase 1 (postPhiTwo b) := by
    rw [muBase_postPhiTwo hbW]
    simpa only [opow_one] using
      (Ordinal.isNormal_opow one_lt_omega0).strictMono (by norm_num : (1 : O) < 2)
  refine ⟨⟨hbφ, hφW, hφE, hω_lt⟩, fun a ⟨hba, _, haE, hωa⟩ => ?_⟩
  by_contra! haφ
  rw [muBase_eq_omega_in_postBand hbE hbW hbArg hba haφ haE] at hωa
  exact lt_irrefl _ hωa

end GeneralPostBand

/-! ### Section 2: Landmark Instantiations & Unconditional Native Pure-`R₂` Bridge -/

section LandmarksAndNativeBridge

private theorem omega1_mul_two_add_lt_of_ge_mul_three {b ξ : O} (hbW : b < oneInf stdΩ)
    (h3 : stdΩ 1 * 3 ≤ ξ) : stdΩ 1 * 2 + b ≤ ξ := by
  have hbΩ : b < stdΩ 1 := hbW.trans (oneInf_lt stdLadder)
  have hlt : stdΩ 1 * 2 + b < stdΩ 1 * 3 := by
    have h3eq : (3 : O) = 2 + 1 := by norm_num
    rw [h3eq, mul_add_one]
    exact (add_lt_add_iff_left _).2 hbΩ
  exact hlt.le.trans h3

private theorem omega0_lt_stdΩ1 : (ω : O) < stdΩ 1 := by
  have h1 : (1 : O) < stdΩ 1 := stdLadder.one_lt 0
  have hlt := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
  rw [Ordinal.opow_one, Wilken2021W22Witness.omega_hi_eps stdLadder 0] at hlt
  exact hlt

private theorem omega1_mul_three_lt_omega1_sq : stdΩ 1 * 3 < stdΩ 1 * stdΩ 1 := by
  have h3_lt_Ω1 : (3 : O) < stdΩ 1 := (natCast_lt_omega0 3).trans omega0_lt_stdΩ1
  exact (Ordinal.isNormal_mul_right (stdLadder.pos 1)).strictMono h3_lt_Ω1

/-- Verification of the post-band hypotheses `(IsEps, < oneInf stdΩ, stdΩ 1 * 2 + b ≤ arg0 stdΩ b)`
at `Γ₀ = relGammaZero 1`. -/
theorem gamma0_postBand_hyp :
    IsEps (relGammaZero 1) ∧
    relGammaZero 1 < towerID 1 ∧
    relGammaZero 1 < oneInf stdΩ ∧
    stdΩ 1 * 2 + relGammaZero 1 ≤ arg0 stdΩ (relGammaZero 1) := by
  have hspec := relGammaZero_spec (.inl rfl : IsE1 (1 : O))
  have hlt_BHO : relGammaZero 1 < towerID 1 := by
    simpa only [relTowerID_one_eq_towerID] using hspec.2.2.1
  have hW : relGammaZero 1 < oneInf stdΩ := hlt_BHO.trans (towerID_lt_W 1)
  have hdom : stdΩ 1 * stdΩ 1 < thetaLimSup stdΩ 1 := by
    have hsq : stdΩ 1 * stdΩ 1 = stdΩ 1 ^ ((1 + 1 : ℕ) : O) := by
      have h2 : ((1 + 1 : ℕ) : O) = 1 + 1 := by norm_num
      rw [h2, Ordinal.opow_add, Ordinal.opow_one]
    rw [hsq]
    have hlt : stdΩ 1 ^ ((1 + 1 : ℕ) : O) < stdΩ 1 ^ stdΩ 1 :=
      (Ordinal.isNormal_opow (stdLadder.one_lt 0)).strictMono
        ((natCast_lt_omega0 2).trans omega0_lt_stdΩ1)
    exact hlt.trans (opow_Omega1_lt_thetaLimSup_of_ladder stdLadder)
  have harg : arg0 stdΩ (relGammaZero 1) = stdΩ 1 * stdΩ 1 := by
    unfold relGammaZero
    rw [baseΩ_one]
    exact arg0_thetaLim stdLadder hdom
  refine ⟨hspec.1, hlt_BHO, hW, ?_⟩
  rw [harg]
  exact omega1_mul_two_add_lt_of_ge_mul_three hW omega1_mul_three_lt_omega1_sq.le

/-- Verification of the post-band hypotheses at `SVO = relSVO 1`. -/
theorem svo_postBand_hyp :
    IsEps (relSVO 1) ∧
    relSVO 1 < towerID 1 ∧
    relSVO 1 < oneInf stdΩ ∧
    stdΩ 1 * 2 + relSVO 1 ≤ arg0 stdΩ (relSVO 1) := by
  have hspec := relSVO_spec (.inl rfl : IsE1 (1 : O))
  have hlvo := relLVO_spec (.inl rfl : IsE1 (1 : O))
  have hlt_BHO : relSVO 1 < towerID 1 := by
    have h := hspec.2.2.1.trans hlvo.2.2.1
    simpa only [relTowerID_one_eq_towerID] using h
  have hW : relSVO 1 < oneInf stdΩ := hlt_BHO.trans (towerID_lt_W 1)
  have hlt_opow : stdΩ 1 ^ (ω : O) < stdΩ 1 ^ stdΩ 1 :=
    (Ordinal.isNormal_opow (stdLadder.one_lt 0)).strictMono omega0_lt_stdΩ1
  have hdom : stdΩ 1 ^ (ω : O) < thetaLimSup stdΩ 1 :=
    hlt_opow.trans (opow_Omega1_lt_thetaLimSup_of_ladder stdLadder)
  have harg : arg0 stdΩ (relSVO 1) = stdΩ 1 ^ (ω : O) := by
    unfold relSVO
    rw [baseΩ_one]
    exact arg0_thetaLim stdLadder hdom
  have hsq_le : stdΩ 1 * stdΩ 1 ≤ stdΩ 1 ^ (ω : O) := by
    have h2 : stdΩ 1 * stdΩ 1 = stdΩ 1 ^ (2 : O) := by
      rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
    rw [h2]
    exact Ordinal.opow_le_opow_right (stdLadder.pos 1) (natCast_lt_omega0 2).le
  refine ⟨hspec.1, hlt_BHO, hW, ?_⟩
  rw [harg]
  exact omega1_mul_two_add_lt_of_ge_mul_three hW (omega1_mul_three_lt_omega1_sq.le.trans hsq_le)

/-- Verification of the post-band hypotheses at `LVO = relLVO 1`. -/
theorem lvo_postBand_hyp :
    IsEps (relLVO 1) ∧
    relLVO 1 < towerID 1 ∧
    relLVO 1 < oneInf stdΩ ∧
    stdΩ 1 * 2 + relLVO 1 ≤ arg0 stdΩ (relLVO 1) := by
  have hspec := relLVO_spec (.inl rfl : IsE1 (1 : O))
  have hlt_BHO : relLVO 1 < towerID 1 := by
    simpa only [relTowerID_one_eq_towerID] using hspec.2.2.1
  have hW : relLVO 1 < oneInf stdΩ := hlt_BHO.trans (towerID_lt_W 1)
  have hdom : stdΩ 1 ^ stdΩ 1 < thetaLimSup stdΩ 1 :=
    opow_Omega1_lt_thetaLimSup_of_ladder stdLadder
  have harg : arg0 stdΩ (relLVO 1) = stdΩ 1 ^ stdΩ 1 := by
    unfold relLVO
    rw [baseΩ_one]
    exact arg0_thetaLim stdLadder hdom
  have hsq_le : stdΩ 1 * stdΩ 1 ≤ stdΩ 1 ^ stdΩ 1 := by
    have h2 : stdΩ 1 * stdΩ 1 = stdΩ 1 ^ (2 : O) := by
      rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
    rw [h2]
    exact Ordinal.opow_le_opow_right (stdLadder.pos 1)
      ((natCast_lt_omega0 2).trans omega0_lt_stdΩ1).le
  refine ⟨hspec.1, hlt_BHO, hW, ?_⟩
  rw [harg]
  exact omega1_mul_two_add_lt_of_ge_mul_three hW (omega1_mul_three_lt_omega1_sq.le.trans hsq_le)

/-- Verification of the post-band hypotheses at every higher Wilken tower landmark
`towerID (n + 1)` (`n = 0` is `BHO = towerID 1`), together with the strict band sandwich
`towerID (n + 1) < postPhiTwo (towerID (n + 1)) < towerID (n + 2)`. -/
theorem towerID_succ_postBand_hyp (n : ℕ) :
    IsEps (towerID (n + 1)) ∧
    towerID (n + 1) < oneInf stdΩ ∧
    stdΩ 1 * 2 + towerID (n + 1) ≤ arg0 stdΩ (towerID (n + 1)) ∧
    postPhiTwo (towerID (n + 1)) < towerID (n + 2) := by
  have hE : IsEps (towerID (n + 1)) := by
    rw [towerID_eq_thetaSup]; exact isEps_thetaSup (n + 1)
  have hW : towerID (n + 1) < oneInf stdΩ := towerID_lt_W (n + 1)
  have hlt_next : towerID (n + 1) < towerID (n + 2) := by
    rw [← HeightChainUpper.index (n + 1), ← HeightChainUpper.index (n + 2)]
    exact AnswerCoreChainFixed.nativeChainIndex_strictMono (Nat.lt_succ_self (n + 1))
  have harg : arg0 stdΩ (towerID (n + 1)) = nest stdΩ (n + 2) 1 := by
    rw [towerID_eq_thetaSup, thetaSup_eq_thetaLim_nest (n + 1)]
    exact arg0_thetaLim stdLadder (nest_lt_thetaLimSup (by omega))
  have h3_le : stdΩ 1 * 3 ≤ nest stdΩ (n + 2) 1 := (omega1_mul_three_lt_nest_one n).le
  refine ⟨hE, hW, ?_, postPhiTwo_lt_towerID_succ hlt_next⟩
  rw [harg]
  exact omega1_mul_two_add_lt_of_ge_mul_three hW h3_le

/-- **Full `< BHO` native / repaired-Wilken bridge on `(b, postPhiTwo b]`:**
for every epsilon `b < BHO = towerID 1` with `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`
(in particular `Γ₀`, `SVO`, `LVO`), the entire post-`b` first Veblen band `(b, postPhiTwo b]`
stays strictly below `BHO` and inherits full native / repaired-Wilken `κ`, `μ`, `ν`, and `lhVal`
agreement with exact `muBase 1 = ω` on `(b, postPhiTwo b)` and `muBase 1 = ω ^ 2` at `postPhiTwo b`. -/
theorem postFirstBand_below_BHO_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    {b : O} (hbE : IsEps b) (hbBHO : b < towerID 1)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) :
    postPhiTwo b < towerID 1 ∧
    (∀ η < postPhiTwo b,
      let a := postEps b η
      a < towerID 1 ∧ a < A ∧
      kappaVal R a = a ∧
      fixedOps.kappa [] a = a ∧
      muBase 1 a = ω ∧
      (ω : O) ≤ muVal R a ∧ muVal R a < nextEps a ∧
      (∀ ξ ≤ (ω : O), nuVal R a ξ = fixedOps.nu [a] ξ) ∧
      zetaDeg stdΩ a = logend η ∧
      lambdaOp stdΩ (baseΩ a) a = a + logend η ∧
      lhVal a < nextEps a) ∧
    (let φ := postPhiTwo b;
      φ < towerID 1 ∧ φ < A ∧
      kappaVal R φ = φ ∧
      fixedOps.kappa [] φ = φ ∧
      muBase 1 φ = (ω : O) ^ (2 : O) ∧
      (ω : O) ^ (2 : O) ≤ muVal R φ ∧ muVal R φ < nextEps φ ∧
      (∀ ξ ≤ (ω : O) ^ (2 : O), nuVal R φ ξ = fixedOps.nu [φ] ξ) ∧
      lhVal φ < nextEps φ) := by
  have hbW : b < oneInf stdΩ := hbBHO.trans (towerID_lt_W 1)
  have hφBHO : postPhiTwo b < towerID 1 := postPhiTwo_lt_towerID_succ hbBHO
  have hφE : IsEps (postPhiTwo b) := (postPhiTwo_spec hbW).1
  have hφμ : muBase 1 (postPhiTwo b) = (ω : O) ^ (2 : O) := muBase_postPhiTwo hbW
  have hbrφ := below_BHO_epsilon_bridge hR hφBHO hφE
  refine ⟨hφBHO, fun η hη => ?_, ?_⟩
  · dsimp only
    have haφ : postEps b η < postPhiTwo b := by
      rw [← thetaLim_postFirstBand hbE hbW hbArg hη]
      exact thetaLim_postBand_lt_postPhiTwo hbW hη
    have haBHO : postEps b η < towerID 1 := haφ.trans hφBHO
    have hbra := below_BHO_epsilon_bridge hR haBHO (postEps_isEps b η)
    have hmu := muBase_postFirstBand hbE hbW hbArg hη
    refine ⟨haBHO, hbra.2.1, hbra.2.2.1, hbra.2.2.2.1, hmu, ?_, hbra.2.2.2.2.2.1, ?_,
      zetaDeg_postFirstBand hbE hbW hbArg hη, lambdaOp_postFirstBand hbE hbW hbArg hη,
      hbra.2.2.2.2.2.2.2⟩
    · simpa only [hmu] using hbra.2.2.2.2.1
    · intro ξ hξ
      exact hbra.2.2.2.2.2.2.1 ξ (hmu.symm ▸ hξ)
  · dsimp only
    refine ⟨hφBHO, hbrφ.2.1, hbrφ.2.2.1, hbrφ.2.2.2.1, hφμ, ?_, hbrφ.2.2.2.2.2.1, ?_,
      hbrφ.2.2.2.2.2.2.2⟩
    · simpa only [hφμ] using hbrφ.2.2.2.2.1
    · intro ξ hξ
      exact hbrφ.2.2.2.2.2.2.1 ξ (hφμ.symm ▸ hξ)

/-- **Unconditional native `κ`-fixedness along the entire finite `nextEps`-orbit above `BHO`:**
for every `k : ℕ`, `lhVal (nextEps^[k + 1] (towerID 1)) < nextEps^[k + 2] (towerID 1)` and
`kappaVal R (nextEps^[k + 2] (towerID 1)) = nextEps^[k + 2] (towerID 1)`. -/
theorem kappaVal_postEps_BHO_nat {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    nextEps^[k + 2] (towerID 1) < A ∧
    lhVal (nextEps^[k + 1] (towerID 1)) < nextEps^[k + 2] (towerID 1) ∧
    kappaVal R (nextEps^[k + 2] (towerID 1)) = nextEps^[k + 2] (towerID 1) := by
  have hα1 : nativeChainIndex 1 = towerID 1 := HeightChainUpper.index 1
  have h1A : towerID 1 < A := hα1 ▸ nativeChainIndex_lt_A 1
  have hiter_lt_A : ∀ m : ℕ, nextEps^[m] (towerID 1) < A := by
    intro m
    induction m with
    | zero => simpa using h1A
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact nextEps_lt_A ih
  have hiter_eps : ∀ m : ℕ, IsEps (nextEps^[m + 1] (towerID 1)) := by
    intro m
    rw [Function.iterate_succ_apply']
    exact nextEps_isEps _
  have hstep_kappa : ∀ (α : O), α < A → IsEps α → lhVal α < nextEps α →
      kappaVal R (nextEps α) = nextEps α := by
    intro α hαA _ hlh
    have hneA : nextEps α < A := nextEps_lt_A hαA
    rw [kappaVal_eq_self_iff_eps_walls_lt hR hneA (nextEps_isEps α)]
    intro β hβ hβE
    have hβα : β ≤ α := by
      by_contra! hgt
      exact (nextEps_le_of_lt_eps hgt hβE).not_gt hβ
    rcases eq_or_lt_of_le hβα with rfl | hlt
    · exact hlh
    · exact (lhVal_strictMono hlt hαA).trans hlh
  induction k with
  | zero =>
    have hlh0 : lhVal (nextEps (towerID 1)) < nextEps (nextEps (towerID 1)) := by
      simpa only [hα1] using RelativeEdgeStops.lhVal_alpha1Plus_lt hR
    have hκ0 : kappaVal R (nextEps (nextEps (towerID 1))) = nextEps (nextEps (towerID 1)) :=
      hstep_kappa (nextEps (towerID 1)) (hiter_lt_A 1) (nextEps_isEps _) hlh0
    exact ⟨hiter_lt_A 2, hlh0, hκ0⟩
  | succ k ih =>
    obtain ⟨hA_prev, _, hκ_prev⟩ := ih
    have hprev_eq : nextEps^[k + 2] (towerID 1) = nextEps (nextEps^[k + 1] (towerID 1)) := by
      rw [Function.iterate_succ_apply']
    have hnext_eq : nextEps^[k + 3] (towerID 1) =
        nextEps (nextEps (nextEps^[k + 1] (towerID 1))) := by
      rw [Function.iterate_succ_apply', hprev_eq]
    have hlh_next : lhVal (nextEps^[k + 2] (towerID 1)) < nextEps^[k + 3] (towerID 1) := by
      rw [hprev_eq, hnext_eq]
      exact RelativeEdgeStops.lhVal_nextEps_lt hR (hiter_lt_A (k + 1))
        (by rw [← hprev_eq, hκ_prev, hprev_eq]; exact lt_nextEps _)
    have hκ_next : kappaVal R (nextEps^[k + 3] (towerID 1)) = nextEps^[k + 3] (towerID 1) := by
      have hsucc : nextEps^[k + 3] (towerID 1) = nextEps (nextEps^[k + 2] (towerID 1)) := by
        rw [Function.iterate_succ_apply']
      rw [hsucc]
      exact hstep_kappa (nextEps^[k + 2] (towerID 1)) hA_prev (hiter_eps (k + 1))
        (hsucc ▸ hlh_next)
    exact ⟨hiter_lt_A (k + 3), hlh_next, hκ_next⟩

/-- **Unconditional Bridge Strictly Above `BHO = towerID 1` at the First Limit Epsilon
`e_ω := postEps (towerID 1) ω = nextEpsIter (nextEps (towerID 1)) ω`:**
1. Placement: `towerID 1 < e_ω < postPhiTwo (towerID 1) < towerID 2 = nativeChainIndex 2 < A`,
2. Exact native `κ`-fixedness and `Stops`: `kappaVal R e_ω = e_ω`, `Min1 (R 1) e_ω`,
   `OpenWall R e_ω`, `Stops R e_ω`, and `e_ω < coreBound`,
3. Exact Wilken invariants: `argD stdΩ e_ω = stdΩ 1`, `argE stdΩ e_ω = towerID 1 + ω`,
   `muBase 1 e_ω = ω`, `zetaDeg stdΩ e_ω = 1`, `lambdaOp stdΩ (baseΩ e_ω) e_ω = e_ω + 1`,
4. Unconditional native `μ`-lower bound: `muBase 1 e_ω = ω ≤ muVal R e_ω`
   (and in fact `muBase 1 (postEps (towerID 1) η) = ω ≤ muVal R (postEps (towerID 1) η)`
   for every `η < postPhiTwo (towerID 1)`; the upper bound `muVal R e_ω ≤ ω` above `BHO`
   remains open). -/
theorem postEps_BHO_omega_bridge {R : Rows} (hR : presents (· ≤ 2) false R) :
    let eω := postEps (towerID 1) ω
    towerID 1 < eω ∧
    eω < postPhiTwo (towerID 1) ∧
    postPhiTwo (towerID 1) < towerID 2 ∧
    towerID 2 = nativeChainIndex 2 ∧
    eω < A ∧
    kappaVal R eω = eω ∧
    Min1 (R 1) eω ∧
    OpenWall R eω ∧
    Stops R eω ∧
    eω < coreBound ∧
    argD stdΩ eω = stdΩ 1 ∧
    argE stdΩ eω = towerID 1 + ω ∧
    muBase 1 eω = ω ∧
    (ω : O) ≤ muVal R eω ∧
    zetaDeg stdΩ eω = 1 ∧
    lambdaOp stdΩ (baseΩ eω) eω = eω + 1 := by
  dsimp only
  obtain ⟨hbE, hbW, hbArg, hφ_lt_2⟩ := towerID_succ_postBand_hyp 0
  obtain ⟨hφE, hbφ, _, hφW⟩ := postPhiTwo_spec hbW
  have hω_lt_φ : (ω : O) < postPhiTwo (towerID 1) := by
    have h1 : (1 : O) < postPhiTwo (towerID 1) := one_lt_of_eps hφE
    have hlt := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
    rwa [Ordinal.opow_one, hφE] at hlt
  have heω_lt_φ : postEps (towerID 1) ω < postPhiTwo (towerID 1) := by
    rw [← thetaLim_postFirstBand hbE hbW hbArg hω_lt_φ]
    exact thetaLim_postBand_lt_postPhiTwo hbW hω_lt_φ
  have h2_eq : towerID 2 = nativeChainIndex 2 := (HeightChainUpper.index 2).symm
  have heω_lt_A : postEps (towerID 1) ω < A :=
    (heω_lt_φ.trans hφ_lt_2).trans (h2_eq ▸ nativeChainIndex_lt_A 2)
  have heω_eq_iSup : postEps (towerID 1) ω = ⨆ k : ℕ, nextEps^[k + 2] (towerID 1) := by
    rw [postEps_limit (towerID 1) Ordinal.isSuccLimit_omega0]
    apply le_antisymm
    · refine Ordinal.iSup_le fun γ => ?_
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 γ.2
      rw [hk]
      calc postEps (towerID 1) (k : O)
          = nextEps^[k + 1] (towerID 1) := postEps_nat (towerID 1) k
        _ ≤ nextEps^[k + 2] (towerID 1) := by
            rw [Function.iterate_succ_apply' nextEps (k + 1)]; exact (lt_nextEps _).le
        _ ≤ ⨆ m : ℕ, nextEps^[m + 2] (towerID 1) :=
            Ordinal.le_iSup (fun m : ℕ => nextEps^[m + 2] (towerID 1)) k
    · refine Ordinal.iSup_le fun k => ?_
      have hk : ((k + 1 : ℕ) : O) < ω := natCast_lt_omega0 (k + 1)
      calc nextEps^[k + 2] (towerID 1)
          = postEps (towerID 1) ((k + 1 : ℕ) : O) := (postEps_nat (towerID 1) (k + 1)).symm
        _ ≤ ⨆ γ : Set.Iio (ω : O), postEps (towerID 1) γ.1 :=
            Ordinal.le_iSup (fun γ : Set.Iio (ω : O) => postEps (towerID 1) γ.1) ⟨_, hk⟩
  have hsup := epsFixKappa_iSup_of_lt_A hR
    (f := fun k : ℕ => nextEps^[k + 2] (towerID 1))
    (fun k => ⟨(kappaVal_postEps_BHO_nat hR k).1,
      by rw [Function.iterate_succ_apply']; exact nextEps_isEps _,
      (kappaVal_postEps_BHO_nat hR k).2.2⟩)
    (heω_eq_iSup ▸ heω_lt_A)
  have hfix : kappaVal R (postEps (towerID 1) ω) = postEps (towerID 1) ω :=
    heω_eq_iSup ▸ hsup.1.2.2
  have heω_E : IsEps (postEps (towerID 1) ω) := postEps_isEps (towerID 1) ω
  have hlim : IsSuccLimit (postEps (towerID 1) ω) := isSuccLimit_of_eps heω_E
  have hopen : OpenWall R (postEps (towerID 1) ω) := heω_eq_iSup ▸ hsup.2.2.1
  have hmin1 : Min1 (R 1) (postEps (towerID 1) ω) := (min1_iff_openWall hR _).2 hopen
  have hstops : Stops R (postEps (towerID 1) ω) := stops_of_min1_of_isSuccLimit hR hlim hmin1
  have hlt_C : postEps (towerID 1) ω < coreBound :=
    hfix ▸ kappaVal_lt_coreBound hR heω_lt_A
  obtain ⟨_, hD, hE⟩ := postFirstBand_arg_data hbE hbW hbArg hω_lt_φ
  have hmu := muBase_postFirstBand hbE hbW hbArg hω_lt_φ
  have hmu_le : (ω : O) ≤ muVal R (postEps (towerID 1) ω) :=
    omega0_le_muVal hR heω_lt_A heω_E
  have hlogω : logend (ω : O) = 1 := by
    simpa only [opow_one] using (mu_log_pow (1 : O))
  have hzeta : zetaDeg stdΩ (postEps (towerID 1) ω) = 1 := by
    rw [zetaDeg_postFirstBand hbE hbW hbArg hω_lt_φ, hlogω]
  have hlam : lambdaOp stdΩ (baseΩ (postEps (towerID 1) ω)) (postEps (towerID 1) ω) =
      postEps (towerID 1) ω + 1 := by
    rw [lambdaOp_postFirstBand hbE hbW hbArg hω_lt_φ, hlogω]
  exact ⟨lt_postEps (towerID 1) ω, heω_lt_φ, hφ_lt_2, h2_eq, heω_lt_A,
    hfix, hmin1, hopen, hstops, hlt_C, hD, hE, hmu, hmu_le, hzeta, hlam⟩

/-- Across the entire post-`BHO` first Veblen band `η < postPhiTwo (towerID 1)`,
`muBase 1 (postEps (towerID 1) η) = ω ≤ muVal R (postEps (towerID 1) η)`. -/
theorem muBase_le_muVal_postFirstBand_BHO {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (hη : η < postPhiTwo (towerID 1)) :
    postEps (towerID 1) η < A ∧
    muBase 1 (postEps (towerID 1) η) = ω ∧
    muBase 1 (postEps (towerID 1) η) ≤ muVal R (postEps (towerID 1) η) := by
  obtain ⟨hbE, hbW, hbArg, hφ_lt_2⟩ := towerID_succ_postBand_hyp 0
  have ha_lt_φ : postEps (towerID 1) η < postPhiTwo (towerID 1) := by
    rw [← thetaLim_postFirstBand hbE hbW hbArg hη]
    exact thetaLim_postBand_lt_postPhiTwo hbW hη
  have ha_lt_A : postEps (towerID 1) η < A :=
    (ha_lt_φ.trans hφ_lt_2).trans ((HeightChainUpper.index 2).symm ▸ nativeChainIndex_lt_A 2)
  have hmu := muBase_postFirstBand hbE hbW hbArg hη
  refine ⟨ha_lt_A, hmu, ?_⟩
  rw [hmu]
  exact omega0_le_muVal hR ha_lt_A (postEps_isEps (towerID 1) η)

end LandmarksAndNativeBridge

/-! ### Section 3: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nZero : NONote := ⟨.zero, by decide⟩
private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlusOne : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaSqEnd : NONote :=
  ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero), by decide⟩

theorem r1_check_omega_endpoint : endpoint nOmega.val = nOmegaPlusOne.val := by decide
theorem r1_check_omega_sq_endpoint : endpoint nOmegaSq.val = nOmegaSqEnd.val := by decide
theorem r1_check_omega_interval : intervalCheck nOmega nOmegaPlusOne = true := by decide
theorem r1_check_omega_sq_interval : intervalCheck nOmegaSq nOmegaSqEnd = true := by decide

end R1CalculatorChecks

end
end LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand

#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.postPhiTwo_spec
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.postPhiTwo_lt_towerID_succ
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.thetaLim_postFirstBand
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.postPhiTwo_isLeast_fixed_point
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.postFirstBand_arg_data
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.muBase_postFirstBand
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.muBase_eq_omega_in_postBand
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.zetaDeg_postFirstBand
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.lambdaOp_postFirstBand
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.postPhiTwo_arg_data
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.muBase_postPhiTwo
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.postPhiTwo_isLeast_muBase_gt_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.gamma0_postBand_hyp
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.svo_postBand_hyp
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.lvo_postBand_hyp
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.towerID_succ_postBand_hyp
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.postFirstBand_below_BHO_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.kappaVal_postEps_BHO_nat
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.postEps_BHO_omega_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.muBase_le_muVal_postFirstBand_BHO
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.r1_check_omega_endpoint
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.r1_check_omega_sq_endpoint
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.r1_check_omega_interval
#print axioms LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand.r1_check_omega_sq_interval
