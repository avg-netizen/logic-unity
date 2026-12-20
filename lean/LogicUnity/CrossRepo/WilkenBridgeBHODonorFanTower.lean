import LogicUnity.CrossRepo.HeightChainUpperBHO
import LogicUnity.CrossRepo.DotWilkenBridgePairedWall
import LogicUnity.CrossRepo.DotWilkenBridgePairedCofinality
import LogicUnity.CrossRepo.WilkenBridgeCodeSupplyAndSecondLandmark
import LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo
import R1Calculator

/-!
# WILKEN-BRIDGE: Unconditional BHO Donor-Fan Ordering (`nBase R n ≤ wBase n`),
Donor-Tower Pointwise Bridge, and Finite-Arity Veblen / SVO / LVO Calibration

Combines the unconditional first-host equality `HeightChainUpper.host`
(`nativeChainIndex 1 = towerID 1`) and `WilkenBridgeFullBelowBHO.muBase_le_muVal_below_BHO`
with `DotWilkenBridgePairedFanLandmarks`, `DotWilkenBridgePairedWall`,
`DotWilkenBridgePairedCofinality`, `WilkenBridgeCodeSupplyAndSecondLandmark`, and
`WilkenBridgeRelativeSvoAndLvo` to prove unconditionally for every `R : Rows` with
`presents (· ≤ 2) false R`:

1. **Unconditional Below-BHO Pointwise Bridge (`below_BHO_epsilon_bridge`):**
   For every epsilon `a < towerID 1`:
   - `a < nativeChainIndex 1` and `a < A`,
   - `kappaVal R a = a` and `fixedOps.kappa [] a = a`,
   - `muBase 1 a ≤ muVal R a < nextEps a`,
   - full common-domain `ν`-agreement: `∀ ξ ≤ muBase 1 a, nuVal R a ξ = fixedOps.nu [a] ξ`,
   - `lhVal a < nextEps a`.

2. **Unconditional Donor-Fan Landmark Ordering & 2-Way Dichotomy (`∀ n : ℕ`):**
   - `nBase_le_wBase`: `nBase R n ≤ wBase n` (`fanIndex R (n + 1) ≤ donor (n + 2)`),
     eliminating the third (`wBase n < nBase R n`) branch of `paired_fan_landmarks` unconditionally.
   - `a1_le_LVO`: `nBase R 1 ≤ wBase 1` (`a₁ ≤ Θ²₀(3) = LVO`), collapsing
     `second_landmark_vs_wBase_one_diagnostic` from 3 branches to 2 (`a₁ = LVO` vs `a₁ < LVO`).
   - `donor_is_fanHost`: `FanHost R (n + 1) (wBase n) ∧ GridFanHere R (wBase n) n`.
   - `nBase_overtakes_wBase` & `nBase_sup_eq_wBase_sup`: `∀ n, ∃ m, wBase n < nBase R m`
     and `(⨆ n, nBase R n) = (⨆ n, wBase n) = towerID 1`.

3. **Unconditional Donor-Tower Repaired Wilken vs. Native Wall Comparison (`∀ n : ℕ`):**
   At every `b := wBase n = donor (n + 2)` with `q := fanCut b n = muBase 1 b`:
   - `donor_repaired_wall_eq`:
     `(trackingPair [] b).total = nuVal R b q + leastRack b (n + 1)`.
   - `donor_repaired_wall_le_native`:
     `(trackingPair [] b).total ≤ lhVal b`.
   - `donor_repaired_wall_lt_native_of_mu_strict`:
     `muBase 1 b < muVal R b → (trackingPair [] b).total < lhVal b`.
   - `donor_wall_eq_of_matched`:
     `nBase R n = wBase n → lhVal b = (trackingPair [] b).total`.

4. **Unconditional Pointwise Bridge on the Finite-Arity Veblen / SVO / LVO Spine:**
   - `svoStep_succ_bridge`: for every `k : ℕ`, at `a := svoStep (k + 1)`
     (`k = 0` is `Γ₀`, `k = 1` is Ackermann `φ(1,0,0,0)`),
     `muBase 1 a = a ^ (a ^ k) * ω ≤ muVal R a < nextEps a`, `κ`-agreement, full `ν`-agreement
     on `[0, muBase 1 a]`, and `lhVal a < nextEps a`.
   - `smallVeblenOrdinal_bridge`: at `a := smallVeblenOrdinal`,
     `muBase 1 a = a ^ (a ^ ω) ≤ muVal R a < nextEps a`, `κ`-agreement, full `ν`-agreement
     on `[0, muBase 1 a]`, and `lhVal a < nextEps a`.
   - `relLVO_one_eq_wBase_one` & `largeVeblenOrdinal_bridge`: at `a := relLVO 1 = wBase 1 = Θ²₀(3)`,
     `muBase 1 a = a ^ (a ^ a) * ω ≤ muVal R a < nextEps a`, `κ`-agreement, full `ν`-agreement
     on `[0, muBase 1 a]`, `(trackingPair [] a).total = nuVal R a (a ^ (a ^ a) * ω) + leastRack a 2 ≤ lhVal a`,
     and `lhVal a < nextEps a`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion (kappaVal lhVal)
open RnCarlsonRow2Recurrence (muVal nuVal nuVal_le_nuVal_iff nuVal_mem_nuSet)
open DotWilkenHeight
  (towerID nativeChainIndex nativeChainIndex_lt_A towerID_eq_thetaSup
   nuWidth_endpoint powerCap powerWidthIdx_mul successor_power_exact_width_nonterminal
   successor_power_terminal_residue)
open HeightChainUpper (host)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open NativeMuFirstLevel (nextEps_spec)
open HeightStopsTernaryVeblen
  (kappa_fixed_of_eps_le_nativeChainIndex_one muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one)
open RelativeBelowEpsilonCaps (wall_lt_eps_of_mu_lt_nextEps)
open WilkenBridgeFullBelowBHO (muBase_le_muVal_below_BHO)
open DotWilkenBridgeEpsilonGridIdentity (first_sector_epsilon_grid_identity eps_first_sector_bho_inf)
open DotWilkenBridgeFullCommonNu (native_repaired_nu_entire_common_domain)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula)
open DotWilkenBridgeBHOArithmeticDonors (donor donor_lt_BHO)
open DotWilkenBridgeFirstHostFanSupremum (FanHost fanIndex)
open DotWilkenBridgeExactRelativeGridFan (rootPower leastRack rootPower_pos)
open DotWilkenBridgeExactNativeGridFanCut
  (GridFanHere native_grid_fan_exact_cut leastRack_successor_grid)
open DotWilkenBridgePowerCapBaseChange (nonterminal_limit_cap_exact)
open DotWilkenBridgeWilkenExactFanLandmarks
  (wilken_first_exact_grid_fan_cut wilken_fan_threshold_at_donor)
open DotWilkenBridgePairedFanLandmarks (fanCut paired_fan_landmarks)
open DotWilkenBridgePairedWall (actual_named_local_total matched_landmark_full_wall)
open DotWilkenBridgePairedCofinality
  (nBase wBase nBase_lt_host wBase_lt_host nBase_sup wBase_sup same_hosts_iff_cut_interleaving)
open DotWilkenBridgeSecondTowerTheta (point)
open WilkenBridgeCodeSupplyAndSecondLandmark (point_lt_wBase_one)
open WilkenBridgeRelativeSvoAndLvo
  (relSvoStep relSVO relLVO relSvoStep_base_one_eq relSVO_base_one_eq relLVO_eq_bigTheta
   relSvoStep_spec relSVO_spec relLVO_spec
   muBase_relSvoStep_succ muBase_relSVO muBase_relLVO)
open LogicUnity.CrossRepo.FiniteArityVeblen (svoStep)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open RnCarlsonRecurrence (isSuccLimit_omega0_opow)

noncomputable section
set_option maxHeartbeats 1200000

/-! ### 1. Unconditional Below-BHO Pointwise Bridge -/

theorem muBase_le_muVal_of_lt_BHO {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (haBHO : a < towerID 1) (E : IsEps a) :
    muBase 1 a ≤ muVal R a :=
  muBase_le_muVal_below_BHO hR E haBHO (haBHO.le.trans_eq host.symm)

/-- Unconditional pointwise bridge for every epsilon `a < towerID 1`:
`κ`-agreement, `muBase 1 a ≤ muVal R a < nextEps a`, full common-domain `ν`-agreement on
`[0, muBase 1 a]`, and `lhVal a < nextEps a`. -/
theorem below_BHO_epsilon_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (haBHO : a < towerID 1) (E : IsEps a) :
    a < nativeChainIndex 1 ∧
    a < A ∧
    kappaVal R a = a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ ξ ≤ muBase 1 a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a < nextEps a := by
  have haH : a < nativeChainIndex 1 := haBHO.trans_eq host.symm
  have haA : a < A := haH.trans (nativeChainIndex_lt_A 1)
  have hK : kappaVal R a = a := kappa_fixed_of_eps_le_nativeChainIndex_one hR haH.le E
  have hKW : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E haBHO.le
  have hMuLe : muBase 1 a ≤ muVal R a := muBase_le_muVal_of_lt_BHO hR haBHO E
  have hMuLt : muVal R a < nextEps a := muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one hR haH E
  have hNu : ∀ ξ ≤ muBase 1 a, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    native_repaired_nu_entire_common_domain hR haA E haBHO.le hK ξ (hξ.trans hMuLe) hξ
  have hLh : lhVal a < nextEps a :=
    wall_lt_eps_of_mu_lt_nextEps hR haA E (nextEps_spec a) hMuLt (nextEps_isEps a)
      (by rw [hK]; exact lt_nextEps a)
  exact ⟨haH, haA, hK, hKW, hMuLe, hMuLt, hNu, hLh⟩

/-! ### 2. Unconditional Donor-Fan Ordering (`nBase R n ≤ wBase n`) & 2-Way Dichotomy -/

/-- **Unconditional BHO Donor-Fan Ordering:** for every `n : ℕ`,
`nBase R n ≤ wBase n` (i.e., `fanIndex R (n + 1) ≤ donor (n + 2)`). -/
theorem nBase_le_wBase {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    nBase R n ≤ wBase n := by
  by_contra hlt
  rw [not_le] at hlt
  have hE : IsEps (wBase n) := (wilken_first_exact_grid_fan_cut n).1.2.1
  have hLe : muBase 1 (wBase n) ≤ muVal R (wBase n) :=
    muBase_le_muVal_of_lt_BHO hR (wBase_lt_host n) hE
  have hStrict : muVal R (wBase n) < muBase 1 (wBase n) :=
    (paired_fan_landmarks hR n).2.2 hlt
  exact hStrict.not_ge hLe

/-- In particular, at `n = 1`, `a₁ = nBase R 1 ≤ Θ²₀(3) = wBase 1 = LVO` unconditionally. -/
theorem a1_le_LVO {R : Rows} (hR : presents (· ≤ 2) false R) :
    nBase R 1 ≤ wBase 1 :=
  nBase_le_wBase hR 1

/-- Collapses `DotWilkenBridgePairedFanLandmarks.paired_fan_landmarks` from 3 cases to 2:
for every `n : ℕ`, either `nBase R n = wBase n` (with exact `μ`-agreement) or
`nBase R n < wBase n` (with strict `μ`-surplus at `nBase R n`). -/
theorem paired_fan_landmarks_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    (nBase R n = wBase n ∧ muVal R (nBase R n) = muBase 1 (nBase R n)) ∨
    (nBase R n < wBase n ∧ muBase 1 (nBase R n) < muVal R (nBase R n)) := by
  have P := paired_fan_landmarks hR n
  rcases (nBase_le_wBase hR n).eq_or_lt with hEq | hLt
  · exact Or.inl ⟨hEq, P.1 hEq⟩
  · exact Or.inr ⟨hLt, P.2.1 hLt⟩

/-- Collapses `second_landmark_vs_wBase_one_diagnostic` from 3 branches to 2,
unconditionally ruling out `wBase 1 < nBase R 1`. -/
theorem second_landmark_vs_LVO_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R) :
    nBase R 1 ≤ wBase 1 ∧
    ((nBase R 1 = wBase 1 ∧ muVal R (wBase 1) = muBase 1 (wBase 1)) ∨
     (nBase R 1 < wBase 1 ∧ muBase 1 (nBase R 1) < muVal R (nBase R 1))) ∧
    (nBase R 1 ≤ point → nBase R 1 < wBase 1 ∧ muBase 1 (nBase R 1) < muVal R (nBase R 1)) := by
  refine ⟨a1_le_LVO hR, ?_, fun h => ?_⟩
  · rcases paired_fan_landmarks_dichotomy hR 1 with ⟨hEq, hMu⟩ | ⟨hLt, hMu⟩
    · exact Or.inl ⟨hEq, hEq ▸ hMu⟩
    · exact Or.inr ⟨hLt, hMu⟩
  · have hLt : nBase R 1 < wBase 1 := h.trans_lt point_lt_wBase_one
    exact ⟨hLt, (paired_fan_landmarks hR 1).2.1 hLt⟩

/-- Every Wilken donor `wBase n = donor (n + 2)` is unconditionally a native `(n + 1)`-fan host. -/
theorem donor_is_fanHost {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    FanHost R (n + 1) (wBase n) ∧ GridFanHere R (wBase n) n := by
  have hE : IsEps (wBase n) := (wilken_first_exact_grid_fan_cut n).1.2.1
  obtain ⟨_, haA, hK, _, hMuLe, _, _, _⟩ := below_BHO_epsilon_bridge hR (wBase_lt_host n) hE
  have hCut : fanCut (wBase n) n ≤ muVal R (wBase n) :=
    (wilken_fan_threshold_at_donor n).symm.trans_le hMuLe
  have hGrid : GridFanHere R (wBase n) n :=
    (native_grid_fan_exact_cut hR haA hE hK n).2 hCut
  obtain ⟨ξ, hξ, l, hlen, hG, hW⟩ := hGrid
  have hHost : FanHost R (n + 1) (wBase n) :=
    ⟨haA, hE, ξ, hξ, l, hlen, hG, fun x hx =>
      ⟨nuVal R (wBase n) ξ + x, hW x hx, (Ordinal.add_sub_cancel _ _).symm⟩⟩
  exact ⟨hHost, ⟨ξ, hξ, l, hlen, hG, hW⟩⟩

/-- Native fan landmarks still overtake every Wilken donor eventually, and both towers
have supremum `towerID 1`. -/
theorem nBase_overtakes_wBase {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    ∃ m : ℕ, wBase n < nBase R m :=
  ((same_hosts_iff_cut_interleaving hR).1 host).2 n

theorem nBase_sup_eq_wBase_sup {R : Rows} (hR : presents (· ≤ 2) false R) :
    (⨆ n : ℕ, nBase R n) = towerID 1 ∧ (⨆ n : ℕ, wBase n) = towerID 1 :=
  ⟨(nBase_sup hR).trans host, wBase_sup⟩

/-! ### 3. Unconditional Donor-Tower Repaired Wilken vs. Native Wall Comparison -/

/-- Exact repaired Wilken global wall at every BHO donor `b = wBase n = donor (n + 2)`
expressed in terms of the native `nuVal R b` at `q = fanCut b n = muBase 1 b`. -/
theorem donor_repaired_wall_eq {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let b := wBase n
    let q := fanCut b n
    (trackingPair [] b).total = nuVal R b q + leastRack b (n + 1) := by
  intro b q
  have hE : IsEps b := (wilken_first_exact_grid_fan_cut n).1.2.1
  have hH : b < towerID 1 := wBase_lt_host n
  obtain ⟨_, haA, hK, hKW, hMuLe, _, hNu, _⟩ := below_BHO_epsilon_bridge hR hH hE
  have hI : b < infOp 1 := eps_first_sector_bho_inf hH.le
  have hW : muBase 1 b = q := wilken_fan_threshold_at_donor n
  have hOw : (ω : O) ≤ q := by
    change (ω : O) ≤ (ω : O) ^ ((ω : O) ^ rootPower b n + 1)
    nth_rw 1 [← Ordinal.opow_one (ω : O)]
    exact (Ordinal.isNormal_opow one_lt_omega0).monotone le_add_self
  have hMu1 : 1 < muBase 1 b := one_lt_omega0.trans_le (hOw.trans_eq hW.symm)
  have hNV : nuVal R b q = fixedOps.nu [b] q := hNu q hW.ge
  have hGrid := DotWilkenBridgePowerStarts.nuVal_grid_lower hR haA hE (hW.symm.trans_le hMuLe)
  have hVL : b * ω ≤ nuVal R b q := by
    rw [hK] at hGrid
    exact (mul_le_mul_right hOw b).trans hGrid
  have hBAbs : b + b * ω = b * ω := by
    calc b + b * ω = b * (1 + ω) := by rw [mul_add, mul_one]
      _ = b * ω := by rw [Ordinal.one_add_omega0]
  have hAbs : b + nuVal R b q = nuVal R b q := by
    obtain ⟨d, hd⟩ := exists_add_of_le hVL
    rw [hd, ← add_assoc, hBAbs]
  have hLoc : (trackingPair [b] (lambdaOp stdΩ (baseΩ b) b)).total = leastRack b (n + 1) :=
    actual_named_local_total n
  rw [global_epsilon_wall_formula hE hI hMu1, hKW, hLoc, hW,
    ← hNV, ← add_assoc, hAbs]

/-- **Unconditional Donor-Tower Wall Lower Bound:** for every `n : ℕ`,
`(trackingPair [] (wBase n)).total ≤ lhVal (wBase n)`, and if `muBase 1 (wBase n) < muVal R (wBase n)`
then the inequality is strict. -/
theorem donor_repaired_wall_le_native {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    (trackingPair [] (wBase n)).total ≤ lhVal (wBase n) ∧
    (muBase 1 (wBase n) < muVal R (wBase n) → (trackingPair [] (wBase n)).total < lhVal (wBase n)) := by
  let b := wBase n
  let η : O := (ω : O) ^ rootPower b n
  let q : O := fanCut b n
  have hE : IsEps b := (wilken_first_exact_grid_fan_cut n).1.2.1
  have hH : b < towerID 1 := wBase_lt_host n
  obtain ⟨_, haA, hK, _, hMuLe, _, _, _⟩ := below_BHO_epsilon_bridge hR hH hE
  obtain ⟨b1, bi⟩ := admissible_epsilon hE
  have hW : muBase 1 b = q := wilken_fan_threshold_at_donor n
  have hQLe : q ≤ muVal R b := hW.symm.trans_le hMuLe
  have hLim : IsSuccLimit η := isSuccLimit_omega0_opow (rootPower_pos hE n)
  have hNt : (ω : O) ^ η < muVal R b :=
    ((Ordinal.isNormal_opow one_lt_omega0).strictMono (lt_add_one η)).trans_le hQLe
  have hS : ∃ j, DotWilkenBridgeRelativeWallAdd.relativeWallIndex b (b * η) = b * (j + 1) :=
    leastRack_successor_grid hE (n + 1)
  have hPc := (nonterminal_limit_cap_exact hR haA hE hLim hNt).1 hS
  have hPW := powerWidthIdx_mul hR haA hE hNt
  rw [hK, ← powerCap, hPc] at hPW
  have hWallEq : (trackingPair [] b).total = nuVal R b q + leastRack b (n + 1) :=
    donor_repaired_wall_eq hR n
  have hStrictOf : q < muVal R b → (trackingPair [] b).total < lhVal b := by
    intro hQLt
    have hWidth := successor_power_exact_width_nonterminal hR haA hE hQLt
    rw [← hPW, hK] at hWidth
    have hWidth' : DotWilkenHeight.nuWidth R b q = leastRack b (n + 1) + b := hWidth
    have hStepLt : nuVal R b q + leastRack b (n + 1) < nuVal R b (q + 1) := by
      rw [← nuWidth_endpoint hR haA hE hQLt, hWidth']
      exact (add_lt_add_iff_left _).2 (lt_add_of_pos_right _ b1.pos)
    have hMono : nuVal R b (q + 1) ≤ nuVal R b (muVal R b) :=
      (nuVal_le_nuVal_iff hR b1 haA bi (Order.add_one_le_of_lt hQLt) le_rfl).2
        (Order.add_one_le_of_lt hQLt)
    have hLeLh : nuVal R b (muVal R b) ≤ lhVal b :=
      (nuVal_mem_nuSet hR b1 haA bi (le_rfl : muVal R b ≤ muVal R b)).1.2
    rw [hWallEq]
    exact hStepLt.trans_le (hMono.trans hLeLh)
  refine ⟨?_, fun hLt => hStrictOf (hW ▸ hLt)⟩
  rcases hQLe.lt_or_eq with hQLt | hQEq
  · exact (hStrictOf hQLt).le
  · obtain ⟨r, _, hRes⟩ := successor_power_terminal_residue hR haA hE hQEq
    rw [← hPW] at hRes
    rw [hWallEq, hRes]
    exact le_self_add

/-- At a matched donor `nBase R n = wBase n`, the native wall and repaired Wilken wall agree
exactly. -/
theorem donor_wall_eq_of_matched {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ)
    (hMatch : nBase R n = wBase n) :
    lhVal (wBase n) = (trackingPair [] (wBase n)).total :=
  matched_landmark_full_wall hR n hMatch

/-! ### 4. Unconditional Pointwise Bridge on the Finite-Arity Veblen / SVO / LVO Spine -/

private theorem relTowerID_one_eq_towerID_one :
    HeightRelBaseWilkenMuTower.relTowerID 1 1 = towerID 1 := by
  unfold HeightRelBaseWilkenMuTower.relTowerID
  rw [baseΩ_one, towerID_eq_thetaSup]

/-- `relLVO 1` equals `wBase 1 = donor 3 = Θ²₀(3)`. -/
theorem relLVO_one_eq_wBase_one : relLVO 1 = wBase 1 := by
  rw [relLVO_eq_bigTheta (.inl rfl), baseΩ_one]
  rfl

/-- Unconditional pointwise bridge across the entire finite-arity Veblen spine
`svoStep (k + 1)` (`k = 0` is `Γ₀`, `k = 1` is Ackermann `φ(1,0,0,0)`). -/
theorem svoStep_succ_bridge {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    let a := svoStep (k + 1)
    IsEps a ∧
    a < towerID 1 ∧
    kappaVal R a = a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = a ^ (a ^ (k : O)) * ω ∧
    a ^ (a ^ (k : O)) * ω ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ ξ ≤ muBase 1 a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a < nextEps a := by
  intro a
  have hEq : relSvoStep 1 (k + 1) = a := relSvoStep_base_one_eq (k + 1)
  have hSpec := relSvoStep_spec (.inl rfl) (k + 1)
  have hE : IsEps a := hEq ▸ hSpec.1
  have hBHO : a < towerID 1 := by
    have h := hSpec.2.2.2.1
    rw [hEq, relTowerID_one_eq_towerID_one] at h
    exact h
  have hMuEq : muBase 1 a = a ^ (a ^ (k : O)) * ω := by
    have h := (muBase_relSvoStep_succ (.inl rfl) k).2
    rwa [hEq] at h
  obtain ⟨_, _, hK, hKW, hMuLe, hMuLt, hNu, hLh⟩ := below_BHO_epsilon_bridge hR hBHO hE
  exact ⟨hE, hBHO, hK, hKW, hMuEq, hMuEq ▸ hMuLe, hMuLt, hNu, hLh⟩

/-- Unconditional pointwise bridge at the Small Veblen Ordinal `SVO = smallVeblenOrdinal`. -/
theorem smallVeblenOrdinal_bridge {R : Rows} (hR : presents (· ≤ 2) false R) :
    let a := smallVeblenOrdinal
    IsEps a ∧
    a < towerID 1 ∧
    kappaVal R a = a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = a ^ (a ^ (ω : O)) ∧
    a ^ (a ^ (ω : O)) ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ ξ ≤ muBase 1 a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a < nextEps a := by
  intro a
  have hEq : relSVO 1 = a := relSVO_base_one_eq
  have hSpec := relSVO_spec (.inl rfl)
  have hE : IsEps a := hEq ▸ hSpec.1
  have hBHO : a < towerID 1 := by
    have h := hSpec.2.2.1.trans hSpec.2.2.2.1
    rw [hEq, relTowerID_one_eq_towerID_one] at h
    exact h
  have hMuEq : muBase 1 a = a ^ (a ^ (ω : O)) := by
    have h := (muBase_relSVO (.inl rfl)).2
    rwa [hEq] at h
  obtain ⟨_, _, hK, hKW, hMuLe, hMuLt, hNu, hLh⟩ := below_BHO_epsilon_bridge hR hBHO hE
  exact ⟨hE, hBHO, hK, hKW, hMuEq, hMuEq ▸ hMuLe, hMuLt, hNu, hLh⟩

/-- Unconditional pointwise bridge at the Large Veblen Ordinal `LVO = relLVO 1 = wBase 1 = Θ²₀(3)`,
including the exact repaired Wilken wall and native wall lower bound. -/
theorem largeVeblenOrdinal_bridge {R : Rows} (hR : presents (· ≤ 2) false R) :
    let a := relLVO 1
    a = wBase 1 ∧
    IsEps a ∧
    a < towerID 1 ∧
    nBase R 1 ≤ a ∧
    kappaVal R a = a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = a ^ (a ^ a) * ω ∧
    a ^ (a ^ a) * ω ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ ξ ≤ muBase 1 a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    (trackingPair [] a).total = nuVal R a (a ^ (a ^ a) * ω) + leastRack a 2 ∧
    (trackingPair [] a).total ≤ lhVal a ∧
    lhVal a < nextEps a := by
  intro a
  have hW1 : a = wBase 1 := relLVO_one_eq_wBase_one
  have hSpec := relLVO_spec (.inl rfl)
  have hE : IsEps a := hSpec.1
  have hBHO : a < towerID 1 := by
    have h := hSpec.2.2.1
    rwa [relTowerID_one_eq_towerID_one] at h
  have hMuEq : muBase 1 a = a ^ (a ^ a) * ω := (muBase_relLVO (.inl rfl)).2
  obtain ⟨_, _, hK, hKW, hMuLe, hMuLt, hNu, hLh⟩ := below_BHO_epsilon_bridge hR hBHO hE
  have hWallEq : (trackingPair [] a).total = nuVal R a (a ^ (a ^ a) * ω) + leastRack a 2 := by
    have h := donor_repaired_wall_eq hR 1
    dsimp only at h
    rw [← hW1] at h
    have hFan : fanCut a 1 = a ^ (a ^ a) * ω := by
      have hT := wilken_fan_threshold_at_donor 1
      change muBase 1 (wBase 1) = fanCut (wBase 1) 1 at hT
      rw [← hW1] at hT
      exact hT.symm.trans hMuEq
    rwa [hFan] at h
  have hWallLe : (trackingPair [] a).total ≤ lhVal a := by
    have h := (donor_repaired_wall_le_native hR 1).1
    rwa [← hW1] at h
  exact ⟨hW1, hE, hBHO, hW1.symm ▸ a1_le_LVO hR, hK, hKW, hMuEq, hMuEq ▸ hMuLe, hMuLt, hNu,
    hWallEq, hWallLe, hLh⟩

/-! ### 5. `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmegaMul5 : NONote := ⟨.oadd nOne.val 5 .zero, by decide⟩
private def nPowOmegaMul5 : NONote := ⟨.oadd nOmegaMul5.val 1 .zero, by decide⟩
private def nPowOmegaMul5End : NONote :=
  ⟨.oadd nOmegaMul5.val 1 (.oadd nOne.val 5 nOne.val), by decide⟩
private def nPowOmegaMul5Past : NONote :=
  ⟨.oadd nOmegaMul5.val 1 (.oadd nOne.val 5 nTwo.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω · 5)) = ω ^ (ω · 5) + ω · 5 + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaMul5 :
    endpoint nPowOmegaMul5.val = nPowOmegaMul5End.val := by decide

theorem r1calc_interval_omegaPowOmegaMul5_at_wall :
    intervalCheck nPowOmegaMul5 nPowOmegaMul5End = true := by decide

theorem r1calc_interval_omegaPowOmegaMul5_past_wall :
    intervalCheck nPowOmegaMul5 nPowOmegaMul5Past = false := by decide

end R1CalculatorChecks

end

end LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower

#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.muBase_le_muVal_of_lt_BHO
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.below_BHO_epsilon_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.nBase_le_wBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.a1_le_LVO
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.paired_fan_landmarks_dichotomy
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.second_landmark_vs_LVO_dichotomy
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.donor_is_fanHost
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.nBase_overtakes_wBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.nBase_sup_eq_wBase_sup
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.donor_repaired_wall_eq
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.donor_repaired_wall_le_native
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.donor_wall_eq_of_matched
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.relLVO_one_eq_wBase_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.svoStep_succ_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.smallVeblenOrdinal_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.largeVeblenOrdinal_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.r1calc_endpoint_omegaPowOmegaMul5
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.r1calc_interval_omegaPowOmegaMul5_at_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower.r1calc_interval_omegaPowOmegaMul5_past_wall
