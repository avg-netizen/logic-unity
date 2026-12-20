import LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls
import LogicUnity.CrossRepo.WilkenBridgeHigherTowerBands
import LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand
import LogicUnity.CrossRepo.WilkenBridgeGlobalNextEpsHigherTower
import LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand
import LogicUnity.CrossRepo.WilkenBridgeSuccEpsAndE4Walls
import LogicUnity.CrossRepo.WilkenBridgeFirstBandLimitWalls
import LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero
import LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand
import LogicUnity.CrossRepo.HeightRichTowerBands
import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import LogicUnity.CrossRepo.DotWilkenHeightMaxMuTower
import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
import LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
import LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
import R1Calculator

/-!
# WILKEN-BRIDGE: Exact 2D Iterated-`alphaPlus` Tower Grid (`alphaPlusTower n k`),
All-Grid `muBase`/`lambdaOp`/Repaired-Wilken Walls, and Post-Grid First-Band Dichotomy

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

Generalizes the `k = 0` tower-wall and higher-tower-band bridge (`WilkenBridgeHigherTowerWalls`
and `WilkenBridgeHigherTowerBands`) to the entire 2D iterated-`alphaPlus` grid
`alphaPlusTower n k := (alphaPlus stdΩ)^[k] (towerID n) = thetaLim stdΩ 0 (nest stdΩ (n + 1) 1 + k)`
(`∀ n k : ℕ`).

## Main Results

1. **2D Grid Geometry, Trivial Localization, and Repaired-Wilken `κ`-Fixity (`Section 1`):**
   - `alphaPlusTower_eq_thetaLim`: `alphaPlusTower n k = thetaLim stdΩ 0 (nest stdΩ (n + 1) 1 + (k : O))`.
   - `alphaPlusTower_strictMono_right`, `alphaPlusTower_lt_towerID_succ`, `alphaPlusTower_lt_oneInf`:
     `towerID n ≤ alphaPlusTower n k < alphaPlusTower n (k + 1) < towerID (n + 1) < oneInf stdΩ`.
   - `arg0_alphaPlusTower`, `isEps_alphaPlusTower`, `alphaPlusTower_isTheta0`,
     `locLen_alphaPlusTower_eq_one`, `tsExt_alphaPlusTower`, `eval_singleton_alphaPlusTower`,
     `fixedOps_kappa_alphaPlusTower`: every grid node has localization length `1`, singleton
     tracking sequence, and `fixedOps.kappa [] (alphaPlusTower n k) = alphaPlusTower n k`.

2. **Exact `argD`, `argE`, `zetaDeg`, `muBase 1`, and `lambdaOp` on the Entire 2D Grid (`Section 2`):**
   - `argD_alphaPlusTower`, `argE_alphaPlusTower`, `zetaDeg_alphaPlusTower`:
     `argD stdΩ (alphaPlusTower n k) = nest stdΩ (n + 1) 1`,
     `argE stdΩ (alphaPlusTower n k) = (k : O)`, and `zetaDeg stdΩ (alphaPlusTower n k) = 0`.
   - `muBase_one_alphaPlusTower_zero` & `lambdaOp_alphaPlusTower_zero`:
     at `n = 0`, `muBase 1 (alphaPlusTower 0 k) = ω` and
     `lambdaOp stdΩ (baseΩ a) a = a`.
   - `muBase_one_alphaPlusTower_succ` & `lambdaOp_alphaPlusTower_succ`:
     at `n + 1`, `muBase 1 (alphaPlusTower (n + 1) k) = nest (baseΩ a) (n + 1) 0`
     (hence `= nextEps a` at `n = 0`, the entire `BHO` `alphaPlus`-orbit) and
     `lambdaOp stdΩ (baseΩ a) a = muBase 1 a`.

3. **Exact `μ`-Descent Chain & Closed-Form Repaired-Wilken Global Wall on the Entire 2D Grid (`Section 3`):**
   - `alphaPlusRef n k` and `alphaPlusTip n k`: exact descent chain and bottom tip for every `(n, k)`,
     with `alphaPlusTip 0 k = alphaPlusTower 0 k`,
     `alphaPlusTip 1 k = nextEps (alphaPlusTower 1 k)`, and
     `alphaPlusTip (n + 1) k = towerTip (alphaPlusTower (n + 1) k) n`.
   - `eval_alphaPlusRef_take_eq_last` & `eval_alphaPlusRef_omega`: exact `eval` and `tsExt`
     along every prefix of `alphaPlusRef n k` and on `alphaPlusRef n k ++ [ω]`.
   - `repaired_alphaPlusTower_trackingPair_exact` & `repaired_alphaPlusTower_global_wall_exact`:
     for EVERY `n, k : ℕ`,
     `trackingPair [] (alphaPlusTower n k) = (alphaPlusTower n k, alphaPlusTip n k * ω + alphaPlusTip n k)`
     and
     `(trackingPair [] (alphaPlusTower n k)).total = alphaPlusTip n k * ω + alphaPlusTip n k`,
     strictly confined in `(alphaPlusTower n k, alphaPlusTower n (k + 1))`.

4. **All-Grid `muBase 1` Barriers, Repaired-Wilken `κ`-Jumps, and Post-Grid First-Band Dichotomy (`Section 4`):**
   - `muBase_one_lt_alphaPlusTower`: `∀ b < alphaPlusTower n k`, `IsEps b → muBase 1 b < alphaPlusTower n k`.
   - `repaired_kappa_jump_in_alphaPlus_band`: for every `e ∈ (alphaPlusTower n k, alphaPlusTower n (k + 1))`,
     `(trackingPair [] (alphaPlusTower n k)).total < fixedOps.kappa [] e < alphaPlusTower n (k + 1)`.
   - `alphaPlusTower_succ_postBand_hyp`: `stdΩ 1 * 2 + a ≤ arg0 stdΩ a` and
     `postPhiTwo a = relPhiTwo a` for every `a = alphaPlusTower (n + 1) k`.
   - **Dichotomy across the first post-grid Veblen band `(a, postPhiTwo a]`:**
     - **Level `n = 1` (`BHO` `alphaPlus`-orbit, `a = alphaPlusTower 1 k`):**
       `bhoOrbit_firstBand_kappa_identity_and_wall`: for every `0 < η < postPhiTwo a` at
       `e := postEps a η`, `tsBase 1 e = [e]`, `fixedOps.kappa [] e = e`, `muBase 1 e = ω`,
       and `(trackingPair [] e).total = e * (ω + 1) + (trackingPair [] (logend η)).total`.
     - **Levels `n ≥ 2` (`a = alphaPlusTower (n + 2) k`):**
       `higherGrid_firstBand_tsBase`, `higherGrid_firstBand_repaired_wall`, and
       `higherGrid_nextEps_orbit_full_bridge`: for every `e ∈ (a, postPhiTwo a]`,
       `tsBase 1 e = [a, e]`, `tsExt e = [a, e]`, `tsBase a e = [e]`,
       `(trackingPair [] a).total < fixedOps.kappa [] e < alphaPlusTower (n + 2) (k + 1)`,
       exact repaired-Wilken wall at every `postEps a η`, and full 4-way native/repaired-Wilken
       equivalence on every `nextEps^[j + 1] (alphaPlusTower (n + 2) k)`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 5`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeAlphaPlusTowerGrid

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenHeight (towerID towerID_eq_thetaSup towerID_lt_W)
open DotWilkenHeightTowerDescent
  (muTowerReference muTowerReference_length muTowerReference_valid nest_epsilon_generic
   prepend_mu_reference chi_nest_zero iota_nest_shift_rel)
open HeightTowerLocChains
  (Omega_le_nest nest_lt_thetaLimSup thetaSup_eq_thetaLim_nest arg0_thetaSup
   not_sub_nest_of_lt_Omega_one one_lt_thetaSup)
open HeightRichTowerBands
  (nest_one_lt_succ tsExt_and_eval_of_locLen_one)
open HeightRichWilkenMuTowerExact (nest_baseΩ_one_eq_nextEps)
open HeightRelBaseWilkenMuTower (relTowerID relTowerID_zero_of_eps)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open RnCarlsonRow2Recurrence (muVal nuVal lh2)
open RnKappaRecursion (kappaVal lhVal)
open DotWilkenBridgePrincipalGridBound (first_sector_fixed_kappa_eval)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula)
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor singletonScope)
open DotWilkenBridgeArithmetic (muBase_one_nextEps)
open Wilken2021W25Evaluator (repaired_thm336)
open Wilken2021W26PrincipalComponents (eval nuPrincipal)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W89PrincipalGridRecognition (tracking_prefix_ts)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W162PrincipalKappaPruning (activeCut evalCut repaired_principal_cut)
open Wilken2021W177CriticalKappaEvaluation (local_kappa_at_stack_base tracking_pair_from_state)
open WilkenBridgeHigherTowerWalls
  (towerTip towerTip_isEps towerTip_lt_infOp towerTip_gt_base
   nest_lt_infOp
   muBase_nest_one lambdaOp_nest_one muBase_nest_succ_succ lambdaOp_nest_succ_succ
   eval_singleton_chain muTowerReference_props
   muTowerReference_ne_nil muTowerReference_getLast)
open WilkenBridgeHigherTowerBands
  (postPhiTwo_eq_relPhiTwo repaired_wall_of_mu_omega_add_tail)
open WilkenBridgeGlobalSuccAndPostBHOBand
  (global_nextEps_four_way_equivalence)
open WilkenBridgeGlobalNextEpsHigherTower
  (lambdaOp_nextEps_eq global_nextEps_mu_bridge fixedOps_nu_eps_nat fixedOps_nu_eps_omega
   global_nextEps_nu_iff_kappa)
open WilkenBridgeSuccEpsAndE4Walls (native_wall_nextEps_all_A)
open WilkenBridgeRelativeFirstBand (relPhiTwo relEpsAbove)
open WilkenBridgeRelativeGammaZero (relGammaZero relGammaZero_spec)
open WilkenBridgePostFixedVeblenBand
  (postEps postPhiTwo postEps_zero postEps_add_one postEps_strictMono
   postEps_isEps lt_postEps postEps_nat postPhiTwo_spec postPhiTwo_isLeast_fixed_point
   muBase_postFirstBand muBase_eq_omega_in_postBand lambdaOp_postFirstBand)

noncomputable section
set_option maxHeartbeats 2000000

local notation "Ω₁" => stdΩ 1

/-! ### Section 1: 2D Iterated-`alphaPlus` Tower Grid, Trivial Localization & Repaired `κ`-Fixity -/

section GridLocalization

/-- The 2D iterated-`alphaPlus` tower grid:
`alphaPlusTower n k := (alphaPlus stdΩ)^[k] (towerID n)`. -/
def alphaPlusTower (n k : ℕ) : O :=
  (alphaPlus stdΩ)^[k] (towerID n)

theorem alphaPlusTower_zero (n : ℕ) : alphaPlusTower n 0 = towerID n := rfl

theorem alphaPlusTower_succ (n k : ℕ) :
    alphaPlusTower n (k + 1) = alphaPlus stdΩ (alphaPlusTower n k) :=
  Function.iterate_succ_apply' (alphaPlus stdΩ) k (towerID n)

/-- `nest stdΩ (n + 1) 1 + (k : O) < nest stdΩ (n + 2) 1` for all `n, k : ℕ`. -/
theorem nest_one_add_nat_lt_succ (n k : ℕ) :
    nest stdΩ (n + 1) 1 + (k : O) < nest stdΩ (n + 2) 1 := by
  have hep : IsEps (nest stdΩ (n + 2) 1) := (nest_epsilon_generic stdLadder (by omega)).1
  have hpos : (0 : O) < nest stdΩ (n + 2) 1 := (stdLadder.pos 1).trans_le Omega_le_nest
  have hlim : Order.IsSuccLimit (nest stdΩ (n + 2) 1) := by
    rw [← hep]
    exact isSuccLimit_opow_left isSuccLimit_omega0 hpos.ne'
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, add_zero] using nest_one_lt_succ n
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact hlim.add_one_lt ih

/-- `nest stdΩ (n + 1) 1 + (k : O) < thetaLimSup stdΩ 1` for all `n, k : ℕ`. -/
theorem nest_one_add_nat_lt_thetaLimSup (n k : ℕ) :
    nest stdΩ (n + 1) 1 + (k : O) < thetaLimSup stdΩ 1 :=
  (nest_one_add_nat_lt_succ n k).trans (nest_lt_thetaLimSup (by omega))

/-- Exact `thetaLim` formula on the entire 2D grid:
`alphaPlusTower n k = thetaLim stdΩ 0 (nest stdΩ (n + 1) 1 + (k : O))`. -/
theorem alphaPlusTower_eq_thetaLim (n k : ℕ) :
    alphaPlusTower n k = thetaLim stdΩ 0 (nest stdΩ (n + 1) 1 + (k : O)) := by
  induction k with
  | zero =>
    rw [alphaPlusTower_zero, Nat.cast_zero, add_zero, towerID_eq_thetaSup,
      thetaSup_eq_thetaLim_nest]
  | succ k ih =>
    rw [alphaPlusTower_succ, alphaPlus, ih,
      arg0_thetaLim stdLadder (nest_one_add_nat_lt_thetaLimSup n k), add_assoc, Nat.cast_succ]

/-- Exact `arg0` on the entire 2D grid:
`arg0 stdΩ (alphaPlusTower n k) = nest stdΩ (n + 1) 1 + (k : O)`. -/
theorem arg0_alphaPlusTower (n k : ℕ) :
    arg0 stdΩ (alphaPlusTower n k) = nest stdΩ (n + 1) 1 + (k : O) := by
  rw [alphaPlusTower_eq_thetaLim]
  exact arg0_thetaLim stdLadder (nest_one_add_nat_lt_thetaLimSup n k)

private theorem TLim_one_nat (k : ℕ) : TLim stdΩ 1 (k : O) :=
  .lowΩ ((natCast_lt_omega0 k).trans (omega0_lt_Omega_succ stdLadder))

private theorem starLim_zero_nat_le (k : ℕ) : starLim stdΩ 0 (k : O) ≤ (k : O) :=
  starLim_le_self stdLadder (TLim_one_nat k)
    ((natCast_lt_omega0 k).trans (omega0_lt_Omega_succ stdLadder))

/-- `alphaPlusTower n k < towerID (n + 1)` for all `n, k : ℕ`. -/
theorem alphaPlusTower_lt_towerID_succ (n k : ℕ) :
    alphaPlusTower n k < towerID (n + 1) := by
  rw [alphaPlusTower_eq_thetaLim, towerID_eq_thetaSup, thetaSup_eq_thetaLim_nest]
  refine (thetaLim_lt_thetaLim_iff stdLadder (nest_one_add_nat_lt_thetaLimSup n k)
    (nest_lt_thetaLimSup (by omega))).2 (Or.inl ⟨nest_one_add_nat_lt_succ n k, ?_⟩)
  have hT_nest : TLim stdΩ 1 (nest stdΩ (n + 1) 1) := by
    have hspec : TLim stdΩ 0 (nest stdΩ (n + 1) 1) := by
      simpa [arg0_thetaSup] using ((HeightTowerLocChains.thetaSup_isTheta0 n).spec stdLadder).2.1
    exact TLim_mono stdLadder hspec 1 (by decide)
  have hstar_add : starLim stdΩ 0 (nest stdΩ (n + 1) 1 + (k : O)) ≤
      max (starLim stdΩ 0 (nest stdΩ (n + 1) 1)) (starLim stdΩ 0 (k : O)) :=
    starLim_add_le stdLadder hT_nest (TLim_one_nat k)
  have h1 : starLim stdΩ 0 (nest stdΩ (n + 1) 1) < thetaLim stdΩ 0 (nest stdΩ (n + 2) 1) := by
    have hs := starLim_lt_thetaLim stdLadder (m := 0)
      (nest_lt_thetaLimSup (n := n + 1) (m := 1) (by omega))
    rw [← thetaSup_eq_thetaLim_nest n] at hs
    rw [← thetaSup_eq_thetaLim_nest (n + 1)]
    exact hs.trans (thetaSup_lt_succ stdLadder (Nat.succ_pos n))
  have h2 : starLim stdΩ 0 (k : O) < thetaLim stdΩ 0 (nest stdΩ (n + 2) 1) := by
    rw [← thetaSup_eq_thetaLim_nest (n + 1)]
    have hk_lt_w : (k : O) < ω := natCast_lt_omega0 k
    have hw_le : (ω : O) ≤ thetaSup stdΩ (n + 2) 0 :=
      omega0_le_of_opow_self (HeightTowerLocChains.isEps_thetaSup (n + 1))
    exact (starLim_zero_nat_le k).trans_lt (hk_lt_w.trans_le hw_le)
  exact hstar_add.trans_lt (max_lt h1 h2)

/-- `alphaPlusTower n k < oneInf stdΩ` for all `n, k : ℕ`. -/
theorem alphaPlusTower_lt_oneInf (n k : ℕ) : alphaPlusTower n k < oneInf stdΩ :=
  (alphaPlusTower_lt_towerID_succ n k).trans (towerID_lt_W (n + 1))

/-- Every `alphaPlusTower n k` is an epsilon number (`ω ^ x = x`). -/
theorem isEps_alphaPlusTower (n k : ℕ) : IsEps (alphaPlusTower n k) := by
  rw [alphaPlusTower_eq_thetaLim]
  have hge : Ω₁ ≤ nest stdΩ (n + 1) 1 + (k : O) := Omega_le_nest.trans le_self_add
  exact ((thetaLim_epsilon_iff stdLadder (nest_one_add_nat_lt_thetaLimSup n k)).2 hge).1

/-- Every `alphaPlusTower n k` is a `thetaLim`-principal ordinal below `Ω₁`. -/
theorem alphaPlusTower_isTheta0 (n k : ℕ) : IsTheta0 stdΩ (alphaPlusTower n k) := by
  have hlt1 : alphaPlusTower n k < Ω₁ :=
    (alphaPlusTower_lt_oneInf n k).trans (oneInf_lt stdLadder)
  have hT : TLim stdΩ 0 (alphaPlusTower n k) :=
    (TLim_zero_iff_lt_oneInf stdLadder hlt1).2 (alphaPlusTower_lt_oneInf n k)
  have hP : IsPrincipal (· + ·) (alphaPlusTower n k) :=
    principal_of_eps (isEps_alphaPlusTower n k)
  have hge : stdΩ 0 ≤ alphaPlusTower n k :=
    stdΩ_zero ▸ (one_lt_of_eps (isEps_alphaPlusTower n k)).le
  exact ⟨hT, hP, hge, hlt1⟩

/-- Strict monotonicity in `k`: `alphaPlusTower n k < alphaPlusTower n (k + 1)`. -/
theorem alphaPlusTower_lt_succ_right (n k : ℕ) :
    alphaPlusTower n k < alphaPlusTower n (k + 1) := by
  rw [alphaPlusTower_succ]
  exact (lt_alphaPlus stdLadder (alphaPlusTower_isTheta0 n k)).1

theorem alphaPlusTower_strictMono_right (n : ℕ) : StrictMono (alphaPlusTower n) :=
  strictMono_nat_of_lt_succ (alphaPlusTower_lt_succ_right n)

theorem towerID_le_alphaPlusTower (n k : ℕ) : towerID n ≤ alphaPlusTower n k := by
  rw [← alphaPlusTower_zero n]
  exact (alphaPlusTower_strictMono_right n).monotone (Nat.zero_le k)

private theorem not_sub_zero_pos {γ : O} (hγ : 0 < γ) : ¬ Sub stdΩ 0 γ 0 := by
  intro h
  have hle : ∀ x, Sub stdΩ 0 γ x → x = 0 → γ ≤ 0 := by
    intro x hs
    induction hs with
    | refl => intro hx; exact hx.le
    | summand he _ _ _ =>
      intro hx
      subst hx
      exact absurd (summand_le he) (not_le.2 (Ordinal.opow_pos _ omega0_pos))
    | app _ _ _ _ =>
      intro hx
      exact absurd hx (thetaLim_pos stdLadder _ _).ne'
  exact hγ.not_ge (hle 0 h rfl)

private theorem not_sub_one_of_one_lt {γ : O} (hγ : 1 < γ) : ¬ Sub stdΩ 0 γ 1 := by
  intro h
  have h1 : thetaLim stdΩ 0 0 = 1 := (thetaLim_zero stdLadder 0).trans stdΩ_zero
  rw [← h1] at h
  have h0dom : (0 : O) < thetaLimSup stdΩ 1 :=
    (stdLadder.pos 1).trans (Omega_lt_thetaLimSup stdLadder 0)
  rcases Sub.app_cases stdLadder h h0dom with rfl | ⟨_, hs0⟩
  · exact hγ.ne h1.symm
  · exact not_sub_zero_pos (zero_lt_one.trans hγ) hs0

private theorem not_sub_nat_of_principal_gt_one {γ : O} (hγP : IsPrincipal (· + ·) γ)
    (hγ : 1 < γ) (k : ℕ) : ¬ Sub stdΩ 0 γ (k : O) := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero] using not_sub_zero_pos (zero_lt_one.trans hγ)
  | succ k ih =>
    intro h
    rw [Nat.cast_succ] at h
    rcases Sub.add_cases stdLadder h with heq | hs1 | hs2
    · cases k with
      | zero =>
        rw [Nat.cast_zero, zero_add] at heq
        exact hγ.ne heq.symm
      | succ k' =>
        have hk_lt : ((k' + 1 : ℕ) : O) < ((k' + 1 : ℕ) : O) + 1 := Order.lt_succ _
        have h1_lt : (1 : O) < ((k' + 1 : ℕ) : O) + 1 := by
          have h1_le : (1 : O) ≤ ((k' + 1 : ℕ) : O) := by
            have : (1 : ℕ) ≤ k' + 1 := by omega
            exact_mod_cast this
          exact h1_le.trans_lt hk_lt
        have hlt := hγP (heq.symm ▸ hk_lt) (heq.symm ▸ h1_lt)
        exact lt_irrefl _ (heq ▸ hlt)
    · exact ih hs1
    · exact not_sub_one_of_one_lt hγ hs2

/-- Every `alphaPlusTower n k` has Wilken localization length `1`. -/
theorem locLen_alphaPlusTower_eq_one (n k : ℕ) :
    locLen stdΩ (alphaPlusTower n k) = 1 := by
  set b := alphaPlusTower n k with hb_def
  have hT0 : IsTheta0 stdΩ b := alphaPlusTower_isTheta0 n k
  have hb1 : (1 : O) < b := one_lt_of_eps (isEps_alphaPlusTower n k)
  have hL0 : loc stdΩ b 0 < b := by rw [loc_zero, stdΩ_zero]; exact hb1
  have hL1 : loc stdΩ b 1 = b := by
    rw [loc_succ_of_lt hL0]
    obtain ⟨⟨hsub, hP, _, hlt1⟩, hgt, _⟩ := locNext_spec stdLadder hT0 hL0
    have hgt1 : (1 : O) < locNext stdΩ b (loc stdΩ b 0) := by
      simpa [loc_zero, stdΩ_zero] using hgt
    have hsub' : Sub stdΩ 0 (locNext stdΩ b (loc stdΩ b 0))
        (thetaLim stdΩ 0 (nest stdΩ (n + 1) 1 + (k : O))) := by
      simpa only [hb_def, alphaPlusTower_eq_thetaLim] using hsub
    rcases Sub.app_cases stdLadder hsub' (nest_one_add_nat_lt_thetaLimSup n k) with heq | ⟨_, hs'⟩
    · exact heq.trans (alphaPlusTower_eq_thetaLim n k).symm
    · exfalso
      rcases Sub.add_cases stdLadder hs' with heq | hs1 | hs2
      · have hge : Ω₁ ≤ nest stdΩ (n + 1) 1 + (k : O) := Omega_le_nest.trans le_self_add
        exact hlt1.not_ge (heq ▸ hge)
      · exact not_sub_nest_of_lt_Omega_one (by omega) (by omega)
          (zero_lt_one.trans hgt1) hlt1 hs1
      · exact not_sub_nat_of_principal_gt_one hP hgt1 k hs2
  have hle : locLen stdΩ b ≤ 1 := Nat.sInf_le hL1
  have hne : locLen stdΩ b ≠ 0 := by
    intro h0
    have hloc := loc_locLen stdLadder hT0
    rw [h0] at hloc
    exact hL0.ne hloc
  omega

theorem tsExt_alphaPlusTower (n k : ℕ) :
    tsExt (alphaPlusTower n k) = [alphaPlusTower n k] :=
  (tsExt_and_eval_of_locLen_one (isEps_alphaPlusTower n k) (alphaPlusTower_lt_oneInf n k)
    (locLen_alphaPlusTower_eq_one n k)).1

theorem eval_singleton_alphaPlusTower (n k : ℕ) :
    eval [alphaPlusTower n k] = alphaPlusTower n k :=
  (tsExt_and_eval_of_locLen_one (isEps_alphaPlusTower n k) (alphaPlusTower_lt_oneInf n k)
    (locLen_alphaPlusTower_eq_one n k)).2

theorem tsBase_one_alphaPlusTower (n k : ℕ) :
    tsBase 1 (alphaPlusTower n k) = [alphaPlusTower n k] := by
  have haI : alphaPlusTower n k < infOp 1 := infOp_one.symm ▸ alphaPlusTower_lt_oneInf n k
  have hseg : upsilonSeg (alphaPlusTower n k) = (0, 0) :=
    upsilonSeg_eq_zero_iff.2 (haI.trans_eq upsilon_one.symm)
  have hts := tsExt_alphaPlusTower n k
  simpa [tsExt, hseg, upsilon_zero, tsBase] using hts

/-- Repaired-Wilken `fixedOps.kappa []` fixes every `alphaPlusTower n k`. -/
theorem fixedOps_kappa_alphaPlusTower (n k : ℕ) :
    fixedOps.kappa [] (alphaPlusTower n k) = alphaPlusTower n k := by
  have hep := isEps_alphaPlusTower n k
  have hi : alphaPlusTower n k < infOp 1 := infOp_one.symm ▸ alphaPlusTower_lt_oneInf n k
  rw [first_sector_fixed_kappa_eval (epsP₁₉ hep) hi]
  exact eval_singleton_alphaPlusTower n k

end GridLocalization

/-! ### Section 2: Exact `argD`, `argE`, `zetaDeg`, `muBase 1`, and `lambdaOp` on the Entire 2D Grid -/

section GridMuLambda

private theorem nest_one_dvd_Omega1 (n : ℕ) : Ω₁ ∣ nest stdΩ (n + 1) 1 := by
  have hP : IsPrincipal (· + ·) (nest stdΩ (n + 1) 1) := by
    rw [nest]
    split_ifs <;> exact thetaLim_principal stdLadder _ _
  have hge : Ω₁ ≤ nest stdΩ (n + 1) 1 := Omega_le_nest
  exact principal_dvd_of_le (stdLadder.principal 1) (stdLadder.pos 1).ne'
    hP ((stdLadder.pos 1).trans_le hge).ne' hge

/-- Exact `argD` and `argE` on the entire 2D grid:
`argD stdΩ (alphaPlusTower n k) = nest stdΩ (n + 1) 1` and
`argE stdΩ (alphaPlusTower n k) = (k : O)`. -/
theorem argD_and_argE_alphaPlusTower (n k : ℕ) :
    argD stdΩ (alphaPlusTower n k) = nest stdΩ (n + 1) 1 ∧
    argE stdΩ (alphaPlusTower n k) = (k : O) := by
  have hk_lt : (k : O) < Ω₁ := (natCast_lt_omega0 k).trans (omega0_lt_Omega_succ stdLadder)
  have hsplit := lvl_split stdLadder (nest_one_dvd_Omega1 n) hk_lt
  refine ⟨?_, ?_⟩
  · unfold argD
    rw [arg0_alphaPlusTower]
    exact hsplit.1
  · unfold argE
    rw [arg0_alphaPlusTower]
    exact hsplit.2

theorem argD_alphaPlusTower (n k : ℕ) :
    argD stdΩ (alphaPlusTower n k) = nest stdΩ (n + 1) 1 :=
  (argD_and_argE_alphaPlusTower n k).1

theorem argE_alphaPlusTower (n k : ℕ) :
    argE stdΩ (alphaPlusTower n k) = (k : O) :=
  (argD_and_argE_alphaPlusTower n k).2

theorem argD_alphaPlusTower_ne_zero (n k : ℕ) :
    argD stdΩ (alphaPlusTower n k) ≠ 0 := by
  rw [argD_alphaPlusTower]
  exact ((stdLadder.pos 1).trans_le Omega_le_nest).ne'

private theorem logend_nat (k : ℕ) : logend (k : O) = 0 := by
  cases k with
  | zero => simp [logend]
  | succ k' =>
    have hne : ((k' + 1 : ℕ) : O) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k'
    have hlt_w : ((k' + 1 : ℕ) : O) < ω := natCast_lt_omega0 (k' + 1)
    by_contra h0
    have h1 : (1 : O) ≤ logend ((k' + 1 : ℕ) : O) := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0)
    have hle : (ω : O) ^ logend ((k' + 1 : ℕ) : O) ≤ ((k' + 1 : ℕ) : O) := by
      rw [opow_logend hne]
      conv_rhs => rw [(lastSplit_spec hne).1]
      exact le_add_self
    have hw_le : (ω : O) ≤ ((k' + 1 : ℕ) : O) := by
      simpa only [Ordinal.opow_one] using
        ((Ordinal.isNormal_opow one_lt_omega0).monotone h1).trans hle
    exact hlt_w.not_ge hw_le

/-- `zetaDeg stdΩ (alphaPlusTower n k) = 0` for all `n, k : ℕ`. -/
theorem zetaDeg_alphaPlusTower (n k : ℕ) :
    zetaDeg stdΩ (alphaPlusTower n k) = 0 := by
  unfold zetaDeg
  rw [argE_alphaPlusTower]
  split_ifs
  · rfl
  · exact logend_nat k

/-- At `n = 0` (`alphaPlusTower 0 k = ε_k`): `muBase 1 (alphaPlusTower 0 k) = ω`. -/
theorem muBase_one_alphaPlusTower_zero (k : ℕ) :
    muBase 1 (alphaPlusTower 0 k) = ω := by
  set a := alphaPlusTower 0 k
  have ha_eps : IsEps a := isEps_alphaPlusTower 0 k
  have ha_inf : a < oneInf stdΩ := alphaPlusTower_lt_oneInf 0 k
  let M := baseLadder (.inr ha_eps)
  have h11 : nest stdΩ 1 1 = Ω₁ := by
    rw [nest, if_neg (lt_irrefl _)]
    exact thetaLim_zero stdLadder 1
  have hD : argD stdΩ a = Ω₁ * (0 + (1 : ℕ)) := by
    rw [argD_alphaPlusTower, h11, zero_add, Nat.cast_one, mul_one]
  have hI0 : iotaT stdΩ (baseΩ a) 0 = 0 :=
    iotaT_eq stdLadder M (by simpa only [baseΩ_zero] using ha_inf) (IT.zero M)
  change muOp (baseΩ 1) (baseΩ a) a = ω
  rw [baseΩ_one, muOp_eq stdLadder (dvd_zero (ω : O)) hD, hI0,
    chi_of_lt M.zero_pos]
  simp

/-- At `n = 0`: `lambdaOp stdΩ (baseΩ (alphaPlusTower 0 k)) (alphaPlusTower 0 k) = alphaPlusTower 0 k`. -/
theorem lambdaOp_alphaPlusTower_zero (k : ℕ) :
    let a := alphaPlusTower 0 k
    lambdaOp stdΩ (baseΩ a) a = a := by
  intro a
  have ha_eps : IsEps a := isEps_alphaPlusTower 0 k
  let M := baseLadder (.inr ha_eps)
  have hT0 : IsTheta0 stdΩ a := alphaPlusTower_isTheta0 0 k
  have hD : argD stdΩ a ≠ 0 := argD_alphaPlusTower_ne_zero 0 k
  have hz : zetaDeg stdΩ a = 0 := zetaDeg_alphaPlusTower 0 k
  have hlogw : logend (ω : O) = 1 := by
    have E := opow_logend_of_principal isPrincipal_add_omega0 omega0_ne_zero
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective (E.trans (opow_one ω).symm)
  have hch : chi (baseΩ a) (limPart (logend (ω : O))) = 0 := by
    rw [hlogw]
    have hp : limPart (1 : O) = 0 := by
      unfold limPart
      rw [Ordinal.div_eq_zero_of_lt one_lt_omega0, mul_zero]
    rw [hp]
    exact chi_of_lt (M.pos 0)
  have h314 := (lemma_3_14a stdLadder M (baseΩ_zero a) hT0 hD).2
  have hmu : muOp stdΩ (baseΩ a) a = ω := by
    simpa only [muBase, baseΩ_one] using muBase_one_alphaPlusTower_zero k
  rw [hmu, rhoOp_of_chi_zero hch, hlogw, baseΩ_zero, mul_one, hz, add_zero] at h314
  exact h314

/-- At `n + 1`: `muBase 1 (alphaPlusTower (n + 1) k) = nest (baseΩ (alphaPlusTower (n + 1) k)) (n + 1) 0`. -/
theorem muBase_one_alphaPlusTower_succ (n k : ℕ) :
    let a := alphaPlusTower (n + 1) k
    muBase 1 a = nest (baseΩ a) (n + 1) 0 := by
  intro a
  have ha_eps : IsEps a := isEps_alphaPlusTower (n + 1) k
  have ha_inf : a < oneInf stdΩ := alphaPlusTower_lt_oneInf (n + 1) k
  let M := baseLadder (.inr ha_eps)
  let x := nest stdΩ (n + 2) 1
  let y := nest (baseΩ a) (n + 1) 0
  have xE : IsEps x := (nest_epsilon_generic stdLadder (by omega : 1 < n + 2)).1
  have xL : Ω₁ < x := (nest_epsilon_generic stdLadder (by omega : 1 < n + 2)).2
  have yE : IsEps y := (nest_epsilon_generic M (by omega : 0 < n + 1)).1
  have hAD : argD stdΩ a = x := argD_alphaPlusTower (n + 1) k
  obtain ⟨s, hI⟩ := iota_nest_shift_rel stdLadder M (n + 1) 0
  have hIt : iotaT stdΩ (baseΩ a) x = y := by
    simp only [Nat.zero_add] at hI
    exact iotaT_eq stdLadder M (by simpa only [baseΩ_zero] using ha_inf) hI
  have habsorb : Ω₁ * x = x := by
    obtain ⟨b, hb⟩ := RnCarlsonRecurrence.addIndecomp_iff_exists_opow.1
      ⟨stdLadder.pos 1, fun s h => (stdLadder.principal 1).add_eq_right h⟩
    have bx : b < x := (Ordinal.right_le_opow b Ordinal.one_lt_omega0).trans_lt (hb ▸ xL)
    have hP := principal_of_eps xE
    calc Ω₁ * x = ((ω : O) ^ b) * ((ω : O) ^ x) := by rw [hb, xE]
      _ = (ω : O) ^ (b + x) := (Ordinal.opow_add _ _ _).symm
      _ = x := by rw [hP.add_eq_right bx, xE]
  have hxd : (ω : O) ∣ x := principal_dvd_of_le isPrincipal_add_omega0 Ordinal.omega0_pos.ne'
    (principal_of_eps xE) ((stdLadder.pos 1).trans xL).ne'
    ((omega0_lt_Omega_succ stdLadder).trans xL).le
  have hE : argD stdΩ a = Ω₁ * (x + (0 : ℕ)) := by rw [hAD, Nat.cast_zero, add_zero, habsorb]
  have hC : chi (baseΩ a) y = 0 := chi_nest_zero M (by omega : 0 < n + 1) zero_le
  change muOp (baseΩ 1) (baseΩ a) a = y
  rw [baseΩ_one, muOp_eq stdLadder hxd hE, hIt, hC, Nat.cast_zero, add_zero, add_zero]
  exact yE

/-- At `n = 1` (the entire `BHO` `alphaPlus`-orbit):
`muBase 1 (alphaPlusTower 1 k) = nextEps (alphaPlusTower 1 k)`. -/
theorem muBase_one_alphaPlusTower_one (k : ℕ) :
    muBase 1 (alphaPlusTower 1 k) = nextEps (alphaPlusTower 1 k) := by
  rw [muBase_one_alphaPlusTower_succ 0 k]
  exact nest_baseΩ_one_eq_nextEps (isEps_alphaPlusTower 1 k)

private theorem rhoOp_of_eps_gt' {a μ : O} (ha : IsEps a) (hμ : IsEps μ) (hlt : a < μ) :
    rhoOp (baseΩ a) μ = μ := by
  have hl : logend μ = μ := by
    have E := opow_logend_of_principal (principal_of_eps hμ) (one_lt_of_eps hμ).pos.ne'
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective (E.trans hμ.symm)
  have hw : (ω : O) ≤ μ := omega0_le_of_opow_self hμ
  have hdvd : (ω : O) ∣ μ := principal_dvd_of_le isPrincipal_add_omega0 omega0_ne_zero
    (principal_of_eps hμ) (one_lt_of_eps hμ).pos.ne' hw
  rw [rhoOp_of_mod_zero (by rw [hl]; exact Ordinal.mod_eq_zero_of_dvd hdvd), baseΩ_zero, hl]
  exact mul_absorb (epsMult₁₉ hμ) (one_lt_of_eps ha).pos hlt

/-- At `n + 1`: `lambdaOp stdΩ (baseΩ (alphaPlusTower (n + 1) k)) (alphaPlusTower (n + 1) k) = muBase 1 (alphaPlusTower (n + 1) k)`. -/
theorem lambdaOp_alphaPlusTower_succ (n k : ℕ) :
    let a := alphaPlusTower (n + 1) k
    lambdaOp stdΩ (baseΩ a) a = muBase 1 a := by
  intro a
  have ha_eps : IsEps a := isEps_alphaPlusTower (n + 1) k
  let M := baseLadder (.inr ha_eps)
  have hT0 : IsTheta0 stdΩ a := alphaPlusTower_isTheta0 (n + 1) k
  have hD : argD stdΩ a ≠ 0 := argD_alphaPlusTower_ne_zero (n + 1) k
  have hz : zetaDeg stdΩ a = 0 := zetaDeg_alphaPlusTower (n + 1) k
  have hmu_eq : muBase 1 a = nest (baseΩ a) (n + 1) 0 := muBase_one_alphaPlusTower_succ n k
  have hμ_eps : IsEps (muBase 1 a) := by
    rw [hmu_eq]
    exact (nest_epsilon_generic M (by omega : 0 < n + 1)).1
  have hμ_gt : a < muBase 1 a := by
    rw [hmu_eq]
    simpa only [baseΩ_zero] using (nest_epsilon_generic M (by omega : 0 < n + 1)).2
  have h314 := (lemma_3_14a stdLadder M (baseΩ_zero a) hT0 hD).2
  have hmu_op : muOp stdΩ (baseΩ a) a = muBase 1 a := by
    simp [muBase, baseΩ_one]
  rw [hmu_op, rhoOp_of_eps_gt' ha_eps hμ_eps hμ_gt, hz, add_zero] at h314
  exact h314

end GridMuLambda

/-! ### Section 3: Exact `μ`-Descent Chain & Closed-Form Repaired-Wilken Global Wall on the Entire 2D Grid -/

section GridDescentAndWalls

/-- The exact `μ`-descent reference chain rooted at `alphaPlusTower n k`:
- `[alphaPlusTower 0 k]` at `n = 0`,
- `alphaPlusTower (n + 1) k :: muTowerReference (alphaPlusTower (n + 1) k) (n + 1)` at `n + 1`. -/
def alphaPlusRef : ℕ → ℕ → List O
  | 0, k => [alphaPlusTower 0 k]
  | n + 1, k => alphaPlusTower (n + 1) k :: muTowerReference (alphaPlusTower (n + 1) k) (n + 1)

/-- The bottom tip (last entry) of `alphaPlusRef n k`:
- `alphaPlusTower 0 k` at `n = 0`,
- `towerTip (alphaPlusTower (n + 1) k) n` at `n + 1`. -/
def alphaPlusTip : ℕ → ℕ → O
  | 0, k => alphaPlusTower 0 k
  | n + 1, k => towerTip (alphaPlusTower (n + 1) k) n

theorem alphaPlusRef_length (n k : ℕ) : (alphaPlusRef n k).length = n + 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [alphaPlusRef, muTowerReference_length]

theorem alphaPlusRef_ne_nil (n k : ℕ) : alphaPlusRef n k ≠ [] := by
  cases n <;> simp [alphaPlusRef]

theorem alphaPlusRef_getLast (n k : ℕ) :
    (alphaPlusRef n k).getLast (alphaPlusRef_ne_nil n k) = alphaPlusTip n k := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [alphaPlusRef, alphaPlusTip, List.getLast_cons (muTowerReference_ne_nil _ n)]
    exact muTowerReference_getLast _ n

theorem alphaPlusTip_one (k : ℕ) :
    alphaPlusTip 1 k = nextEps (alphaPlusTower 1 k) := by
  simp only [alphaPlusTip, towerTip]
  exact nest_baseΩ_one_eq_nextEps (isEps_alphaPlusTower 1 k)

theorem alphaPlusTip_k_zero (n : ℕ) : alphaPlusTip n 0 = towerTip 1 n := by
  cases n with
  | zero =>
    rw [alphaPlusTip, alphaPlusTower_zero, WilkenBridgeHigherTowerWalls.towerTip_one_zero]
  | succ n =>
    rw [alphaPlusTip, alphaPlusTower_zero, towerTip, baseΩ_one]
    have h1 : nest stdΩ (n + 2) 0 = towerID (n + 1) := by
      rw [towerID_eq_thetaSup, thetaSup_eq_nest stdLadder (Nat.succ_pos (n + 1))]
    rw [h1]

theorem alphaPlusRef_props (n k : ℕ) :
    let s := alphaPlusRef n k
    (∀ x ∈ s, IsEps x ∧ x < infOp 1) ∧
    List.Pairwise (· < ·) s ∧
    (∀ i (hi : i < s.length),
      let prev := if _ : i = 0 then (1 : O) else s[i - 1]'(by omega)
      tsBase prev (s[i]'hi) = [s[i]'hi]) := by
  cases n with
  | zero =>
    have haE := isEps_alphaPlusTower 0 k
    have haI : alphaPlusTower 0 k < infOp 1 := infOp_one.symm ▸ alphaPlusTower_lt_oneInf 0 k
    refine ⟨by intro x hx; simp only [alphaPlusRef, List.mem_singleton] at hx; subst hx; exact ⟨haE, haI⟩,
      List.pairwise_singleton _ _, ?_⟩
    intro i hi
    have hi0 : i = 0 := by simp [alphaPlusRef] at hi; omega
    subst hi0
    simpa only [↓reduceDIte, alphaPlusRef, List.getElem_cons_zero] using tsBase_one_alphaPlusTower 0 k
  | succ n =>
    set a := alphaPlusTower (n + 1) k
    have haE : IsEps a := isEps_alphaPlusTower (n + 1) k
    have haI : a < infOp 1 := infOp_one.symm ▸ alphaPlusTower_lt_oneInf (n + 1) k
    have hinf_eq : infOp a = infOp 1 :=
      infOp_eq_of_mem_Ico (.inl rfl) (.inr haE) (one_lt_of_eps haE).le haI
    obtain ⟨htl_mem, htl_pw, htl_ts⟩ := muTowerReference_props (.inr haE) n
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨haE, haI⟩
      · obtain ⟨_, hx_eps, hx_inf⟩ := htl_mem x hx'
        exact ⟨hx_eps, hinf_eq ▸ hx_inf⟩
    · rw [alphaPlusRef, List.pairwise_cons]
      exact ⟨fun x hx => (htl_mem x hx).1, htl_pw⟩
    · intro i hi
      cases i with
      | zero =>
        simpa only [↓reduceDIte, alphaPlusRef, List.getElem_cons_zero] using
          tsBase_one_alphaPlusTower (n + 1) k
      | succ j =>
        have hj : j < (muTowerReference a (n + 1)).length := by simpa [alphaPlusRef] using hi
        have hts_j := htl_ts j hj
        cases j with
        | zero =>
          simpa only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, alphaPlusRef,
            List.getElem_cons_zero, List.getElem_cons_succ] using hts_j
        | succ m =>
          simpa only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, alphaPlusRef,
            List.getElem_cons_succ] using hts_j

theorem alphaPlusTip_isEps (n k : ℕ) : IsEps (alphaPlusTip n k) := by
  have hmem := (alphaPlusRef_props n k).1 (alphaPlusTip n k)
    (alphaPlusRef_getLast n k ▸ List.getLast_mem (alphaPlusRef_ne_nil n k))
  exact hmem.1

theorem alphaPlusTip_lt_infOp (n k : ℕ) : alphaPlusTip n k < infOp 1 := by
  have hmem := (alphaPlusRef_props n k).1 (alphaPlusTip n k)
    (alphaPlusRef_getLast n k ▸ List.getLast_mem (alphaPlusRef_ne_nil n k))
  exact hmem.2

theorem alphaPlusTower_le_alphaPlusTip (n k : ℕ) :
    alphaPlusTower n k ≤ alphaPlusTip n k := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact (towerTip_gt_base (.inr (isEps_alphaPlusTower (n + 1) k)) n).le

private theorem alphaPlusRef_isLamTS (n k : ℕ) :
    IsLamTS 0 (alphaPlusRef n k) := by
  cases n with
  | zero =>
    let S := singletonScope (alphaPlusTower 0 k) (isEps_alphaPlusTower 0 k)
      (infOp_one.symm ▸ alphaPlusTower_lt_oneInf 0 k)
    have hRS : IsLamRS 0 [alphaPlusTower 0 k] := by
      simpa [S, singletonScope, Stack.fullRefs, Stack.refs, primaryBlock, segPrefix] using
        S.stack.refs_lam S.legal
    exact lamRS_to_TS hRS (by simp [alphaPlusRef])
  | succ n =>
    set a := alphaPlusTower (n + 1) k
    have haE : IsEps a := isEps_alphaPlusTower (n + 1) k
    have haI : a < infOp 1 := infOp_one.symm ▸ alphaPlusTower_lt_oneInf (n + 1) k
    obtain ⟨z, R⟩ := muTowerReference_valid a (.inr haE) n
    have hhead : ∀ b, (muTowerReference a (n + 1)).head? = some b → b ≤ muBase 1 a := by
      intro b hb
      rw [muTowerReference, List.head?_cons] at hb
      cases hb
      exact (muBase_one_alphaPlusTower_succ n k).ge
    obtain ⟨R', _, _, _⟩ := prepend_mu_reference (.inl rfl) haE
      (one_lt_of_eps haE) haI R hhead
    have RS : IsLamRS 0 (alphaPlusRef (n + 1) k) := by
      refine ⟨.inl rfl, 0, alphaPlusRef (n + 1) k, by simp [segPrefix], .inr ⟨z, ?_⟩⟩
      simpa [upsilon_zero, alphaPlusRef] using R'
    exact lamRS_to_TS RS R'.ne_nil

/-- **Exact `eval` and `tsExt` along every non-empty prefix of `alphaPlusRef n k`:**
for every `n, k : ℕ` and `1 ≤ m ≤ n + 1`, letting `t := (alphaPlusRef n k).take m`,
we have `eval t = t.getLast _` and `tsExt (t.getLast _) = t`. -/
theorem eval_alphaPlusRef_take_eq_last (n k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) :
    let s := alphaPlusRef n k
    let t := s.take m
    have hne : t ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [List.length_take, alphaPlusRef_length, Nat.min_eq_left hmn]
      omega
    eval t = t.getLast hne ∧ tsExt (t.getLast hne) = t := by
  intro s t hne
  obtain ⟨hmem, hpw, hts⟩ := alphaPlusRef_props n k
  have ht_eq : t = t.dropLast ++ [t.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hlen_t : t.length = m := by
    rw [List.length_take, alphaPlusRef_length, Nat.min_eq_left hmn]
  have hsub : ∀ x ∈ t, x ∈ s := fun x hx => List.mem_of_mem_take hx
  have hev : eval t = t.getLast hne := by
    conv_lhs => rw [ht_eq]
    refine eval_singleton_chain
      (fun x hx => (hmem x (hsub x (ht_eq.symm ▸ hx))).1)
      (fun x hx => (hmem x (hsub x (ht_eq.symm ▸ hx))).2)
      (ht_eq ▸ hpw.take) ?_
    intro i hi
    have hi_t : i < t.length := by rwa [← ht_eq] at hi
    have hi_s : i < s.length := hi_t.trans_le (by rw [hlen_t, alphaPlusRef_length]; exact hmn)
    have hts_i := hts i hi_s
    have hget1 : (t.dropLast ++ [t.getLast hne])[i]'hi = s[i]'hi_s := by
      simp only [← ht_eq]; exact List.getElem_take
    rw [hget1]
    split_ifs at hts_i ⊢ with h0
    · exact hts_i
    · have hlt1 : i - 1 < t.length := by omega
      have hget0 : (t.dropLast ++ [t.getLast hne])[i - 1]'(by omega) = s[i - 1]'(by omega) := by
        simp only [← ht_eq]; exact List.getElem_take
      rwa [hget0]
  have hTS : IsLamTS 0 t :=
    tracking_prefix_ts (alphaPlusRef_isLamTS n k) (by omega) (by rw [alphaPlusRef_length]; exact hmn)
  have hts_ext : tsExt (t.getLast hne) = t := by
    rw [← hev]
    exact repaired_thm336.2.1 t ⟨0, hTS⟩
  exact ⟨hev, hts_ext⟩

theorem eval_alphaPlusRef_eq_tip (n k : ℕ) :
    eval (alphaPlusRef n k) = alphaPlusTip n k ∧
    tsExt (alphaPlusTip n k) = alphaPlusRef n k := by
  have h := eval_alphaPlusRef_take_eq_last n k (m := n + 1) (Nat.succ_pos n) le_rfl
  have htake : (alphaPlusRef n k).take (n + 1) = alphaPlusRef n k :=
    List.take_of_length_le (alphaPlusRef_length n k).le
  have hne : (alphaPlusRef n k).take (n + 1) ≠ [] := by
    rw [htake]; exact alphaPlusRef_ne_nil n k
  have hlast : ((alphaPlusRef n k).take (n + 1)).getLast hne = alphaPlusTip n k := by
    simpa only [htake] using alphaPlusRef_getLast n k
  exact ⟨by rw [← htake, ← hlast]; exact h.1, by rw [← htake, ← hlast]; exact h.2⟩

/-- Every tip `alphaPlusTip n k` lies strictly below `alphaPlusTower n (k + 1)`. -/
theorem alphaPlusTip_lt_succ_right (n k : ℕ) :
    alphaPlusTip n k < alphaPlusTower n (k + 1) := by
  have hlam_s : IsExtTS (alphaPlusRef n k) := ⟨0, alphaPlusRef_isLamTS n k⟩
  have hlam_ap : IsExtTS [alphaPlusTower n (k + 1)] := by
    rw [← tsExt_alphaPlusTower n (k + 1)]
    exact tsExt_mem_ExtTS (epsP₁₉ (isEps_alphaPlusTower n (k + 1)))
  have hlex : SeqLexLT (alphaPlusRef n k) [alphaPlusTower n (k + 1)] := by
    cases n with
    | zero => exact List.Lex.rel (alphaPlusTower_lt_succ_right 0 k)
    | succ n => exact List.Lex.rel (alphaPlusTower_lt_succ_right (n + 1) k)
  rw [← (eval_alphaPlusRef_eq_tip n k).1, ← eval_singleton_alphaPlusTower n (k + 1)]
  exact (repaired_thm336.2.2.2.1 _ _ hlam_s hlam_ap).1 hlex

/-- `muBase 1 (alphaPlusTip n k) = ω` for every `n, k : ℕ`. -/
theorem muBase_one_alphaPlusTip (n k : ℕ) : muBase 1 (alphaPlusTip n k) = ω := by
  cases n with
  | zero => exact muBase_one_alphaPlusTower_zero k
  | succ n =>
    have hprev : ∀ {τ : O} (hτ : IsEps τ) (m : ℕ),
        ∃ u : O, IsEps u ∧ u < infOp τ ∧ towerTip τ m = nextEps u := by
      intro τ hτ m
      induction m generalizing τ with
      | zero =>
        exact ⟨τ, hτ, lt_infOp (.inr hτ), nest_baseΩ_one_eq_nextEps hτ⟩
      | succ m ih =>
        let L := baseLadder (.inr hτ)
        set a := nest (baseΩ τ) (m + 2) 0
        have ha_eps : IsEps a := (nest_epsilon_generic L (by omega : 0 < m + 2)).1
        have ha_lo : τ < a := by
          simpa only [baseΩ_zero] using (nest_epsilon_generic L (by omega : 0 < m + 2)).2
        have ha_inf : a < infOp τ := nest_lt_infOp (.inr hτ) (m + 1)
        obtain ⟨u, hu_eps, hu_inf, hu_eq⟩ := ih ha_eps
        exact ⟨u, hu_eps, infOp_eq_of_mem_Ico (.inr hτ) (.inr ha_eps) ha_lo.le ha_inf ▸ hu_inf, hu_eq⟩
    set a := alphaPlusTower (n + 1) k
    have haE : IsEps a := isEps_alphaPlusTower (n + 1) k
    have haI : a < infOp 1 := infOp_one.symm ▸ alphaPlusTower_lt_oneInf (n + 1) k
    have hinf_eq : infOp a = infOp 1 :=
      infOp_eq_of_mem_Ico (.inl rfl) (.inr haE) (one_lt_of_eps haE).le haI
    obtain ⟨u, _, hu_inf, hu_eq⟩ := hprev haE n
    rw [alphaPlusTip, hu_eq]
    exact muBase_one_nextEps (hinf_eq ▸ hu_inf)

/-- **Exact evaluation of `alphaPlusRef n k ++ [ω]`:**
`eval (alphaPlusRef n k ++ [ω]) = alphaPlusTip n k * ω` for every `n, k : ℕ`. -/
theorem eval_alphaPlusRef_omega (n k : ℕ) :
    eval (alphaPlusRef n k ++ [ω]) = alphaPlusTip n k * ω ∧
    tsExt (alphaPlusTip n k * ω) = alphaPlusRef n k ++ [ω] := by
  set z := alphaPlusTip n k
  set s := alphaPlusRef n k
  have hze : IsEps z := alphaPlusTip_isEps n k
  have hzI : z < infOp 1 := alphaPlusTip_lt_infOp n k
  have hts_ext : tsExt z = s := (eval_alphaPlusRef_eq_tip n k).2
  have hseg : upsilonSeg z = (0, 0) := upsilonSeg_eq_zero_iff.2 (hzI.trans_eq upsilon_one.symm)
  have hts : tsBase 1 z = s := by simpa [tsExt, hseg, upsilon_zero, tsBase] using hts_ext
  have hs_ne : s ≠ [] := alphaPlusRef_ne_nil n k
  have hs_eq : s = s.dropLast ++ [z] := by
    change s = s.dropLast ++ [alphaPlusTip n k]
    rw [← alphaPlusRef_getLast n k]
    exact (List.dropLast_append_getLast hs_ne).symm
  have hts_split : tsBase 1 z = s.dropLast ++ [z] := hts.trans hs_eq
  have hprev_lt : s.dropLast.reverse.headD 1 < z := by
    cases hdl : s.dropLast.reverse with
    | nil => exact one_lt_of_eps hze
    | cons u us =>
      have hu_mem : u ∈ s.dropLast := by
        have : u ∈ s.dropLast.reverse := by rw [hdl]; simp
        exact List.mem_reverse.1 this
      have hpw : List.Pairwise (· < ·) s := (alphaPlusRef_props n k).2.1
      rw [hs_eq] at hpw
      exact (List.pairwise_append.1 hpw).2.2 u hu_mem z (by simp)
  have hjoin := case2_join_base (.inl rfl : IsE1 (1 : O)) (epsP₁₉ hze)
    (one_lt_of_eps hze) hzI (c := s.dropLast) hts_split hze hprev_lt
    (one_lt_of_eps hze) hzI [ω] (by simp)
    (show InMNF [ω] from ⟨by simp, by
      intro x hx; simp at hx; subst hx
      exact ⟨multPrincipal_edges.2, ⟨isPrincipal_add_omega0, omega0_ne_zero⟩⟩⟩)
    (by intro x hx; simp at hx; subst hx; exact omega0_le_of_opow_self hze)
    (by simp only [List.prod_singleton, show z = alphaPlusTip n k from rfl,
          muBase_one_alphaPlusTip n k]; exact le_rfl)
  rw [hts] at hjoin
  have hzwI : z * ω < infOp 1 :=
    (epsMult₁₉ (opow_infOp (.inl rfl))).1 hzI ((omega0_le_of_opow_self hze).trans_lt hzI)
  have hseg2 : upsilonSeg (z * ω) = (0, 0) :=
    upsilonSeg_eq_zero_iff.2 (hzwI.trans_eq upsilon_one.symm)
  have he : tsExt (z * ω) = s ++ [ω] := by
    simpa [tsExt, hseg2, upsilon_zero, tsBase] using hjoin
  exact ⟨he ▸ (repaired_thm336.2.2.1 (z * ω)
    (eval_mul_principal (epsP₁₉ hze) ⟨isPrincipal_add_omega0, omega0_ne_zero⟩)), he⟩

private theorem primaryBlock_fullRefs' (st : Stack primaryBlock) :
    st.fullRefs = st.refs := by
  unfold Stack.fullRefs
  simp [primaryBlock, segPrefix]

private theorem add_absorb_mul_omega' {x z : O} (hz : IsEps z) (hxz : x ≤ z) :
    x + (z * ω + z) = z * ω + z := by
  have hz0 : 0 < z := (one_lt_of_eps hz).pos
  have hzω : z < z * ω := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 hz0
  have hp : IsAddPrincipal (z * ω) :=
    eval_mul_principal (epsP₁₉ hz) ⟨isPrincipal_add_omega0, omega0_ne_zero⟩
  rw [← add_assoc, hp.1.add_eq_right (hxz.trans_lt hzω)]

/-- **Core downward recursion along the `muTowerReference` tail of `alphaPlusRef (n + 1) k`:**
for every legal stack prefix `st` of `alphaPlusRef (n + 1) k` with remaining depth `m`
and next entry `a := nest (baseΩ st.base) (m + 1) 0`, `localCountableFix` evaluates to
`(a, alphaPlusTip (n + 1) k * ω + alphaPlusTip (n + 1) k)`. -/
theorem localCountableFix_alphaPlusRef_tail (n k : ℕ) :
    ∀ (m : ℕ) (st : Stack primaryBlock) (hL : st.Legal)
      (_ : st.refs ++ muTowerReference st.base (m + 1) = alphaPlusRef (n + 1) k)
      (hcap : nest (baseΩ st.base) (m + 1) 0 ≤ st.cap),
      let a := nest (baseΩ st.base) (m + 1) 0
      have ha_inf : a < infOp st.base := nest_lt_infOp (st.baseE hL) m
      localCountableFix (⟨st, a, hL, hcap, ha_inf⟩ : State primaryBlock) =
        (a, alphaPlusTip (n + 1) k * ω + alphaPlusTip (n + 1) k) := by
  intro m
  induction m with
  | zero =>
    intro st hL hchain hcap a ha_inf
    let L := baseLadder (st.baseE hL)
    set z := alphaPlusTip (n + 1) k
    let s : State primaryBlock := ⟨st, a, hL, hcap, ha_inf⟩
    have ha_eps : IsEps a := (nest_epsilon_generic L (by omega : 0 < 1)).1
    have hup : st.base < a := by
      simpa only [baseΩ_zero] using (nest_epsilon_generic L (by omega : 0 < 1)).2
    have hfull_eq : st.refs ++ [a] = alphaPlusRef (n + 1) k := by
      simpa only [muTowerReference] using hchain
    have haz : a = z := by
      have hlast1 : (st.refs ++ [a]).getLast (by simp) = a := List.getLast_concat
      have hlast2 : (alphaPlusRef (n + 1) k).getLast (alphaPlusRef_ne_nil (n + 1) k) = z :=
        alphaPlusRef_getLast (n + 1) k
      calc a = (st.refs ++ [a]).getLast (by simp) := hlast1.symm
        _ = (alphaPlusRef (n + 1) k).getLast (alphaPlusRef_ne_nil (n + 1) k) := by congr 1
        _ = z := hlast2
    have hev_full : eval (st.refs ++ [a]) = a := by
      rw [hfull_eq, (eval_alphaPlusRef_eq_tip (n + 1) k).1, haz]
    have hpw := (alphaPlusRef_props (n + 1) k).2.1
    rw [← hfull_eq] at hpw
    have hall_lt : ∀ b ∈ st.refs, b < a := fun b hb =>
      (List.pairwise_append.1 hpw).2.2 b hb a (by simp)
    have hsk : (localCountableFix s).1 = a := by
      have hcut : activeCut st a = st.refs := by
        unfold activeCut
        have hflo : primaryBlock.floor < a := by rw [primary_floor]; exact one_lt_of_eps ha_eps
        rw [if_pos hflo, primaryBlock_fullRefs']
        exact List.filter_eq_self.2 (fun b hb => decide_eq_true (hall_lt b hb))
      rw [repaired_principal_cut s (epsP₁₉ ha_eps), hcut, evalCut]
      have hmn : mnfFactors a = [a] := mnf_single (epsMult₁₉ ha_eps) (epsP₁₉ ha_eps)
      rw [hmn]
      simpa using hev_full
    let v := (epsilonCall s ha_eps hup).dst
    have hshape := epsilonCall_shape s ha_eps hup
    have hvx : v.x = a := by
      change (epsilonCall s ha_eps hup).dst.x = a
      rw [hshape.2]
      exact lambdaOp_nest_one (st.baseE hL)
    have hvb : v.stack.base = a := by
      change (epsilonCall s ha_eps hup).dst.stack.base = a
      rw [hshape.1]; rfl
    have hve : v.stack.fullRefs = st.refs ++ [a] := by
      change (epsilonCall s ha_eps hup).dst.stack.fullRefs = st.refs ++ [a]
      rw [hshape.1, primaryBlock_fullRefs']; rfl
    have hvtot : (localCountableFix v).total = a := by
      let u : State primaryBlock :=
        ⟨v.stack, v.stack.base, v.legal, stack_base_cap v.legal, lt_infOp (v.stack.baseE v.legal)⟩
      have hvu : v = u := by
        have hb : v.x = v.stack.base := hvx.trans hvb.symm
        obtain ⟨stack, x, leg, cap, inside⟩ := v
        change x = stack.base at hb
        subst x; rfl
      have hV := local_kappa_at_stack_base v.stack v.legal (by rw [hve]; simp) (hvb.symm ▸ ha_eps)
      change (localCountableFix u).1 = eval v.stack.fullRefs at hV
      rw [← hvu, hve, hev_full] at hV
      have hz2 : (localCountableFix v).2 = 0 := by
        rw [localCountableFix, localFix_unfold, repairedBody, body]
        simp [selectPlan, hvx, hvb, epsP₁₉ ha_eps, (one_lt_of_eps ha_eps).pos.ne']
      simp [Pair.total, hV, hz2]
    refine Prod.ext hsk ?_
    rw [localCountableFix, fixed_epsilon _ s ha_eps hup]
    change nuPrincipal s.enter.fullRefs s.enter.μ + (localCountableFix v).total = z * ω + z
    have hM : s.enter.μ = ω := muBase_nest_one (st.baseE hL)
    have href : s.enter.fullRefs = alphaPlusRef (n + 1) k := by
      change st.fullRefs ++ [a] = _
      rw [primaryBlock_fullRefs', hfull_eq]
    rw [hM, href, hvtot, haz]
    exact congrArg (· + z) (eval_alphaPlusRef_omega (n + 1) k).1
  | succ m ih =>
    intro st hL hchain hcap a ha_inf
    let L := baseLadder (st.baseE hL)
    set z := alphaPlusTip (n + 1) k
    let s : State primaryBlock := ⟨st, a, hL, hcap, ha_inf⟩
    have ha_eps : IsEps a := (nest_epsilon_generic L (by omega : 0 < m + 2)).1
    have hup : st.base < a := by
      simpa only [baseΩ_zero] using (nest_epsilon_generic L (by omega : 0 < m + 2)).2
    set b := nest (baseΩ a) (m + 1) 0
    have hchain_split : (st.refs ++ [a]) ++ muTowerReference a (m + 1) = alphaPlusRef (n + 1) k := by
      simpa only [muTowerReference, List.append_assoc, List.singleton_append] using hchain
    have htake_a : (alphaPlusRef (n + 1) k).take (st.refs.length + 1) = st.refs ++ [a] := by
      rw [← hchain_split, List.take_left' (by simp)]
    have hlen_a : st.refs.length + 1 ≤ n + 2 := by
      have h := congrArg List.length hchain_split
      rw [List.length_append, List.length_append, List.length_singleton,
        muTowerReference_length, alphaPlusRef_length] at h
      omega
    have hev_a : eval (st.refs ++ [a]) = a := by
      have h := (eval_alphaPlusRef_take_eq_last (n + 1) k (m := st.refs.length + 1) (by omega) hlen_a).1
      have hne_a : (alphaPlusRef (n + 1) k).take (st.refs.length + 1) ≠ [] := by
        rw [htake_a]; simp
      have hlast : ((alphaPlusRef (n + 1) k).take (st.refs.length + 1)).getLast hne_a = a := by
        simp only [htake_a, List.getLast_concat]
      rw [← htake_a, ← hlast]
      exact h
    have hpw := (alphaPlusRef_props (n + 1) k).2.1
    rw [← hchain_split] at hpw
    have hall_lt : ∀ u ∈ st.refs, u < a := fun u hu => by
      have h1 := (List.pairwise_append.1 hpw).1
      exact (List.pairwise_append.1 h1).2.2 u hu a (by simp)
    have hsk : (localCountableFix s).1 = a := by
      have hcut : activeCut st a = st.refs := by
        unfold activeCut
        have hflo : primaryBlock.floor < a := by rw [primary_floor]; exact one_lt_of_eps ha_eps
        rw [if_pos hflo, primaryBlock_fullRefs']
        exact List.filter_eq_self.2 (fun u hu => decide_eq_true (hall_lt u hu))
      rw [repaired_principal_cut s (epsP₁₉ ha_eps), hcut, evalCut]
      have hmn : mnfFactors a = [a] := mnf_single (epsMult₁₉ ha_eps) (epsP₁₉ ha_eps)
      rw [hmn]
      simpa using hev_a
    let v := (epsilonCall s ha_eps hup).dst
    have hshape := epsilonCall_shape s ha_eps hup
    have hmu_eq : muBase st.base a = b := muBase_nest_succ_succ (st.baseE hL) m
    have hlam_eq : lambdaOp (baseΩ st.base) (baseΩ a) a = b :=
      (lambdaOp_nest_succ_succ (st.baseE hL) m).trans hmu_eq
    have hv_st : v.stack = Stack.push st a := hshape.1
    have hv_x : v.x = b := hshape.2.trans hlam_eq
    have hv_cap : b ≤ (Stack.push st a).cap := hlam_eq.ge
    have hv_rec := ih (Stack.push st a) (hv_st ▸ v.legal) hchain_split hv_cap
    have hv_eq : v = ⟨Stack.push st a, b, hv_st ▸ v.legal, hv_cap,
        nest_lt_infOp (.inr ha_eps) m⟩ := by
      have hmk : ∀ (u w : State primaryBlock), u.stack = w.stack → u.x = w.x → u = w := by
        rintro ⟨s1, x1, _, _, _⟩ ⟨s2, x2, _, _, _⟩ rfl rfl
        rfl
      exact hmk v _ hv_st hv_x
    have hfix_v : localCountableFix v = (b, z * ω + z) := by rw [hv_eq]; exact hv_rec
    have hbz : b ≤ z := by
      have hmem_b : b ∈ muTowerReference a (m + 1) := by
        cases m <;> simp [muTowerReference, b]
      have hmem_s : b ∈ alphaPlusRef (n + 1) k := by
        rw [← hchain_split]; exact List.mem_append_right _ hmem_b
      have hlast_eq : (alphaPlusRef (n + 1) k).getLast (alphaPlusRef_ne_nil (n + 1) k) = z :=
        alphaPlusRef_getLast (n + 1) k
      have hs_eq : alphaPlusRef (n + 1) k = (alphaPlusRef (n + 1) k).dropLast ++ [z] := by
        rw [← hlast_eq]; exact (List.dropLast_append_getLast _).symm
      rw [hs_eq] at hmem_s
      rcases List.mem_append.1 hmem_s with hdl | hsing
      · have hpw2 := (alphaPlusRef_props (n + 1) k).2.1
        rw [hs_eq] at hpw2
        exact ((List.pairwise_append.1 hpw2).2.2 b hdl z (by simp)).le
      · simp only [List.mem_singleton] at hsing; exact hsing.le
    have hze : IsEps z := alphaPlusTip_isEps (n + 1) k
    have hvtot : (localCountableFix v).total = z * ω + z := by
      rw [hfix_v]
      exact add_absorb_mul_omega' hze hbz
    have htake_b : (alphaPlusRef (n + 1) k).take (st.refs.length + 2) = (st.refs ++ [a]) ++ [b] := by
      have hmt : muTowerReference a (m + 1) = b :: (muTowerReference a (m + 1)).tail := by
        cases m <;> simp [muTowerReference, b]
      rw [← hchain_split, hmt]
      have hrew : (st.refs ++ [a]) ++ b :: (muTowerReference a (m + 1)).tail =
          ((st.refs ++ [a]) ++ [b]) ++ (muTowerReference a (m + 1)).tail := by simp
      rw [hrew, List.take_left' (by simp)]
    have hlen_b : st.refs.length + 2 ≤ n + 2 := by
      have h := congrArg List.length hchain_split
      rw [List.length_append, List.length_append, List.length_singleton,
        muTowerReference_length, alphaPlusRef_length] at h
      omega
    have hev_b : eval ((st.refs ++ [a]) ++ [b]) = b := by
      have h := (eval_alphaPlusRef_take_eq_last (n + 1) k (m := st.refs.length + 2) (by omega) hlen_b).1
      have hne_b : (alphaPlusRef (n + 1) k).take (st.refs.length + 2) ≠ [] := by
        rw [htake_b]; simp
      have hlast : ((alphaPlusRef (n + 1) k).take (st.refs.length + 2)).getLast hne_b = b := by
        simp only [htake_b, List.getLast_concat]
      rw [← htake_b, ← hlast]
      exact h
    refine Prod.ext hsk ?_
    rw [localCountableFix, fixed_epsilon _ s ha_eps hup]
    change nuPrincipal s.enter.fullRefs s.enter.μ + (localCountableFix v).total = z * ω + z
    have href : s.enter.fullRefs = st.refs ++ [a] := by
      change st.fullRefs ++ [a] = _
      rw [primaryBlock_fullRefs']
    have hM : s.enter.μ = b := hmu_eq
    rw [hM, href, hvtot, nuPrincipal, hev_b]
    exact add_absorb_mul_omega' hze hbz

/-- **Exact repaired-Wilken `trackingPair [] (alphaPlusTower n k)` for EVERY `n, k : ℕ`:**
`trackingPair [] (alphaPlusTower n k) = (alphaPlusTower n k, alphaPlusTip n k * ω + alphaPlusTip n k)`. -/
theorem repaired_alphaPlusTower_trackingPair_exact (n k : ℕ) :
    trackingPair [] (alphaPlusTower n k) =
      (alphaPlusTower n k, alphaPlusTip n k * ω + alphaPlusTip n k) := by
  set a := alphaPlusTower n k
  have ha_eps : IsEps a := isEps_alphaPlusTower n k
  have ha_inf : a < infOp 1 := infOp_one.symm ▸ alphaPlusTower_lt_oneInf n k
  have hb : a < ω₁ :=
    ha_inf.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  have hseg : upsilonSeg a = (0, 0) :=
    upsilonSeg_eq_zero_iff.2 (ha_inf.trans_eq upsilon_one.symm)
  let s : State primaryBlock := ⟨.unit, a, trivial,
    by change a ≤ infOp primaryBlock.floor; rw [primary_floor]; exact ha_inf.le,
    by change a < infOp primaryBlock.floor; rw [primary_floor]; exact ha_inf⟩
  have htr : trackingPair [] a = localCountableFix s := by
    rw [trackingPair, if_pos rfl, dif_pos hb]
    exact (Wilken2021W197PublicScopeProjection.virtual_state_is_global s rfl hb).symm
  rw [htr]
  have hup : (Stack.unit (C := primaryBlock)).base < a := by
    change primaryBlock.floor < a
    rw [primary_floor]
    exact one_lt_of_eps ha_eps
  have hsk : (localCountableFix s).1 = a := by
    have hcut : activeCut (Stack.unit (C := primaryBlock)) a = [] := by
      unfold activeCut
      have hflo : primaryBlock.floor < a := hup
      rw [if_pos hflo, primaryBlock_fullRefs']
      rfl
    rw [repaired_principal_cut s (epsP₁₉ ha_eps), hcut, evalCut]
    have hmn : mnfFactors a = [a] := mnf_single (epsMult₁₉ ha_eps) (epsP₁₉ ha_eps)
    rw [hmn]
    simpa using eval_singleton_alphaPlusTower n k
  cases n with
  | zero =>
    let v := (epsilonCall s ha_eps hup).dst
    have hshape := epsilonCall_shape s ha_eps hup
    have hvx : v.x = a := by
      change (epsilonCall s ha_eps hup).dst.x = a
      rw [hshape.2]
      simpa only [s, Stack.base, primary_floor, baseΩ_one, a] using lambdaOp_alphaPlusTower_zero k
    have hvb : v.stack.base = a := by
      change (epsilonCall s ha_eps hup).dst.stack.base = a
      rw [hshape.1]; rfl
    have hve : v.stack.fullRefs = [a] := by
      change (epsilonCall s ha_eps hup).dst.stack.fullRefs = [a]
      rw [hshape.1, primaryBlock_fullRefs']; rfl
    have hvtot : (localCountableFix v).total = a := by
      let u : State primaryBlock :=
        ⟨v.stack, v.stack.base, v.legal, stack_base_cap v.legal, lt_infOp (v.stack.baseE v.legal)⟩
      have hvu : v = u := by
        have hb' : v.x = v.stack.base := hvx.trans hvb.symm
        obtain ⟨stack, x, leg, cap, inside⟩ := v
        change x = stack.base at hb'
        subst x; rfl
      have hV := local_kappa_at_stack_base v.stack v.legal (by rw [hve]; simp) (hvb.symm ▸ ha_eps)
      change (localCountableFix u).1 = eval v.stack.fullRefs at hV
      rw [← hvu, hve, eval_singleton_alphaPlusTower 0 k] at hV
      have hz2 : (localCountableFix v).2 = 0 := by
        rw [localCountableFix, localFix_unfold, repairedBody, body]
        simp [selectPlan, hvx, hvb, epsP₁₉ ha_eps, (one_lt_of_eps ha_eps).pos.ne']
      simp [Pair.total, hV, hz2, a]
    refine Prod.ext hsk ?_
    rw [localCountableFix, fixed_epsilon _ s ha_eps hup]
    change nuPrincipal s.enter.fullRefs s.enter.μ + (localCountableFix v).total = a * ω + a
    have hM : s.enter.μ = ω := by
      change muBase primaryBlock.floor a = ω
      rw [primary_floor]
      exact muBase_one_alphaPlusTower_zero k
    have href : s.enter.fullRefs = alphaPlusRef 0 k := by
      change (Stack.unit (C := primaryBlock)).fullRefs ++ [a] = [a]
      rw [primaryBlock_fullRefs']; rfl
    rw [hM, href, hvtot]
    exact congrArg (· + a) (eval_alphaPlusRef_omega 0 k).1
  | succ n =>
    set b := nest (baseΩ a) (n + 1) 0
    set z := alphaPlusTip (n + 1) k
    let v := (epsilonCall s ha_eps hup).dst
    have hshape := epsilonCall_shape s ha_eps hup
    have hmu_eq : muBase (Stack.unit (C := primaryBlock)).base a = b := by
      change muBase primaryBlock.floor a = b
      rw [primary_floor]
      exact muBase_one_alphaPlusTower_succ n k
    have hlam_eq : lambdaOp (baseΩ (Stack.unit (C := primaryBlock)).base) (baseΩ a) a = b := by
      change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = b
      rw [primary_floor, baseΩ_one]
      exact (lambdaOp_alphaPlusTower_succ n k).trans (muBase_one_alphaPlusTower_succ n k)
    have hv_st : v.stack = Stack.push .unit a := hshape.1
    have hv_x : v.x = b := hshape.2.trans hlam_eq
    have hv_cap : b ≤ (Stack.push (C := primaryBlock) .unit a).cap := hlam_eq.ge
    have hchain : (Stack.push (C := primaryBlock) .unit a).refs ++ muTowerReference a (n + 1) =
        alphaPlusRef (n + 1) k := rfl
    have hv_rec := localCountableFix_alphaPlusRef_tail n k n
      (Stack.push .unit a) (hv_st ▸ v.legal) hchain hv_cap
    have hv_eq : v = ⟨Stack.push .unit a, b, hv_st ▸ v.legal, hv_cap,
        nest_lt_infOp (.inr ha_eps) n⟩ := by
      have hmk : ∀ (u w : State primaryBlock), u.stack = w.stack → u.x = w.x → u = w := by
        rintro ⟨s1, x1, _, _, _⟩ ⟨s2, x2, _, _, _⟩ rfl rfl
        rfl
      exact hmk v _ hv_st hv_x
    have hfix_v : localCountableFix v = (b, z * ω + z) := by rw [hv_eq]; exact hv_rec
    have hbz : b ≤ z := by
      have hmem_b : b ∈ muTowerReference a (n + 1) := by cases n <;> simp [muTowerReference, b]
      have hmem_s : b ∈ alphaPlusRef (n + 1) k := List.mem_cons_of_mem a hmem_b
      have hlast_eq : (alphaPlusRef (n + 1) k).getLast (alphaPlusRef_ne_nil (n + 1) k) = z :=
        alphaPlusRef_getLast (n + 1) k
      have hs_eq : alphaPlusRef (n + 1) k = (alphaPlusRef (n + 1) k).dropLast ++ [z] := by
        rw [← hlast_eq]; exact (List.dropLast_append_getLast _).symm
      rw [hs_eq] at hmem_s
      rcases List.mem_append.1 hmem_s with hdl | hsing
      · have hpw2 := (alphaPlusRef_props (n + 1) k).2.1
        rw [hs_eq] at hpw2
        exact ((List.pairwise_append.1 hpw2).2.2 b hdl z (by simp)).le
      · simp only [List.mem_singleton] at hsing; exact hsing.le
    have hze : IsEps z := alphaPlusTip_isEps (n + 1) k
    have hvtot : (localCountableFix v).total = z * ω + z := by
      rw [hfix_v]
      exact add_absorb_mul_omega' hze hbz
    have htake_b : (alphaPlusRef (n + 1) k).take 2 = [a, b] := by
      have hmt : muTowerReference a (n + 1) = b :: (muTowerReference a (n + 1)).tail := by
        cases n <;> simp [muTowerReference, b]
      rw [alphaPlusRef, hmt]
      rfl
    have hev_b : eval [a, b] = b := by
      have h := (eval_alphaPlusRef_take_eq_last (n + 1) k (m := 2) (by decide) (by omega)).1
      have hne_b : (alphaPlusRef (n + 1) k).take 2 ≠ [] := by rw [htake_b]; simp
      have hlast : ((alphaPlusRef (n + 1) k).take 2).getLast hne_b = b := by
        simp only [htake_b]; rfl
      rw [← htake_b, ← hlast]
      exact h
    refine Prod.ext hsk ?_
    rw [localCountableFix, fixed_epsilon _ s ha_eps hup]
    change nuPrincipal s.enter.fullRefs s.enter.μ + (localCountableFix v).total = z * ω + z
    have href : s.enter.fullRefs = [a] := by
      change (Stack.unit (C := primaryBlock)).fullRefs ++ [a] = [a]
      rw [primaryBlock_fullRefs']; rfl
    have hM : s.enter.μ = b := hmu_eq
    rw [hM, href, hvtot, nuPrincipal]
    change eval [a, b] + (z * ω + z) = z * ω + z
    rw [hev_b]
    exact add_absorb_mul_omega' hze hbz

/-- **Exact closed-form repaired-Wilken global wall on the entire 2D grid (`∀ n k : ℕ`):**
`(trackingPair [] (alphaPlusTower n k)).total = alphaPlusTip n k * ω + alphaPlusTip n k = alphaPlusTip n k * (ω + 1)`,
strictly confined in `(alphaPlusTower n k, alphaPlusTower n (k + 1))`. -/
theorem repaired_alphaPlusTower_global_wall_exact (n k : ℕ) :
    (trackingPair [] (alphaPlusTower n k)).total = alphaPlusTip n k * ω + alphaPlusTip n k ∧
    (trackingPair [] (alphaPlusTower n k)).total = alphaPlusTip n k * (ω + 1) ∧
    alphaPlusTower n k < (trackingPair [] (alphaPlusTower n k)).total ∧
    (trackingPair [] (alphaPlusTower n k)).total < alphaPlusTower n (k + 1) := by
  have htp := repaired_alphaPlusTower_trackingPair_exact n k
  have hze : IsEps (alphaPlusTip n k) := alphaPlusTip_isEps n k
  have hle : alphaPlusTower n k ≤ alphaPlusTip n k := alphaPlusTower_le_alphaPlusTip n k
  have htot : (trackingPair [] (alphaPlusTower n k)).total =
      alphaPlusTip n k * ω + alphaPlusTip n k := by
    rw [Pair.total, htp]
    exact add_absorb_mul_omega' hze hle
  have hmul : alphaPlusTip n k * ω + alphaPlusTip n k = alphaPlusTip n k * (ω + 1) := by
    rw [mul_add, mul_one]
  have hlt_lo : alphaPlusTower n k < alphaPlusTip n k * ω + alphaPlusTip n k := by
    have hz0 : 0 < alphaPlusTip n k := (one_lt_of_eps hze).pos
    have h1 : alphaPlusTip n k < alphaPlusTip n k * ω := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 hz0
    exact (hle.trans_lt h1).trans (lt_add_of_pos_right _ hz0)
  have hlt_hi : alphaPlusTip n k * ω + alphaPlusTip n k < alphaPlusTower n (k + 1) := by
    have hapE : IsEps (alphaPlusTower n (k + 1)) := isEps_alphaPlusTower n (k + 1)
    have htip_lt : alphaPlusTip n k < alphaPlusTower n (k + 1) := alphaPlusTip_lt_succ_right n k
    have hw_lt : (ω : O) < alphaPlusTower n (k + 1) := by
      have h1 : (1 : O) < alphaPlusTower n (k + 1) := one_lt_of_eps hapE
      have hlt' := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
      rwa [Ordinal.opow_one, hapE] at hlt'
    have hzw : alphaPlusTip n k * ω < alphaPlusTower n (k + 1) :=
      (epsMult₁₉ hapE).1 htip_lt hw_lt
    exact (epsP₁₉ hapE).1 hzw htip_lt
  exact ⟨htot, htot.trans hmul, htot ▸ hlt_lo, htot ▸ hlt_hi⟩

/-- **Exact specialization at `n = 1` (the entire `BHO` `alphaPlus`-orbit `∀ k : ℕ`):**
`(trackingPair [] (alphaPlusTower 1 k)).total = nextEps (alphaPlusTower 1 k) * (ω + 1)`. -/
theorem repaired_bhoOrbit_global_wall_exact (k : ℕ) :
    (trackingPair [] (alphaPlusTower 1 k)).total =
      nextEps (alphaPlusTower 1 k) * (ω + 1) := by
  rw [(repaired_alphaPlusTower_global_wall_exact 1 k).2.1, alphaPlusTip_one]

end GridDescentAndWalls

/-! ### Section 4: All-Grid `muBase 1` Barriers, Repaired-Wilken `κ`-Jumps & Post-Grid First-Band Dichotomy -/

section GridBarriersAndPostBandDichotomy

private theorem tsBase_one_ne_nil' {b : O} (hbE : IsEps b) (hbI : b < infOp 1) :
    tsBase 1 b ≠ [] := by
  have hM := lemma_3_21_mult (.inl rfl : IsE1 (1 : O)) (epsP₁₉ hbE) (epsMult₁₉ hbE)
    (one_lt_of_eps hbE) hbI
  have hgen : ∀ s : List O, MultPath 1 s b → tsBase 1 b ≠ [] := by
    intro s H
    cases H with
    | first _ E _ => rw [E]; simp
    | step _ _ _ _ E _ => rw [E]; simp
  exact hgen _ hM

private theorem tsBase_one_headD_le' {x : O} (hxE : IsEps x) (hxI : x < infOp 1) :
    (tsBase 1 x).headD 0 ≤ x := by
  have hM := lemma_3_21_mult (.inl rfl : IsE1 (1 : O)) (epsP₁₉ hxE) (epsMult₁₉ hxE)
    (one_lt_of_eps hxE) hxI
  have hgen : ∀ (s : List O) (y : O), MultPath 1 s y → (tsBase 1 y).headD 0 ≤ y := by
    intro s y H
    induction H with
    | first _ E _ => rw [E]; simp
    | step P _ xc _ E _ ih =>
      rw [E, ← P.tsBase_eq]
      cases hts : tsBase 1 _ with
      | nil => simp
      | cons u us =>
        simp only [List.cons_append, List.headD_cons]
        exact (by simpa [hts] using ih : u ≤ _).trans xc.le
  exact hgen _ _ hM

/-- **All-grid `muBase 1` barrier (`∀ n k : ℕ`):**
no epsilon ordinal strictly below `alphaPlusTower n k` can have `muBase 1 b ≥ alphaPlusTower n k`. -/
theorem muBase_one_lt_alphaPlusTower (n k : ℕ) {b : O} (hbE : IsEps b)
    (hb : b < alphaPlusTower n k) :
    muBase 1 b < alphaPlusTower n k := by
  by_contra hge
  push Not at hge
  set a := alphaPlusTower n k
  have haE : IsEps a := isEps_alphaPlusTower n k
  have haI : a < infOp 1 := infOp_one.symm ▸ alphaPlusTower_lt_oneInf n k
  have hbI : b < infOp 1 := hb.trans haI
  obtain ⟨v, _, hpref, _⟩ :=
    tsBase_prefix_of_mu (.inl rfl : IsE1 (1 : O)) hbE (one_lt_of_eps hbE) a hb
      (epsP₁₉ haE) (epsMult₁₉ haE) haI hge
  rw [tsBase_one_alphaPlusTower n k] at hpref
  have hhead_b : (tsBase 1 b).headD 0 ≤ b := tsBase_one_headD_le' hbE hbI
  cases htsb : tsBase 1 b with
  | nil => exact (tsBase_one_ne_nil' hbE hbI htsb).elim
  | cons u us =>
    rw [htsb] at hpref hhead_b
    simp only [List.cons_append] at hpref
    have hua : u = a := (List.cons.inj hpref).1.symm
    have hle : a ≤ b := by simpa [hua] using hhead_b
    exact hb.not_ge hle

/-- **Unconditional All-Grid Repaired-Wilken `κ`-Jump (`∀ n k : ℕ`):**
for every `n, k : ℕ` and every epsilon `e` in the grid band
`alphaPlusTower n k < e < alphaPlusTower n (k + 1)`:
1. `alphaPlusTip n k * ω < fixedOps.kappa [] e`;
2. `(trackingPair [] (alphaPlusTower n k)).total < fixedOps.kappa [] e`;
3. `fixedOps.kappa [] e < alphaPlusTower n (k + 1)`. -/
theorem repaired_kappa_jump_in_alphaPlus_band (n k : ℕ) {e : O} (heE : IsEps e)
    (hlo : alphaPlusTower n k < e) (hhi : e < alphaPlusTower n (k + 1)) :
    alphaPlusTip n k * ω < fixedOps.kappa [] e ∧
    (trackingPair [] (alphaPlusTower n k)).total < fixedOps.kappa [] e ∧
    fixedOps.kappa [] e < alphaPlusTower n (k + 1) := by
  set a := alphaPlusTower n k
  set ap := alphaPlusTower n (k + 1)
  set z := alphaPlusTip n k
  have hapI : ap < infOp 1 := infOp_one.symm ▸ alphaPlusTower_lt_oneInf n (k + 1)
  have heI : e < infOp 1 := hhi.trans hapI
  have hkap_e : fixedOps.kappa [] e = eval [e] :=
    first_sector_fixed_kappa_eval (epsP₁₉ heE) heI
  have hlam_s : IsExtTS (alphaPlusRef n k ++ [ω]) := by
    rw [← (eval_alphaPlusRef_omega n k).2]
    exact tsExt_mem_ExtTS
      (eval_mul_principal (epsP₁₉ (alphaPlusTip_isEps n k)) ⟨isPrincipal_add_omega0, omega0_ne_zero⟩)
  have hlam_e : IsExtTS [e] := by
    let S := singletonScope e heE heI
    have hRS : IsLamRS 0 [e] := by
      simpa [S, singletonScope, Stack.fullRefs, Stack.refs, primaryBlock, segPrefix] using
        S.stack.refs_lam S.legal
    exact ⟨0, lamRS_to_TS hRS (by simp)⟩
  have hlam_ap : IsExtTS [ap] := by
    rw [← tsExt_alphaPlusTower n (k + 1)]
    exact tsExt_mem_ExtTS (epsP₁₉ (isEps_alphaPlusTower n (k + 1)))
  have hlex_lo : SeqLexLT (alphaPlusRef n k ++ [ω]) [e] := by
    cases n with
    | zero => exact List.Lex.rel hlo
    | succ n => exact List.Lex.rel hlo
  have hlt_zw : z * ω < fixedOps.kappa [] e := by
    rw [hkap_e, ← (eval_alphaPlusRef_omega n k).1]
    exact (repaired_thm336.2.2.2.1 _ _ hlam_s hlam_e).1 hlex_lo
  have hlt_wall : (trackingPair [] a).total < fixedOps.kappa [] e := by
    rw [(repaired_alphaPlusTower_global_wall_exact n k).1]
    have hKP : IsAddPrincipal (fixedOps.kappa [] e) := by
      rw [hkap_e]; exact Wilken2021W25Evaluator.evalO_isAddPrincipal [e]
    have hz_lt_zw : z < z * ω := by
      simpa only [mul_one] using
        mul_lt_mul_of_pos_left one_lt_omega0 (one_lt_of_eps (alphaPlusTip_isEps n k)).pos
    exact hKP.1 hlt_zw (hz_lt_zw.trans hlt_zw)
  have hlt_ap : fixedOps.kappa [] e < ap := by
    rw [hkap_e, show ap = eval [ap] from (eval_singleton_alphaPlusTower n (k + 1)).symm]
    exact (repaired_thm336.2.2.2.1 _ _ hlam_e hlam_ap).1 (List.Lex.rel hhi)
  exact ⟨hlt_zw, hlt_wall, hlt_ap⟩

/-- **Post-band argument hypothesis on every `alphaPlusTower (n + 1) k` (`∀ n k : ℕ`):**
`stdΩ 1 * 2 + alphaPlusTower (n + 1) k ≤ arg0 stdΩ (alphaPlusTower (n + 1) k)`,
so `postPhiTwo (alphaPlusTower (n + 1) k) = relPhiTwo (alphaPlusTower (n + 1) k)`. -/
theorem alphaPlusTower_succ_postBand_hyp (n k : ℕ) :
    let a := alphaPlusTower (n + 1) k
    IsEps a ∧ a < oneInf stdΩ ∧ Ω₁ * 2 + a ≤ arg0 stdΩ a ∧
    postPhiTwo a = relPhiTwo a := by
  intro a
  have haE : IsEps a := isEps_alphaPlusTower (n + 1) k
  have haW : a < oneInf stdΩ := alphaPlusTower_lt_oneInf (n + 1) k
  have ha_lt_O1 : a < Ω₁ := haW.trans (oneInf_lt stdLadder)
  have hnest_eps : IsEps (nest stdΩ (n + 2) 1) :=
    (nest_epsilon_generic stdLadder (by omega)).1
  have hO1_lt_nest : Ω₁ < nest stdΩ (n + 2) 1 :=
    (nest_epsilon_generic stdLadder (by omega)).2
  have h2_lt_nest : (2 : O) < nest stdΩ (n + 2) 1 :=
    ((natCast_lt_omega0 2).trans (omega0_lt_Omega_succ stdLadder)).trans hO1_lt_nest
  have hmul_lt : Ω₁ * 2 < nest stdΩ (n + 2) 1 :=
    (epsMult₁₉ hnest_eps).1 hO1_lt_nest h2_lt_nest
  have hadd_lt : Ω₁ * 2 + a < nest stdΩ (n + 2) 1 :=
    (epsP₁₉ hnest_eps).1 hmul_lt (ha_lt_O1.trans hO1_lt_nest)
  have hArg : Ω₁ * 2 + a ≤ arg0 stdΩ a := by
    rw [arg0_alphaPlusTower]
    exact hadd_lt.le.trans le_self_add
  exact ⟨haE, haW, hArg, postPhiTwo_eq_relPhiTwo haE haW hArg⟩

/-- **Level `n = 1` (`BHO` `alphaPlus`-orbit) First-Band Identity & Exact Wall (`∀ k : ℕ`):**
at `a := alphaPlusTower 1 k`, for every `0 < η < postPhiTwo a`, letting `e := postEps a η`:
1. `nextEps a < e < postPhiTwo a < alphaPlusTower 1 (k + 1)`;
2. `tsBase 1 e = [e]` and `tsExt e = [e]`;
3. `fixedOps.kappa [] e = e` (repaired-Wilken `κ` is the identity!);
4. `muBase 1 e = ω` and `lambdaOp stdΩ (baseΩ e) e = e + logend η`;
5. `(trackingPair [] e).total = e * (ω + 1) + (trackingPair [] (logend η)).total`. -/
theorem bhoOrbit_firstBand_kappa_identity_and_wall (k : ℕ) {η : O}
    (hη0 : 0 < η) (hη : η < postPhiTwo (alphaPlusTower 1 k)) :
    let a := alphaPlusTower 1 k
    let e := postEps a η
    nextEps a < e ∧
    e < postPhiTwo a ∧
    tsBase 1 e = [e] ∧
    tsExt e = [e] ∧
    fixedOps.kappa [] e = e ∧
    muBase 1 e = ω ∧
    lambdaOp stdΩ (baseΩ e) e = e + logend η ∧
    (trackingPair [] e).total = e * (ω + 1) + (trackingPair [] (logend η)).total := by
  intro a e
  obtain ⟨haE, haW, haArg, _⟩ := alphaPlusTower_succ_postBand_hyp 0 k
  have hne_lt_e : nextEps a < e := by
    rw [← postEps_zero a]
    exact postEps_strictMono a hη0
  have ha_lt_e : a < e := (lt_nextEps a).trans hne_lt_e
  have he_lt_phi : e < postPhiTwo a := by
    have hfix : postEps a (postPhiTwo a) = postPhiTwo a :=
      (postPhiTwo_isLeast_fixed_point haE haW haArg).1
    exact hfix ▸ postEps_strictMono a hη
  have hphiW : postPhiTwo a < oneInf stdΩ := (postPhiTwo_spec haW).2.2.2
  have heW : e < oneInf stdΩ := he_lt_phi.trans hphiW
  have heI : e < infOp 1 := infOp_one.symm ▸ heW
  have heE : IsEps e := postEps_isEps a η
  have hmu_e : muBase 1 e = ω := muBase_postFirstBand haE haW haArg hη
  have hlam_e : lambdaOp stdΩ (baseΩ e) e = e + logend η :=
    lambdaOp_postFirstBand haE haW haArg hη
  have hts1 : tsBase 1 e = [e] := by
    have hM := lemma_3_21_mult (.inl rfl : IsE1 (1 : O)) (epsP₁₉ heE) (epsMult₁₉ heE)
      (one_lt_of_eps heE) heI
    have hgen : ∀ s : List O, MultPath 1 s e → tsBase 1 e = [e] := by
      intro s H
      cases H with
      | first _ E _ => exact E
      | @step _ b _ _ ep xc cover _ _ =>
        exfalso
        rcases lt_trichotomy b a with hlt | rfl | hgt
        · exact (((muBase_one_lt_alphaPlusTower 1 k ep hlt).trans ha_lt_e).not_ge cover)
        · rw [muBase_one_alphaPlusTower_one k] at cover
          exact hne_lt_e.not_ge cover
        · have hlt_phi : b < postPhiTwo a := xc.trans he_lt_phi
          have hmu_w : muBase 1 b = ω :=
            muBase_eq_omega_in_postBand haE haW haArg hgt hlt_phi ep
          rw [hmu_w] at cover
          have hw : (ω : O) < a := by
            have h1 : (1 : O) < a := one_lt_of_eps haE
            have hlt' := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
            rwa [Ordinal.opow_one, haE] at hlt'
          exact (hw.trans ha_lt_e).not_ge cover
    exact hgen _ hM
  have hseg : upsilonSeg e = (0, 0) := upsilonSeg_eq_zero_iff.2 (heI.trans_eq upsilon_one.symm)
  have hts_ext : tsExt e = [e] := by simpa [tsExt, hseg, upsilon_zero, tsBase] using hts1
  have hev : eval [e] = e := by
    rw [← hts_ext]
    exact repaired_thm336.2.2.1 e (epsP₁₉ heE)
  have hkap : fixedOps.kappa [] e = e := by
    rw [first_sector_fixed_kappa_eval (epsP₁₉ heE) heI, hev]
  have hlog_lt : logend η < e :=
    (logend_le_self η).trans_lt
      (WilkenBridgePostFixedVeblenBand.lt_postEps_of_lt_postPhiTwo haE haW haArg hη)
  have hwall := repaired_wall_of_mu_omega_add_tail heE heI hmu_e hlog_lt hlam_e
  rw [hkap] at hwall
  exact ⟨hne_lt_e, he_lt_phi, hts1, hts_ext, hkap, hmu_e, hlam_e, hwall⟩

/-- **Exact placement of `postPhiTwo (alphaPlusTower (n + 2) k)` strictly below `muBase 1` (`∀ n k : ℕ`):**
at `a := alphaPlusTower (n + 2) k`,
`a < postPhiTwo a = relPhiTwo a < relGammaZero a < relTowerID a 1 ≤ muBase 1 a ≤ alphaPlusTip (n + 2) k < alphaPlusTower (n + 2) (k + 1)`. -/
theorem postPhiTwo_alphaPlusTower_succ_succ_lt_muBase (n k : ℕ) :
    let a := alphaPlusTower (n + 2) k
    a < postPhiTwo a ∧
    postPhiTwo a = relPhiTwo a ∧
    postPhiTwo a < relGammaZero a ∧
    relGammaZero a < relTowerID a 1 ∧
    relTowerID a 1 ≤ muBase 1 a ∧
    postPhiTwo a < muBase 1 a ∧
    muBase 1 a ≤ alphaPlusTip (n + 2) k ∧
    alphaPlusTip (n + 2) k < alphaPlusTower (n + 2) (k + 1) := by
  intro a
  obtain ⟨haE, haW, _, hphi_eq⟩ := alphaPlusTower_succ_postBand_hyp (n + 1) k
  have ha_lt_phi : a < postPhiTwo a := (postPhiTwo_spec haW).2.1
  obtain ⟨_, hphi_lt_g, hg_lt_rt, _⟩ := relGammaZero_spec (.inr haE)
  have hphi_lt_g' : postPhiTwo a < relGammaZero a := hphi_eq ▸ hphi_lt_g
  have hrt_le_mu : relTowerID a 1 ≤ muBase 1 a := by
    rw [muBase_one_alphaPlusTower_succ (n + 1) k,
      ← thetaSup_eq_nest (baseLadder (.inr haE)) (Nat.succ_pos (n + 1))]
    change thetaSup (baseΩ a) 2 0 ≤ thetaSup (baseΩ a) (n + 2) 0
    exact thetaSup_mono (baseLadder (.inr haE)) (by omega) (by omega)
  have hphi_lt_mu : postPhiTwo a < muBase 1 a :=
    (hphi_lt_g'.trans hg_lt_rt).trans_le hrt_le_mu
  have hmu_le_tip : muBase 1 a ≤ alphaPlusTip (n + 2) k := by
    have hmu_eq : muBase 1 a = nest (baseΩ a) (n + 2) 0 := muBase_one_alphaPlusTower_succ (n + 1) k
    have hmem : muBase 1 a ∈ alphaPlusRef (n + 2) k := by
      rw [hmu_eq, alphaPlusRef, muTowerReference]
      simp [a]
    have hlast_eq : (alphaPlusRef (n + 2) k).getLast (alphaPlusRef_ne_nil (n + 2) k) =
        alphaPlusTip (n + 2) k := alphaPlusRef_getLast (n + 2) k
    have hs_eq : alphaPlusRef (n + 2) k =
        (alphaPlusRef (n + 2) k).dropLast ++ [alphaPlusTip (n + 2) k] := by
      rw [← hlast_eq]; exact (List.dropLast_append_getLast _).symm
    rw [hs_eq] at hmem
    rcases List.mem_append.1 hmem with hdl | hsing
    · have hpw := (alphaPlusRef_props (n + 2) k).2.1
      rw [hs_eq] at hpw
      exact ((List.pairwise_append.1 hpw).2.2 _ hdl _ (by simp)).le
    · simp only [List.mem_singleton] at hsing; exact hsing.le
  exact ⟨ha_lt_phi, hphi_eq, hphi_lt_g', hg_lt_rt, hrt_le_mu, hphi_lt_mu, hmu_le_tip,
    alphaPlusTip_lt_succ_right (n + 2) k⟩

/-- **Levels `n ≥ 2` (`alphaPlusTower (n + 2) k`) Length-2 Tracking Sequence Across `(a, postPhiTwo a]` (`∀ n k : ℕ`):**
for every epsilon `e` with `alphaPlusTower (n + 2) k < e ≤ postPhiTwo (alphaPlusTower (n + 2) k)`:
`tsBase 1 e = [a, e]`, `tsExt e = [a, e]`, and `tsBase a e = [e]`. -/
theorem higherGrid_firstBand_tsBase (n k : ℕ) {e : O} (heE : IsEps e)
    (hlo : alphaPlusTower (n + 2) k < e) (hhi : e ≤ postPhiTwo (alphaPlusTower (n + 2) k)) :
    let a := alphaPlusTower (n + 2) k
    tsBase 1 e = [a, e] ∧ tsExt e = [a, e] ∧ tsBase a e = [e] := by
  intro a
  obtain ⟨haE, haW, haArg, _⟩ := alphaPlusTower_succ_postBand_hyp (n + 1) k
  have haI : a < infOp 1 := infOp_one.symm ▸ haW
  have hphi_lt_mu : postPhiTwo a < muBase 1 a :=
    (postPhiTwo_alphaPlusTower_succ_succ_lt_muBase n k).2.2.2.2.2.1
  have he_lt_mu : e < muBase 1 a := hhi.trans_lt hphi_lt_mu
  have hphiW : postPhiTwo a < oneInf stdΩ := (postPhiTwo_spec haW).2.2.2
  have heW : e < oneInf stdΩ := hhi.trans_lt hphiW
  have heI : e < infOp 1 := infOp_one.symm ▸ heW
  have hts_a : tsBase 1 a = [a] := tsBase_one_alphaPlusTower (n + 2) k
  have hM := lemma_3_21_mult (.inl rfl : IsE1 (1 : O)) (epsP₁₉ heE) (epsMult₁₉ heE)
    (one_lt_of_eps heE) heI
  have hF := tsBase_prefix_of_mu (.inl rfl : IsE1 (1 : O)) haE (one_lt_of_eps haE) e hlo
    (epsP₁₉ heE) (epsMult₁₉ heE) heI he_lt_mu.le
  have hts1 : tsBase 1 e = [a, e] := by
    have hgen : ∀ s : List O, MultPath 1 s e → tsBase 1 e = [a, e] := by
      intro s H
      cases H with
      | first _ E _ =>
        obtain ⟨v, _, V, _⟩ := hF
        rw [hts_a, E] at V
        exact (hlo.ne (by simpa using congrArg (fun l : List O => l.headD 0) V.symm)).elim
      | step P ep xc cover E _ =>
        have hcap : ∀ {b : O}, IsEps b → b < e → e ≤ muBase 1 b → b = a := by
          intro b hbe hlt_e hcov
          rcases lt_trichotomy b a with hlt | heq | hgt
          · exact (((muBase_one_lt_alphaPlusTower (n + 2) k hbe hlt).trans hlo).not_ge hcov).elim
          · exact heq
          · have hlt_phi : b < postPhiTwo a := hlt_e.trans_le hhi
            have hmu_w : muBase 1 b = ω :=
              muBase_eq_omega_in_postBand haE haW haArg hgt hlt_phi hbe
            rw [hmu_w] at hcov
            have hw : (ω : O) < a := by
              have h1 : (1 : O) < a := one_lt_of_eps haE
              have hlt' := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
              rwa [Ordinal.opow_one, haE] at hlt'
            exact ((hw.trans hlo).not_ge hcov).elim
        have hba := hcap ep xc cover
        have V := P.tsBase_eq
        rw [hba, hts_a] at V
        rw [E, ← V]; rfl
    exact hgen _ hM
  have hseg : upsilonSeg e = (0, 0) := upsilonSeg_eq_zero_iff.2 (heI.trans_eq upsilon_one.symm)
  have hts_ext : tsExt e = [a, e] := by simpa [tsExt, hseg, upsilon_zero, tsBase] using hts1
  have hts_ae : tsBase a e = [e] := by
    apply tsBase_step_single (.inl rfl) haE (one_lt_of_eps haE) (epsP₁₉ heE) (epsMult₁₉ heE) hlo heI
    change tsBase 1 e = tsBase 1 a ++ [e]
    rw [hts1, hts_a]
    rfl
  exact ⟨hts1, hts_ext, hts_ae⟩

/-- **Levels `n ≥ 2` First-Band Repaired-Wilken Walls (`∀ n k : ℕ`, `∀ η < postPhiTwo (alphaPlusTower (n + 2) k)`):**
at `a := alphaPlusTower (n + 2) k` and `e := postEps a η`, unconditionally:
`tsBase 1 e = [a, e]`, `muBase 1 e = ω`, `lambdaOp stdΩ (baseΩ e) e = e + logend η`,
`(trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) + (trackingPair [] (logend η)).total`,
and `(trackingPair [] a).total < fixedOps.kappa [] e < alphaPlusTower (n + 2) (k + 1)`. -/
theorem higherGrid_firstBand_repaired_wall (n k : ℕ) {η : O}
    (hη : η < postPhiTwo (alphaPlusTower (n + 2) k)) :
    let a := alphaPlusTower (n + 2) k
    let e := postEps a η
    tsBase 1 e = [a, e] ∧
    muBase 1 e = ω ∧
    lambdaOp stdΩ (baseΩ e) e = e + logend η ∧
    (trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) + (trackingPair [] (logend η)).total ∧
    (trackingPair [] a).total < fixedOps.kappa [] e ∧
    fixedOps.kappa [] e < alphaPlusTower (n + 2) (k + 1) := by
  intro a e
  obtain ⟨haE, haW, haArg, _⟩ := alphaPlusTower_succ_postBand_hyp (n + 1) k
  have hlo : a < e := lt_postEps a η
  have hhi : e < postPhiTwo a := by
    have hfix : postEps a (postPhiTwo a) = postPhiTwo a :=
      (postPhiTwo_isLeast_fixed_point haE haW haArg).1
    exact hfix ▸ postEps_strictMono a hη
  have hphi_lt_ap : postPhiTwo a < alphaPlusTower (n + 2) (k + 1) :=
    ((postPhiTwo_alphaPlusTower_succ_succ_lt_muBase n k).2.2.2.2.2.1.trans_le
      (postPhiTwo_alphaPlusTower_succ_succ_lt_muBase n k).2.2.2.2.2.2.1).trans
      (postPhiTwo_alphaPlusTower_succ_succ_lt_muBase n k).2.2.2.2.2.2.2
  have heE : IsEps e := postEps_isEps a η
  have he_lt_ap : e < alphaPlusTower (n + 2) (k + 1) := hhi.trans hphi_lt_ap
  have heI : e < infOp 1 := infOp_one.symm ▸ (he_lt_ap.trans (alphaPlusTower_lt_oneInf (n + 2) (k + 1)))
  have hts := (higherGrid_firstBand_tsBase n k heE hlo hhi.le).1
  have hmu := muBase_postFirstBand haE haW haArg hη
  have hlam := lambdaOp_postFirstBand haE haW haArg hη
  have hlog_lt : logend η < e :=
    (logend_le_self η).trans_lt
      (WilkenBridgePostFixedVeblenBand.lt_postEps_of_lt_postPhiTwo haE haW haArg hη)
  have hwall := repaired_wall_of_mu_omega_add_tail heE heI hmu hlog_lt hlam
  have hjump := repaired_kappa_jump_in_alphaPlus_band (n + 2) k heE hlo he_lt_ap
  exact ⟨hts, hmu, hlam, hwall, hjump.2.1, hjump.2.2⟩

/-- **Higher-Grid `nextEps`-Orbit 4-Way Native/Repaired-Wilken Bridge (`∀ n k j : ℕ`):**
for every `R` presenting `(· ≤ 2)` and every `n, k, j : ℕ`, at
`a := alphaPlusTower (n + 2) k` and `e := nextEps^[j + 1] a`:
1. Exact length-2 tracking sequence `tsBase 1 e = [a, e]` and `tsExt e = [a, e]`;
2. Exact separation chain:
   `a < e < postPhiTwo a < muBase 1 a ≤ alphaPlusTip (n + 2) k < (trackingPair [] a).total < fixedOps.kappa [] e < (trackingPair [] e).total < alphaPlusTower (n + 2) (k + 1)`;
3. Exact repaired-Wilken wall `(trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1)`
   and exact native wall `lhVal e = kappaVal R e * (ω + 1)`;
4. Exact 4-way equivalence between `kappaVal R e = fixedOps.kappa [] e`,
   `∀ ξ ≤ ω, nuVal R e ξ = fixedOps.nu [e] ξ`, `lhVal e = (trackingPair [] e).total`,
   and `lh2 R (nuVal R e (muVal R e)) = (trackingPair [] e).total`. -/
theorem higherGrid_nextEps_orbit_full_bridge
    {R : Rows} (hR : presents (· ≤ 2) false R) (n k j : ℕ) :
    let a := alphaPlusTower (n + 2) k
    let e := nextEps^[j + 1] a
    tsBase 1 e = [a, e] ∧
    tsExt e = [a, e] ∧
    a < e ∧
    e < postPhiTwo a ∧
    (trackingPair [] a).total < fixedOps.kappa [] e ∧
    fixedOps.kappa [] e < (trackingPair [] e).total ∧
    (trackingPair [] e).total < alphaPlusTower (n + 2) (k + 1) ∧
    (trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) ∧
    lhVal e = kappaVal R e * (ω + 1) ∧
    (kappaVal R e = fixedOps.kappa [] e ↔
      ∀ ξ ≤ (ω : O), nuVal R e ξ = fixedOps.nu [e] ξ) ∧
    (kappaVal R e = fixedOps.kappa [] e ↔
      lhVal e = (trackingPair [] e).total) ∧
    (kappaVal R e = fixedOps.kappa [] e ↔
      lh2 R (nuVal R e (muVal R e)) = (trackingPair [] e).total) := by
  intro a e
  obtain ⟨haE, haW, haArg, _⟩ := alphaPlusTower_succ_postBand_hyp (n + 1) k
  have he_eq : e = postEps a (j : O) := by
    change nextEps^[j + 1] a = postEps a (j : O)
    rw [postEps_nat a j]
  have hj_lt_phi : (j : O) < postPhiTwo a := by
    have hlt_a : (j : O) < a :=
      (natCast_lt_omega0 j).trans_le (omega0_le_of_opow_self haE)
    exact hlt_a.trans (postPhiTwo_spec haW).2.1
  have hfb := higherGrid_firstBand_repaired_wall n k hj_lt_phi
  have h0tot : (trackingPair [] 0).total = 0 := by
    have C : (0 : O) < (ω₁ : O) := zero_le.trans_lt
      (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
    rw [trackingPair, if_pos rfl, dif_pos C, globalFix.eq_def, dif_pos rfl]
    simp [Pair.total]
  have hwall_e : (trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) := by
    rw [he_eq, hfb.2.2.2.1, logend_nat j, h0tot, add_zero]
  have he_lt_phi : e < postPhiTwo a := by
    rw [he_eq]
    have hfix : postEps a (postPhiTwo a) = postPhiTwo a :=
      (postPhiTwo_isLeast_fixed_point haE haW haArg).1
    exact hfix ▸ postEps_strictMono a hj_lt_phi
  have hlo : a < e := he_eq ▸ lt_postEps a (j : O)
  have heE : IsEps e := he_eq ▸ postEps_isEps a (j : O)
  have hts_both := higherGrid_firstBand_tsBase n k heE hlo he_lt_phi.le
  have hkap_lo : (trackingPair [] a).total < fixedOps.kappa [] e := he_eq ▸ hfb.2.2.2.2.1
  have hkap_hi : fixedOps.kappa [] e < alphaPlusTower (n + 2) (k + 1) := he_eq ▸ hfb.2.2.2.2.2
  have hkap_pos : (0 : O) < fixedOps.kappa [] e :=
    (zero_le.trans_lt (repaired_alphaPlusTower_global_wall_exact (n + 2) k).2.2.1).trans hkap_lo
  have hkap_lt_tot : fixedOps.kappa [] e < (trackingPair [] e).total := by
    rw [hwall_e]
    have h1_lt : (1 : O) < ω + 1 := one_lt_omega0.trans (Order.lt_succ ω)
    simpa only [mul_one] using mul_lt_mul_of_pos_left h1_lt hkap_pos
  have htot_lt_ap : (trackingPair [] e).total < alphaPlusTower (n + 2) (k + 1) := by
    rw [hwall_e, mul_add, mul_one]
    have hapE := isEps_alphaPlusTower (n + 2) (k + 1)
    have hw_lt : (ω : O) < alphaPlusTower (n + 2) (k + 1) := by
      have h1 : (1 : O) < alphaPlusTower (n + 2) (k + 1) := one_lt_of_eps hapE
      have hlt' := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
      rwa [Ordinal.opow_one, hapE] at hlt'
    exact (epsP₁₉ hapE).1 ((epsMult₁₉ hapE).1 hkap_hi hw_lt) hkap_hi
  have he_succ : e = nextEps (nextEps^[j] a) := Function.iterate_succ_apply' nextEps j a
  have hprev_lt : nextEps^[j] a < oneInf stdΩ := by
    have hlt_e : nextEps^[j] a < e := he_succ ▸ lt_nextEps (nextEps^[j] a)
    exact hlt_e.trans (he_lt_phi.trans (postPhiTwo_spec haW).2.2.2)
  have h4 := global_nextEps_four_way_equivalence hR hprev_lt
  rw [← he_succ] at h4
  exact ⟨hts_both.1, hts_both.2.1, hlo, he_lt_phi, hkap_lo, hkap_lt_tot, htot_lt_ap,
    hwall_e, h4.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1⟩

end GridBarriersAndPostBandDichotomy

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Verification (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaPlusOne : NONote := ⟨.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨.oadd nOmega.val 1 nOmegaPlusOne.val, by decide⟩

/-- Concrete `< ε₀` calibration checks via `R1Calculator` (`by decide`):
`endpoint ω = ω + 1` and `endpoint (ω^ω) = ω^ω + ω + 1`. -/
theorem r1_calc_grid_sanity :
    endpoint nOmega.val = nOmegaPlusOne.val ∧
    intervalCheck nOmega nOmegaPlusOne = true ∧
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val ∧
    intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by
  decide

end R1CalculatorChecks

#print axioms alphaPlusTower_eq_thetaLim
#print axioms locLen_alphaPlusTower_eq_one
#print axioms fixedOps_kappa_alphaPlusTower
#print axioms argD_and_argE_alphaPlusTower
#print axioms zetaDeg_alphaPlusTower
#print axioms muBase_one_alphaPlusTower_zero
#print axioms lambdaOp_alphaPlusTower_zero
#print axioms muBase_one_alphaPlusTower_succ
#print axioms muBase_one_alphaPlusTower_one
#print axioms lambdaOp_alphaPlusTower_succ
#print axioms eval_alphaPlusRef_take_eq_last
#print axioms eval_alphaPlusRef_omega
#print axioms repaired_alphaPlusTower_trackingPair_exact
#print axioms repaired_alphaPlusTower_global_wall_exact
#print axioms repaired_bhoOrbit_global_wall_exact
#print axioms muBase_one_lt_alphaPlusTower
#print axioms repaired_kappa_jump_in_alphaPlus_band
#print axioms alphaPlusTower_succ_postBand_hyp
#print axioms bhoOrbit_firstBand_kappa_identity_and_wall
#print axioms postPhiTwo_alphaPlusTower_succ_succ_lt_muBase
#print axioms higherGrid_firstBand_tsBase
#print axioms higherGrid_firstBand_repaired_wall
#print axioms higherGrid_nextEps_orbit_full_bridge
#print axioms r1_calc_grid_sanity

end
end LogicUnity.CrossRepo.WilkenBridgeAlphaPlusTowerGrid
