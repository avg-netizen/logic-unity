import LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls
import LogicUnity.CrossRepo.WilkenBridgeGlobalNextEpsHigherTower
import LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand
import LogicUnity.CrossRepo.WilkenBridgeSuccEpsAndE4Walls
import LogicUnity.CrossRepo.WilkenBridgeFirstBandLimitWalls
import LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero
import LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand
import LogicUnity.CrossRepo.HeightRichTowerBands
import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import LogicUnity.CrossRepo.Wilken2021W102IntrinsicCountableAdditiveCut
import LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
import LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
import LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure
import LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection
import R1Calculator

/-!
# WILKEN-BRIDGE: All-Level Higher-Tower `muBase 1` Barriers, Repaired-Wilken `κ`-Jump,
Length-2 Tracking Sequences Across `(towerID (n + 2), postPhiTwo (towerID (n + 2))]`,
and Exact Higher-Tower `nextEps`-Orbit & First-Limit-Epsilon Walls

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

## Main Results

1. **All-Level `muBase 1` Barriers & Unconditional Repaired-Wilken `κ`-Jump (`Section 1`):**
   - `muBase_one_lt_towerID` & `muBase_one_lt_alphaPlus_towerID`: for every `n : ℕ`, every
     epsilon `b < towerID n` satisfies `muBase 1 b < towerID n`, and every epsilon
     `b < alphaPlus stdΩ (towerID n)` satisfies `muBase 1 b < alphaPlus stdΩ (towerID n)`.
   - `repaired_kappa_jump_in_tower_band`: for every `n : ℕ` and every epsilon `e` in the
     tower band `towerID n < e < alphaPlus stdΩ (towerID n)`, unconditionally:
     `towerTip 1 n * ω < fixedOps.kappa [] e`,
     `(trackingPair [] (towerID n)).total < fixedOps.kappa [] e`, and
     `fixedOps.kappa [] e < alphaPlus stdΩ (towerID n)`.

2. **Exact Post-Fixed-Point Identification `postPhiTwo b = relPhiTwo b` & Length-2 Tracking
   Sequences Across Every Higher-Tower First Band (`Section 2`):**
   - `postPhiTwo_eq_relPhiTwo`: for every epsilon `b < oneInf stdΩ` satisfying
     `stdΩ 1 * 2 + b ≤ arg0 stdΩ b` (including `Γ₀`, `SVO`, `LVO`, `BHO`, and all
     `towerID (n + 1)`), `postPhiTwo b = relPhiTwo b`.
   - `postPhiTwo_towerID_succ_succ_lt_muBase`: for every `n : ℕ`, letting `a := towerID (n + 2)`,
     `a < postPhiTwo a = relPhiTwo a < relGammaZero a < relTowerID a 1 ≤ muBase 1 a ≤ towerTip 1 (n + 2) < alphaPlus stdΩ a`.
   - `higherTower_firstBand_tsBase`: for every `n : ℕ` and every epsilon `e` with
     `towerID (n + 2) < e ≤ postPhiTwo (towerID (n + 2))`,
     `tsBase 1 e = [towerID (n + 2), e]`, `tsExt e = [towerID (n + 2), e]`, and
     `tsBase (towerID (n + 2)) e = [e]`.

3. **Self-Contained `μ = ω` Repaired-Wilken Wall & Higher-Tower First-Band Walls (`Section 3`):**
   - `repaired_wall_of_mu_omega_add_tail`: for every epsilon `e < infOp 1` with `muBase 1 e = ω`
     and `lambdaOp stdΩ (baseΩ e) e = e + z` (`z < e`), without assuming `fixedOps.kappa [] e = e`,
     `(trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) + (trackingPair [] z).total`.
   - `higherTower_firstBand_repaired_wall`: for every `n : ℕ` and every `η < postPhiTwo (towerID (n + 2))`,
     at `e := postEps (towerID (n + 2)) η`:
     `tsBase 1 e = [towerID (n + 2), e]`, `muBase 1 e = ω`,
     `lambdaOp stdΩ (baseΩ e) e = e + logend η`,
     `(trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) + (trackingPair [] (logend η)).total`,
     and `(trackingPair [] (towerID (n + 2))).total < fixedOps.kappa [] e < alphaPlus stdΩ (towerID (n + 2))`.

4. **Higher-Tower `nextEps`-Orbit 4-Way Native/Repaired-Wilken Equivalence & First Limit Epsilon
   Separation (`Section 4`):**
   - `higherTower_nextEps_orbit_full_bridge`: for every `R` presenting `(· ≤ 2)` and every
     `n, k : ℕ`, at `a := towerID (n + 2)` and `e := nextEps^[k + 1] a`:
     full tracking-sequence identity `tsBase 1 e = [a, e]`, full repaired-Wilken separation chain
     `a < e < postPhiTwo a < relGammaZero a < relTowerID a 1 ≤ muBase 1 a ≤ towerTip 1 (n + 2) < (trackingPair [] a).total < fixedOps.kappa [] e < (trackingPair [] e).total < alphaPlus stdΩ a < towerID (n + 3)`,
     exact native/repaired-Wilken wall formulas, and exact 4-way equivalence between
     `kappaVal R e = fixedOps.kappa [] e`, `∀ ξ ≤ ω, nuVal R e ξ = fixedOps.nu [e] ξ`,
     `lhVal e = (trackingPair [] e).total`, and `lh2 R (nuVal R e (muVal R e)) = (trackingPair [] e).total`
     (plus order-preserving wall monotonicity).
   - `higherTower_first_limit_eps_bridge`: at the first higher-tower limit epsilon
     `e_ω := postEps (towerID (n + 2)) ω` (`∀ n : ℕ`), proves unconditionally
     `tsBase 1 e_ω = [towerID (n + 2), e_ω]`, `muBase 1 e_ω = ω ≤ muVal R e_ω`,
     `lambdaOp stdΩ (baseΩ e_ω) e_ω = e_ω + 1`,
     `(trackingPair [] e_ω).total = fixedOps.kappa [] e_ω * (ω + 1) + 1`,
     `(trackingPair [] (towerID (n + 2))).total < fixedOps.kappa [] e_ω < (trackingPair [] e_ω).total < alphaPlus stdΩ (towerID (n + 2))`,
     and on the native side `e_ω < chainValue (n + 4) < kappaVal R e_ω` (confirming that
     unlike `BHO = towerID 1`, both native and repaired-Wilken `κ` jump strictly above the
     identity at `postEps (towerID (n + 2)) ω`).

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 5`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeHigherTowerBands

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open HeightChainUpper (answer)
open DotWilkenHeight (towerID towerID_eq_thetaSup towerID_lt_W)
open DotWilkenHeightTowerDescent (muTowerReference muTowerReference_length muTowerReference_valid)
open HeightRichTowerBands
  (alphaPlus_towerID_eq towerID_lt_alphaPlus_towerID alphaPlus_towerID_lt_succ
   alphaPlus_towerID_lt_oneInf isEps_alphaPlus_towerID tsExt_towerID tsExt_alphaPlus_towerID
   eval_singleton_towerID eval_singleton_alphaPlus_towerID
   muTowerReference_head eval_muTowerReference_take_in_band)
open HeightRichWilkenMuTowerExact (muBase_one_towerID_succ)
open HeightRelBaseWilkenMuTower (relTowerID relTowerID_zero_of_eps)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open HeightStopsNextEpsIter (nextEpsIter nextEpsIter_limit)
open RnCarlsonRow2Recurrence (muVal nuVal lh2 omega0_le_muVal)
open RnKappaRecursion (kappaVal lhVal lhVal_lt_kappaVal_of_lt)
open RnChainVeblenCube (chainValue)
open DotWilkenBridgePrincipalGridBound (first_sector_fixed_kappa_eval)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula)
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor singletonScope)
open Wilken2021W25Evaluator (repaired_thm336)
open Wilken2021W26PrincipalComponents (eval)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W102IntrinsicCountableAdditiveCut (intrinsic_additive_cut)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W177CriticalKappaEvaluation (local_kappa_at_stack_base tracking_pair_from_state)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)
open Wilken2021W197PublicScopeProjection (virtual_state_is_global)
open WilkenBridgeHigherTowerWalls
  (towerTip towerTip_isEps eval_muTowerReference_eq_towerTip eval_muTowerReference_omega
   eval_muTowerReference_take_eq_last muTowerReference_props muTowerReference_ne_nil
   muTowerReference_getLast
   repaired_tower_global_wall_exact repaired_tower_global_wall_in_band
   fixedOps_kappa_towerID fixedOps_kappa_alphaPlus_towerID)
open WilkenBridgeGlobalNextEpsHigherTower
  (lambdaOp_nextEps_eq global_nextEps_mu_bridge fixedOps_nu_eps_nat fixedOps_nu_eps_omega
   global_nextEps_nu_iff_kappa towerID_all_level_unconditional_bridge
   higher_tower_nextEps_orbit_mu_agrees_kappa_jumps)
open WilkenBridgeSuccEpsAndE4Walls (native_wall_nextEps_all_A nextEps_zetaDeg_zero)
open WilkenBridgeFirstBandLimitWalls (trackingPair_nat_total)
open WilkenBridgeRelativeFirstBand
  (relPhiTwo relEpsAbove relPhiTwo_spec relPhiTwo_isLeast_fixed_point)
open WilkenBridgeRelativeGammaZero (relGammaZero relGammaZero_spec)
open WilkenBridgePostFixedVeblenBand
  (postEps postPhiTwo postEps_zero postEps_add_one postEps_limit postEps_strictMono
   postEps_isEps lt_postEps postEps_nat postPhiTwo_spec postPhiTwo_isLeast_fixed_point
   postPhiTwo_lt_towerID_succ muBase_postFirstBand muBase_eq_omega_in_postBand
   lambdaOp_postFirstBand towerID_succ_postBand_hyp)

noncomputable section
set_option maxHeartbeats 2000000

/-! ### Section 1: All-Level `muBase 1` Barriers & Repaired-Wilken `κ`-Jump Across `(towerID n, alphaPlus stdΩ (towerID n))` -/

section TowerBandBarriersAndKappaJump

private theorem tsBase_one_eq_tsExt {x : O} (hx : x < infOp 1) :
    tsBase 1 x = tsExt x := by
  have hseg : upsilonSeg x = (0, 0) :=
    upsilonSeg_eq_zero_iff.2 (hx.trans_eq upsilon_one.symm)
  simp [tsExt, hseg, upsilon_zero, tsBase]

private theorem tsBase_one_ne_nil {b : O} (hbE : IsEps b) (hbI : b < infOp 1) :
    tsBase 1 b ≠ [] := by
  have hM := lemma_3_21_mult (.inl rfl : IsE1 (1 : O)) (epsP₁₉ hbE) (epsMult₁₉ hbE)
    (one_lt_of_eps hbE) hbI
  have hgen : ∀ s : List O, MultPath 1 s b → tsBase 1 b ≠ [] := by
    intro s H
    cases H with
    | first _ E _ => rw [E]; simp
    | step _ _ _ _ E _ => rw [E]; simp
  exact hgen _ hM

private theorem tsBase_one_headD_le {x : O} (hxE : IsEps x) (hxI : x < infOp 1) :
    (tsBase 1 x).headD 0 ≤ x := by
  have hM := lemma_3_21_mult (.inl rfl : IsE1 (1 : O)) (epsP₁₉ hxE) (epsMult₁₉ hxE)
    (one_lt_of_eps hxE) hxI
  have hstep : ∀ {b y : O} {s' : List O},
      tsBase 1 y = s' ++ [y] → tsBase 1 b = s' → b < y →
      (tsBase 1 b).headD 0 ≤ b → (tsBase 1 y).headD 0 ≤ y := by
    intro b y s' hE hP hlt ih
    rw [hE, ← hP]
    cases hts : tsBase 1 b with
    | nil => simp
    | cons u us =>
      simp only [List.cons_append, List.headD_cons]
      have hu : u ≤ b := by simpa [hts] using ih
      exact hu.trans hlt.le
  have hgen : ∀ (s : List O) (y : O), MultPath 1 s y → (tsBase 1 y).headD 0 ≤ y := by
    intro s y H
    induction H with
    | first _ E _ =>
      rw [E]; simp
    | step P _ xc _ E _ ih =>
      exact hstep E P.tsBase_eq xc ih
  exact hgen _ _ hM

/-- **All-level `muBase 1` barrier at `towerID n` (`∀ n : ℕ`):**
no epsilon ordinal strictly below `towerID n` can have `muBase 1 b ≥ towerID n`. -/
theorem muBase_one_lt_towerID (n : ℕ) {b : O} (hbE : IsEps b) (hb : b < towerID n) :
    muBase 1 b < towerID n := by
  by_contra hge
  push Not at hge
  have haE : IsEps (towerID n) := by
    rw [towerID_eq_thetaSup]; exact HeightTowerLocChains.isEps_thetaSup n
  have haI : towerID n < infOp 1 := infOp_one.symm ▸ towerID_lt_W n
  have hbI : b < infOp 1 := hb.trans haI
  obtain ⟨v, _, hpref, _⟩ :=
    tsBase_prefix_of_mu (.inl rfl : IsE1 (1 : O)) hbE (one_lt_of_eps hbE) (towerID n) hb
      (epsP₁₉ haE) (epsMult₁₉ haE) haI hge
  have hts_a : tsBase 1 (towerID n) = [towerID n] :=
    (tsBase_one_eq_tsExt haI).trans (tsExt_towerID n)
  rw [hts_a] at hpref
  have hhead_b : (tsBase 1 b).headD 0 ≤ b := tsBase_one_headD_le hbE hbI
  cases htsb : tsBase 1 b with
  | nil => exact (tsBase_one_ne_nil hbE hbI htsb).elim
  | cons u us =>
    rw [htsb] at hpref hhead_b
    simp only [List.cons_append] at hpref
    have hua : u = towerID n := (List.cons.inj hpref).1.symm
    have hle : towerID n ≤ b := by simpa [hua] using hhead_b
    exact hb.not_ge hle

/-- **All-level `muBase 1` barrier at `alphaPlus stdΩ (towerID n)` (`∀ n : ℕ`):**
no epsilon ordinal strictly below `alphaPlus stdΩ (towerID n)` can have
`muBase 1 b ≥ alphaPlus stdΩ (towerID n)`. -/
theorem muBase_one_lt_alphaPlus_towerID (n : ℕ) {b : O} (hbE : IsEps b)
    (hb : b < alphaPlus stdΩ (towerID n)) :
    muBase 1 b < alphaPlus stdΩ (towerID n) := by
  by_contra hge
  push Not at hge
  set ap := alphaPlus stdΩ (towerID n)
  have hapE : IsEps ap := isEps_alphaPlus_towerID n
  have hapI : ap < infOp 1 := infOp_one.symm ▸ alphaPlus_towerID_lt_oneInf n
  have hbI : b < infOp 1 := hb.trans hapI
  obtain ⟨v, _, hpref, _⟩ :=
    tsBase_prefix_of_mu (.inl rfl : IsE1 (1 : O)) hbE (one_lt_of_eps hbE) ap hb
      (epsP₁₉ hapE) (epsMult₁₉ hapE) hapI hge
  have hts_ap : tsBase 1 ap = [ap] :=
    (tsBase_one_eq_tsExt hapI).trans (tsExt_alphaPlus_towerID n)
  rw [hts_ap] at hpref
  have hhead_b : (tsBase 1 b).headD 0 ≤ b := tsBase_one_headD_le hbE hbI
  cases htsb : tsBase 1 b with
  | nil => exact (tsBase_one_ne_nil hbE hbI htsb).elim
  | cons u us =>
    rw [htsb] at hpref hhead_b
    simp only [List.cons_append] at hpref
    have hua : u = ap := (List.cons.inj hpref).1.symm
    have hle : ap ≤ b := by simpa [hua] using hhead_b
    exact hb.not_ge hle

/-- **Unconditional All-Level Repaired-Wilken `κ`-Jump Across Every Tower Band (`∀ n : ℕ`):**
for every `n : ℕ` and every epsilon `e` with `towerID n < e < alphaPlus stdΩ (towerID n)`:
1. `towerTip 1 n * ω < fixedOps.kappa [] e`;
2. `(trackingPair [] (towerID n)).total < fixedOps.kappa [] e`;
3. `fixedOps.kappa [] e < alphaPlus stdΩ (towerID n)`. -/
theorem repaired_kappa_jump_in_tower_band (n : ℕ) {e : O} (heE : IsEps e)
    (hlo : towerID n < e) (hhi : e < alphaPlus stdΩ (towerID n)) :
    towerTip 1 n * ω < fixedOps.kappa [] e ∧
    (trackingPair [] (towerID n)).total < fixedOps.kappa [] e ∧
    fixedOps.kappa [] e < alphaPlus stdΩ (towerID n) := by
  set a := towerID n
  set ap := alphaPlus stdΩ a
  set z := towerTip 1 n
  have hapI : ap < infOp 1 := infOp_one.symm ▸ alphaPlus_towerID_lt_oneInf n
  have heI : e < infOp 1 := hhi.trans hapI
  have hkap_e : fixedOps.kappa [] e = eval [e] :=
    first_sector_fixed_kappa_eval (epsP₁₉ heE) heI
  have hlam_s : IsExtTS (muTowerReference 1 (n + 1) ++ [ω]) := by
    have hze : IsEps z := towerTip_isEps (.inl rfl) n
    have hzI : z < infOp 1 := WilkenBridgeHigherTowerWalls.towerTip_lt_infOp (.inl rfl) n
    have hts_ext : tsExt z = muTowerReference 1 (n + 1) := (eval_muTowerReference_eq_towerTip n).2
    have hts : tsBase 1 z = muTowerReference 1 (n + 1) := (tsBase_one_eq_tsExt hzI).trans hts_ext
    have hs_ne : muTowerReference 1 (n + 1) ≠ [] := muTowerReference_ne_nil 1 n
    have hs_eq : muTowerReference 1 (n + 1) = (muTowerReference 1 (n + 1)).dropLast ++ [z] := by
      change muTowerReference 1 (n + 1) = (muTowerReference 1 (n + 1)).dropLast ++ [towerTip 1 n]
      rw [← muTowerReference_getLast 1 n]
      exact (List.dropLast_append_getLast hs_ne).symm
    have hts_split : tsBase 1 z = (muTowerReference 1 (n + 1)).dropLast ++ [z] := hts.trans hs_eq
    have hprev_lt : (muTowerReference 1 (n + 1)).dropLast.reverse.headD 1 < z := by
      cases hdl : (muTowerReference 1 (n + 1)).dropLast.reverse with
      | nil => exact one_lt_of_eps hze
      | cons u us =>
        have hu_mem : u ∈ (muTowerReference 1 (n + 1)).dropLast := by
          have : u ∈ (muTowerReference 1 (n + 1)).dropLast.reverse := by rw [hdl]; simp
          exact List.mem_reverse.1 this
        have hpw : List.Pairwise (· < ·) (muTowerReference 1 (n + 1)) :=
          (muTowerReference_props (.inl rfl : IsE1 (1 : O)) n).2.1
        rw [hs_eq] at hpw
        exact (List.pairwise_append.1 hpw).2.2 u hu_mem z (by simp)
    have hjoin := case2_join_base (.inl rfl : IsE1 (1 : O)) (epsP₁₉ hze)
      (one_lt_of_eps hze) hzI (c := (muTowerReference 1 (n + 1)).dropLast) hts_split hze hprev_lt
      (one_lt_of_eps hze) hzI [ω] (by simp)
      (show InMNF [ω] from ⟨by simp, by
        intro x hx; simp at hx; subst hx
        exact ⟨multPrincipal_edges.2, ⟨isPrincipal_add_omega0, omega0_ne_zero⟩⟩⟩)
      (by intro x hx; simp at hx; subst hx; exact omega0_le_of_opow_self hze)
      (by simp only [List.prod_singleton, show z = towerTip 1 n from rfl,
            WilkenBridgeHigherTowerWalls.muBase_one_towerTip n]; exact le_rfl)
    rw [hts] at hjoin
    have hzwI : z * ω < infOp 1 :=
      (epsMult₁₉ (opow_infOp (.inl rfl))).1 hzI ((omega0_le_of_opow_self hze).trans_lt hzI)
    have hts_zw : tsExt (z * ω) = muTowerReference 1 (n + 1) ++ [ω] := by
      rw [← tsBase_one_eq_tsExt hzwI]
      simpa only [List.prod_singleton] using hjoin
    rw [← hts_zw]
    exact tsExt_mem_ExtTS (eval_mul_principal (epsP₁₉ hze) ⟨isPrincipal_add_omega0, omega0_ne_zero⟩)
  have hlam_e : IsExtTS [e] := by
    let S := singletonScope e heE heI
    have hRS : IsLamRS 0 [e] := by
      simpa [S, singletonScope, Stack.fullRefs, Stack.refs, primaryBlock, segPrefix] using
        S.stack.refs_lam S.legal
    exact ⟨0, lamRS_to_TS hRS (by simp)⟩
  have hlam_ap : IsExtTS [ap] := by
    rw [← tsExt_alphaPlus_towerID n]
    exact tsExt_mem_ExtTS (epsP₁₉ (isEps_alphaPlus_towerID n))
  have hlex_lo : SeqLexLT (muTowerReference 1 (n + 1) ++ [ω]) [e] := by
    have hcons : muTowerReference 1 (n + 1) ++ [ω] = a :: (muTowerReference a n ++ [ω]) := by
      simp only [muTowerReference, List.cons_append, baseΩ_one, a, towerID_eq_thetaSup,
        thetaSup_eq_nest stdLadder (Nat.succ_pos n)]
    rw [hcons]
    exact List.Lex.rel hlo
  have hlt_zw : z * ω < fixedOps.kappa [] e := by
    rw [hkap_e, ← eval_muTowerReference_omega n]
    exact (repaired_thm336.2.2.2.1 _ _ hlam_s hlam_e).1 hlex_lo
  have hlt_wall : (trackingPair [] a).total < fixedOps.kappa [] e := by
    rw [(repaired_tower_global_wall_exact n).1]
    have hKP : IsAddPrincipal (fixedOps.kappa [] e) := by
      rw [hkap_e]; exact Wilken2021W25Evaluator.evalO_isAddPrincipal [e]
    have hz_lt_zw : z < z * ω := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 (one_lt_of_eps (towerTip_isEps (.inl rfl) n)).pos
    exact hKP.1 hlt_zw (hz_lt_zw.trans hlt_zw)
  have hlt_ap : fixedOps.kappa [] e < ap := by
    rw [hkap_e, show ap = eval [ap] from (eval_singleton_alphaPlus_towerID n).symm]
    exact (repaired_thm336.2.2.2.1 _ _ hlam_e hlam_ap).1 (List.Lex.rel hhi)
  exact ⟨hlt_zw, hlt_wall, hlt_ap⟩

end TowerBandBarriersAndKappaJump

/-! ### Section 2: `postPhiTwo b = relPhiTwo b` & Length-2 Tracking Sequences Across Every Higher-Tower First Band -/

section HigherTowerFirstBandTracking

/-- **Exact identification `postPhiTwo b = relPhiTwo b`:**
for every epsilon `b < oneInf stdΩ` satisfying `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`
(which includes `Γ₀`, `SVO`, `LVO`, `BHO = towerID 1`, and every `towerID (n + 1)`),
the absolute-base post-fixed-point Veblen threshold `postPhiTwo b` equals the
relative-base first Veblen fixed point `relPhiTwo b`. -/
theorem postPhiTwo_eq_relPhiTwo {b : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) :
    postPhiTwo b = relPhiTwo b := by
  have h1 := postPhiTwo_isLeast_fixed_point hbE hbW hbArg
  have h2 := relPhiTwo_isLeast_fixed_point (.inr hbE)
  have heq_set : {η : O | postEps b η = η} = {η : O | relEpsAbove b η = η} := by
    ext η
    simp only [Set.mem_setOf_eq, postEps, relEpsAbove, relTowerID_zero_of_eps hbE]
  rw [heq_set] at h1
  exact h1.unique h2

/-- **Exact placement of `postPhiTwo (towerID (n + 2))` strictly below `muBase 1 (towerID (n + 2))`:**
for every `n : ℕ`, letting `a := towerID (n + 2)`,
`a < postPhiTwo a = relPhiTwo a < relGammaZero a < relTowerID a 1 ≤ muBase 1 a ≤ towerTip 1 (n + 2) < alphaPlus stdΩ a`. -/
theorem postPhiTwo_towerID_succ_succ_lt_muBase (n : ℕ) :
    let a := towerID (n + 2)
    a < postPhiTwo a ∧
    postPhiTwo a = relPhiTwo a ∧
    postPhiTwo a < relGammaZero a ∧
    relGammaZero a < relTowerID a 1 ∧
    relTowerID a 1 ≤ muBase 1 a ∧
    postPhiTwo a < muBase 1 a ∧
    muBase 1 a ≤ towerTip 1 (n + 2) ∧
    towerTip 1 (n + 2) < alphaPlus stdΩ a := by
  intro a
  obtain ⟨haE, haW, haArg, _⟩ := towerID_succ_postBand_hyp (n + 1)
  have ha_lt_phi : a < postPhiTwo a := (postPhiTwo_spec haW).2.1
  have hphi_eq : postPhiTwo a = relPhiTwo a := postPhiTwo_eq_relPhiTwo haE haW haArg
  obtain ⟨_, hphi_lt_g, hg_lt_rt, _⟩ := relGammaZero_spec (.inr haE)
  have hphi_lt_g' : postPhiTwo a < relGammaZero a := hphi_eq ▸ hphi_lt_g
  have hrt_le_mu : relTowerID a 1 ≤ muBase 1 a := by
    rw [muBase_one_towerID_succ (n + 1)]
    change thetaSup (baseΩ a) 2 0 ≤ thetaSup (baseΩ a) (n + 2) 0
    exact thetaSup_mono (baseLadder (.inr haE)) (by omega) (by omega)
  have hphi_lt_mu : postPhiTwo a < muBase 1 a :=
    (hphi_lt_g'.trans hg_lt_rt).trans_le hrt_le_mu
  have hmu_le_tip : muBase 1 a ≤ towerTip 1 (n + 2) := by
    have htake2 := eval_muTowerReference_take_eq_last (n + 2) (k := 2) (by decide) (by omega)
    have htake_full := eval_muTowerReference_take_eq_last (n + 2) (k := n + 3) (by omega) le_rfl
    have hmu_eq : muBase 1 a = nest (baseΩ a) (n + 2) 0 := by
      rw [muBase_one_towerID_succ (n + 1), thetaSup_eq_nest (baseLadder (.inr haE)) (Nat.succ_pos (n + 1))]
    have hmem : muBase 1 a ∈ muTowerReference 1 (n + 3) := by
      rw [hmu_eq, muTowerReference]
      simp only [baseΩ_one, List.mem_cons]
      right
      have hhead : nest stdΩ (n + 2 + 1) 0 = a := by
        rw [← thetaSup_eq_nest stdLadder (Nat.succ_pos (n + 2)), ← towerID_eq_thetaSup]
      rw [hhead, muTowerReference]
      simp
    have hlast_eq : (muTowerReference 1 (n + 3)).getLast (muTowerReference_ne_nil 1 (n + 2)) =
        towerTip 1 (n + 2) := muTowerReference_getLast 1 (n + 2)
    have hs_eq : muTowerReference 1 (n + 3) =
        (muTowerReference 1 (n + 3)).dropLast ++ [towerTip 1 (n + 2)] := by
      rw [← hlast_eq]; exact (List.dropLast_append_getLast _).symm
    rw [hs_eq] at hmem
    rcases List.mem_append.1 hmem with hdl | hsing
    · have hpw := (muTowerReference_props (.inl rfl : IsE1 (1 : O)) (n + 2)).2.1
      rw [hs_eq] at hpw
      exact ((List.pairwise_append.1 hpw).2.2 _ hdl _ (by simp)).le
    · simp only [List.mem_singleton] at hsing; exact hsing.le
  have htip_lt_ap : towerTip 1 (n + 2) < alphaPlus stdΩ a := by
    have hband := eval_muTowerReference_take_in_band (n + 2) (k := n + 3) (by omega) le_rfl
    have htake : (muTowerReference 1 (n + 3)).take (n + 3) = muTowerReference 1 (n + 3) :=
      List.take_of_length_le (muTowerReference_length 1 (n + 3)).le
    dsimp only at hband
    rw [htake, (eval_muTowerReference_eq_towerTip (n + 2)).1] at hband
    exact hband.2.2.1
  exact ⟨ha_lt_phi, hphi_eq, hphi_lt_g', hg_lt_rt, hrt_le_mu, hphi_lt_mu, hmu_le_tip, htip_lt_ap⟩

/-- **Exact length-2 tracking sequence across every higher-tower first Veblen band (`∀ n : ℕ`):**
for every `n : ℕ`, letting `a := towerID (n + 2)`, and every epsilon `e` with
`a < e ≤ postPhiTwo a`, unconditionally:
`tsBase 1 e = [a, e]`, `tsExt e = [a, e]`, and `tsBase a e = [e]`. -/
theorem higherTower_firstBand_tsBase (n : ℕ) {e : O} (heE : IsEps e)
    (hlo : towerID (n + 2) < e) (hhi : e ≤ postPhiTwo (towerID (n + 2))) :
    let a := towerID (n + 2)
    tsBase 1 e = [a, e] ∧ tsExt e = [a, e] ∧ tsBase a e = [e] := by
  intro a
  obtain ⟨haE, haW, haArg, _⟩ := towerID_succ_postBand_hyp (n + 1)
  have haI : a < infOp 1 := infOp_one.symm ▸ haW
  have hphi_lt_mu : postPhiTwo a < muBase 1 a := (postPhiTwo_towerID_succ_succ_lt_muBase n).2.2.2.2.2.1
  have he_lt_mu : e < muBase 1 a := hhi.trans_lt hphi_lt_mu
  have hphiW : postPhiTwo a < oneInf stdΩ := (postPhiTwo_spec haW).2.2.2
  have heW : e < oneInf stdΩ := hhi.trans_lt hphiW
  have heI : e < infOp 1 := infOp_one.symm ▸ heW
  have hts_a : tsBase 1 a = [a] := (tsBase_one_eq_tsExt haI).trans (tsExt_towerID (n + 2))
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
          · exact (((muBase_one_lt_towerID (n + 2) hbe hlt).trans hlo).not_ge hcov).elim
          · exact heq
          · have hlt_phi : b < postPhiTwo a := hlt_e.trans_le hhi
            have hmu_w : muBase 1 b = ω := muBase_eq_omega_in_postBand haE haW haArg hgt hlt_phi hbe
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
  have hts_ext : tsExt e = [a, e] := (tsBase_one_eq_tsExt heI).symm.trans hts1
  have hts_ae : tsBase a e = [e] := by
    apply tsBase_step_single (.inl rfl) haE (one_lt_of_eps haE) (epsP₁₉ heE) (epsMult₁₉ heE) hlo heI
    change tsBase 1 e = tsBase 1 a ++ [e]
    rw [hts1, hts_a]
    rfl
  exact ⟨hts1, hts_ext, hts_ae⟩

end HigherTowerFirstBandTracking

/-! ### Section 3: General `μ = ω` Repaired-Wilken Wall & Higher-Tower First-Band Repaired-Wilken Walls -/

section GeneralMuOmegaAndFirstBandWalls

private theorem empty_tracking_zero_total : (trackingPair [] 0).total = 0 := by
  have C : (0 : O) < (ω₁ : O) := zero_le.trans_lt
    (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  rw [trackingPair, if_pos rfl, dif_pos C, globalFix.eq_def, dif_pos rfl]
  simp [Pair.total]

private theorem erased_tail_evaluates_globally_of_lt_inf {a : O} (haI : a < infOp 1)
    (s : State primaryBlock) (S : s.stack = .push .unit a) (X : s.x < a) :
    localCountableFix s = trackingPair [] s.x := by
  have floor := primary_floor
  have I : s.x < infOp 1 := X.trans haI
  let u : State primaryBlock := ⟨.unit, s.x, trivial,
    by change s.x ≤ infOp primaryBlock.floor; rw [floor]; exact I.le,
    by change s.x < infOp primaryBlock.floor; rw [floor]; exact I⟩
  have F := repaired_erase_above s.x s u a rfl rfl S X
  have ct : s.x < (ω₁ : O) := I.trans
    (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  rw [F, trackingPair, if_pos rfl, dif_pos ct]
  exact virtual_state_is_global u rfl ct

private theorem localCountableFix_at_stack_base {e : O} (he : IsEps e) (heI : e < infOp 1)
    (s : State primaryBlock) (hst : s.stack = (singletonScope e he heI).stack) (hsx : s.x = e) :
    localCountableFix s = (fixedOps.kappa [] e, 0) := by
  have hsb : s.stack.base = e := by rw [hst]; rfl
  have h1 : (localCountableFix s).1 = fixedOps.kappa [] e := by
    have hloc := local_kappa_at_stack_base s.stack s.legal
      (by rw [hst]; change [e] ≠ []; simp) (hsb.symm ▸ he)
    have hrefs : s.stack.fullRefs = [e] := by rw [hst]; rfl
    have heq_s : s = ⟨s.stack, s.stack.base, s.legal, stack_base_cap s.legal,
        lt_infOp (s.stack.baseE s.legal)⟩ := by
      cases s with
      | mk st x leg cap ins =>
        dsimp only at hsx hsb
        have hxb : x = st.base := hsx.trans hsb.symm
        subst hxb; rfl
    rw [heq_s]
    exact hloc.trans (by rw [hrefs]; exact (first_sector_fixed_kappa_eval (epsP₁₉ he) heI).symm)
  have h2 : (localCountableFix s).2 = 0 := by
    rw [localCountableFix, localFix_unfold, repairedBody, body]
    simp [selectPlan, hsx, hsb, epsP₁₉ he, (one_lt_of_eps he).pos.ne']
  exact Prod.ext h1 h2

private theorem fixedOps_kappa_isAddPrincipal {e : O} (he : IsEps e) (heI : e < infOp 1) :
    IsAddPrincipal (fixedOps.kappa [] e) ∧ (0 : O) < fixedOps.kappa [] e := by
  rw [first_sector_fixed_kappa_eval (epsP₁₉ he) heI]
  have hP : IsAddPrincipal (eval [e]) := Wilken2021W25Evaluator.evalO_isAddPrincipal [e]
  exact ⟨hP, pos_iff_ne_zero.2 hP.2⟩

/-- **General `μ = ω` repaired-Wilken global wall formula (`∀ e < infOp 1`):**
without assuming `fixedOps.kappa [] e = e`, if `muBase 1 e = ω` and
`lambdaOp stdΩ (baseΩ e) e = e + z` (`z < e`), then
`(trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) + (trackingPair [] z).total`. -/
theorem repaired_wall_of_mu_omega_add_tail {e z : O} (he : IsEps e) (heI : e < infOp 1)
    (hmu : muBase 1 e = ω) (hz : z < e) (hlam : lambdaOp stdΩ (baseΩ e) e = e + z) :
    (trackingPair [] e).total =
      fixedOps.kappa [] e * (ω + 1) + (trackingPair [] z).total := by
  let S := singletonScope e he heI
  have hcap : S.stack.cap = e + z := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ e) e = e + z
    rw [primary_floor, baseΩ_one, hlam]
  have hin : e + z < infOp e := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) he (one_lt_of_eps he) heI
  let s : State primaryBlock := ⟨S.stack, e + z, S.legal,
    by change e + z ≤ S.stack.cap; rw [hcap],
    by change e + z < infOp S.stack.base; exact hin⟩
  have htp : trackingPair [e] (lambdaOp stdΩ (baseΩ e) e) = localCountableFix s := by
    rw [hlam]
    exact tracking_pair_from_state s (by change [e] ≠ []; simp)
  have hlam_tot : (trackingPair [e] (lambdaOp stdΩ (baseΩ e) e)).total =
      fixedOps.kappa [] e + (trackingPair [] z).total := by
    rw [htp]
    by_cases hz0 : z = 0
    · have hsx : s.x = e := by change e + z = e; rw [hz0, add_zero]
      rw [localCountableFix_at_stack_base he heI s rfl hsx, hz0, empty_tracking_zero_total, add_zero]
      simp [Pair.total]
    · have hep : (0 : O) < e := (one_lt_of_eps he).pos
      have J : e < s.x := by
        change e < e + z
        simpa only [add_zero] using (add_lt_add_iff_left e).2 (pos_iff_ne_zero.2 hz0)
      have nz : s.x ≠ 0 := (hep.trans J).ne'
      have notP : ¬ IsAddPrincipal s.x := fun p => (p.1 J (hz.trans J)).ne rfl
      have hlog : log ω s.x = e := by
        refine (log_eq_iff one_lt_omega0 nz e).2 ⟨he.le.trans le_self_add, ?_⟩
        rw [opow_add_one, he]
        have U : e + z < e * 2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 hz
        exact U.trans ((Ordinal.isNormal_mul_right hep).strictMono
          (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
      let C := chosenCut s nz notP
      have U := intrinsic_additive_cut s nz notP
      change C.g = ω ^ log ω s.x ∧ C.d = s.x - ω ^ log ω s.x at U
      rw [hlog, he] at U
      have hD : C.d = z := U.2.trans (Ordinal.add_sub_cancel e z)
      have hP := localCountableFix_at_stack_base he heI (s.cut C.g C.gle) rfl U.1
      have hDlt : (s.cut C.d C.dle).x < e := by change C.d < e; rwa [hD]
      have hT := erased_tail_evaluates_globally_of_lt_inf heI (s.cut C.d C.dle) rfl hDlt
      change localCountableFix (s.cut C.d C.dle) = trackingPair [] C.d at hT
      have hT' : localCountableFix (s.cut C.d C.dle) = trackingPair [] z :=
        hT.trans (congrArg (trackingPair []) hD)
      rw [localCountableFix, fixed_sum _ s nz notP]
      change Pair.total ((localCountableFix (s.cut C.g C.gle)).total +
        (localCountableFix (s.cut C.d C.dle)).1, (localCountableFix (s.cut C.d C.dle)).2) = _
      rw [hP, hT']
      simp only [Pair.total, add_zero, add_assoc]
  have hM1 : (1 : O) < muBase 1 e := hmu ▸ one_lt_omega0
  rw [global_epsilon_wall_formula he heI hM1, hmu, fixedOps_nu_eps_omega he heI, hlam_tot]
  obtain ⟨hKP, hKpos⟩ := fixedOps_kappa_isAddPrincipal he heI
  have hKlt : fixedOps.kappa [] e < fixedOps.kappa [] e * ω := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 hKpos
  have hPω : IsPrincipal (· + ·) (fixedOps.kappa [] e * ω) :=
    (eval_mul_principal hKP ⟨isPrincipal_add_omega0, omega0_ne_zero⟩).1
  rw [← add_assoc, ← add_assoc, hPω.add_eq_right hKlt, ← mul_add_one]

/-- **Higher-tower first-band repaired-Wilken wall & `κ`-jump (`∀ n : ℕ`, `∀ η < postPhiTwo (towerID (n + 2))`):**
for every `n : ℕ` and `η < postPhiTwo (towerID (n + 2))`, letting `a := towerID (n + 2)` and
`e := postEps a η`:
1. `tsBase 1 e = [a, e]` and `tsBase a e = [e]`;
2. `muBase 1 e = ω` and `lambdaOp stdΩ (baseΩ e) e = e + logend η`;
3. `(trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) + (trackingPair [] (logend η)).total`;
4. `(trackingPair [] a).total < fixedOps.kappa [] e < alphaPlus stdΩ a` and
   `fixedOps.kappa [] e < (trackingPair [] e).total`. -/
theorem higherTower_firstBand_repaired_wall (n : ℕ) {η : O}
    (hη : η < postPhiTwo (towerID (n + 2))) :
    let a := towerID (n + 2)
    let e := postEps a η
    tsBase 1 e = [a, e] ∧
    tsBase a e = [e] ∧
    muBase 1 e = ω ∧
    lambdaOp stdΩ (baseΩ e) e = e + logend η ∧
    (trackingPair [] e).total =
      fixedOps.kappa [] e * (ω + 1) + (trackingPair [] (logend η)).total ∧
    (trackingPair [] a).total < fixedOps.kappa [] e ∧
    fixedOps.kappa [] e < (trackingPair [] e).total ∧
    fixedOps.kappa [] e < alphaPlus stdΩ a := by
  intro a e
  obtain ⟨haE, haW, haArg, _⟩ := towerID_succ_postBand_hyp (n + 1)
  have heE : IsEps e := postEps_isEps a η
  have ha_lt_e : a < e := lt_postEps a η
  have he_lt_phi : e < postPhiTwo a := by
    have hfix : postEps a (postPhiTwo a) = postPhiTwo a :=
      (postPhiTwo_isLeast_fixed_point haE haW haArg).1
    exact hfix ▸ postEps_strictMono a hη
  have hphi_lt_ap : postPhiTwo a < alphaPlus stdΩ a :=
    (postPhiTwo_towerID_succ_succ_lt_muBase n).2.2.2.2.2.1.trans
      ((postPhiTwo_towerID_succ_succ_lt_muBase n).2.2.2.2.2.2.1.trans_lt
        (postPhiTwo_towerID_succ_succ_lt_muBase n).2.2.2.2.2.2.2)
  have he_lt_ap : e < alphaPlus stdΩ a := he_lt_phi.trans hphi_lt_ap
  have heW : e < oneInf stdΩ := he_lt_ap.trans (alphaPlus_towerID_lt_oneInf (n + 2))
  have heI : e < infOp 1 := infOp_one.symm ▸ heW
  obtain ⟨hts1, _, hts_ae⟩ := higherTower_firstBand_tsBase n heE ha_lt_e he_lt_phi.le
  have hmu : muBase 1 e = ω := muBase_postFirstBand haE haW haArg hη
  have hlam : lambdaOp stdΩ (baseΩ e) e = e + logend η := lambdaOp_postFirstBand haE haW haArg hη
  have hlog_lt_e : logend η < e := by
    have hη_lt_e : η < e := WilkenBridgePostFixedVeblenBand.lt_postEps_of_lt_postPhiTwo haE haW haArg hη
    exact (logend_le_self η).trans_lt hη_lt_e
  have hwall := repaired_wall_of_mu_omega_add_tail heE heI hmu hlog_lt_e hlam
  obtain ⟨_, hwall_lt_k, hk_lt_ap⟩ := repaired_kappa_jump_in_tower_band (n + 2) heE ha_lt_e he_lt_ap
  have hk_lt_tot : fixedOps.kappa [] e < (trackingPair [] e).total := by
    rw [hwall]
    obtain ⟨_, hKpos⟩ := fixedOps_kappa_isAddPrincipal heE heI
    have h1 : fixedOps.kappa [] e < fixedOps.kappa [] e * (ω + 1) := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left
        (one_lt_omega0.trans (lt_add_of_pos_right ω zero_lt_one)) hKpos
    exact h1.trans_le le_self_add
  exact ⟨hts1, hts_ae, hmu, hlam, hwall, hwall_lt_k, hk_lt_tot, hk_lt_ap⟩

end GeneralMuOmegaAndFirstBandWalls

/-! ### Section 4: Higher-Tower `nextEps`-Orbit 4-Way Native/Repaired-Wilken Equivalence & First Limit Epsilon -/

section HigherTowerOrbitAndFirstLimit

private theorem mul_omega_add_one_le_iff (a b : O) :
    a * (ω + 1) ≤ b * (ω + 1) ↔ a ≤ b := by
  constructor
  · intro hle
    by_contra! hgt
    have hlt : b * (ω + 1) < a * (ω + 1) := by
      calc b * (ω + 1) = b * ω + b := mul_add_one b ω
        _ < b * ω + a := (add_lt_add_iff_left (b * ω)).2 hgt
        _ ≤ a * ω + a := add_le_add (mul_le_mul_left hgt.le ω) le_rfl
        _ = a * (ω + 1) := (mul_add_one a ω).symm
    exact hlt.not_ge hle
  · intro hle
    exact mul_le_mul_left hle (ω + 1)

private theorem mul_omega_add_one_eq_iff (a b : O) :
    a * (ω + 1) = b * (ω + 1) ↔ a = b := by
  constructor
  · intro h
    exact le_antisymm ((mul_omega_add_one_le_iff a b).1 h.le)
      ((mul_omega_add_one_le_iff b a).1 h.ge)
  · intro h; rw [h]

private theorem nextEps_iter_lt_oneInf {x : O} (hx : x < oneInf stdΩ) (k : ℕ) :
    nextEps^[k] x < oneInf stdΩ := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simpa only [baseΩ_one] using
      WilkenBridgeGlobalNextEpsHigherTower.nextEps_lt_oneInf_baseΩ (.inl rfl)
        (by simpa only [baseΩ_one] using ih)

private theorem omega0_lt_of_eps {x : O} (hx : IsEps x) : (ω : O) < x := by
  have hlt := (Ordinal.isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps hx)
  rwa [Ordinal.opow_one, hx] at hlt

/-- **Higher-Tower `nextEps`-Orbit Full Bridge & 4-Way Equivalence (`∀ n, k : ℕ`):**
for every `R` presenting `(· ≤ 2)` and every `n, k : ℕ`, at `a := towerID (n + 2)` and
`e := nextEps^[k + 1] a`:
1. Exact tracking sequence: `tsBase 1 e = [a, e]` and `tsBase a e = [e]`.
2. Full repaired-Wilken separation chain:
   `a < e < postPhiTwo a < muBase 1 a ≤ towerTip 1 (n + 2) < (trackingPair [] a).total < fixedOps.kappa [] e < (trackingPair [] e).total < alphaPlus stdΩ a < towerID (n + 3)`.
3. Unconditional exact walls and `μ` agreement:
   `muVal R e = ω = muBase 1 e`,
   `lhVal e = kappaVal R e * (ω + 1) = lh2 R (nuVal R e (muVal R e))`,
   `(trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1)`, and
   `e < chainValue (n + 4) < kappaVal R e`.
4. Exact 4-way native-vs-repaired-Wilken equivalence:
   `kappaVal R e = fixedOps.kappa [] e`
   `↔ (∀ ξ ≤ ω, nuVal R e ξ = fixedOps.nu [e] ξ)`
   `↔ lhVal e = (trackingPair [] e).total`
   `↔ lh2 R (nuVal R e (muVal R e)) = (trackingPair [] e).total`.
5. Order-preserving monotonicity between native and repaired-Wilken walls:
   `kappaVal R e ≤ fixedOps.kappa [] e ↔ lhVal e ≤ (trackingPair [] e).total` and
   `fixedOps.kappa [] e ≤ kappaVal R e ↔ (trackingPair [] e).total ≤ lhVal e`. -/
theorem higherTower_nextEps_orbit_full_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    (n k : ℕ) :
    let a := towerID (n + 2)
    let e := nextEps^[k + 1] a
    tsBase 1 e = [a, e] ∧
    tsBase a e = [e] ∧
    e < postPhiTwo a ∧
    postPhiTwo a < muBase 1 a ∧
    (trackingPair [] a).total < fixedOps.kappa [] e ∧
    fixedOps.kappa [] e < (trackingPair [] e).total ∧
    (trackingPair [] e).total < alphaPlus stdΩ a ∧
    alphaPlus stdΩ a < towerID (n + 3) ∧
    e < chainValue (n + 4) ∧
    chainValue (n + 4) < kappaVal R e ∧
    muVal R e = ω ∧
    muBase 1 e = ω ∧
    lhVal e = kappaVal R e * (ω + 1) ∧
    lh2 R (nuVal R e (muVal R e)) = lhVal e ∧
    (trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) ∧
    (kappaVal R e = fixedOps.kappa [] e ↔
      ∀ ξ ≤ ω, nuVal R e ξ = fixedOps.nu [e] ξ) ∧
    (kappaVal R e = fixedOps.kappa [] e ↔
      lhVal e = (trackingPair [] e).total) ∧
    (kappaVal R e = fixedOps.kappa [] e ↔
      lh2 R (nuVal R e (muVal R e)) = (trackingPair [] e).total) ∧
    (kappaVal R e ≤ fixedOps.kappa [] e ↔
      lhVal e ≤ (trackingPair [] e).total) ∧
    (fixedOps.kappa [] e ≤ kappaVal R e ↔
      (trackingPair [] e).total ≤ lhVal e) := by
  intro a e
  obtain ⟨haE, haW, haArg, _⟩ := towerID_succ_postBand_hyp (n + 1)
  have hprevW : nextEps^[k] a < oneInf stdΩ := nextEps_iter_lt_oneInf haW k
  have hprevA : nextEps^[k] a < A := answer.symm ▸ hprevW
  have he_eq : e = nextEps (nextEps^[k] a) := Function.iterate_succ_apply' nextEps k a
  have he_post : e = postEps a (k : O) := (postEps_nat a k).symm
  have hk_lt_phi : (k : O) < postPhiTwo a := by
    have h0 : (k : O) < ω := natCast_lt_omega0 k
    have hw : ω < a := omega0_lt_of_eps haE
    exact (h0.trans hw).trans (postPhiTwo_spec haW).2.1
  have hFB := higherTower_firstBand_repaired_wall n hk_lt_phi
  dsimp only at hFB
  rw [← he_post] at hFB
  have hlog_k : logend (k : O) = 0 := by
    cases k with
    | zero => simp [logend]
    | succ j =>
      have hsucc : ((j + 1 : ℕ) : O) = (j : O) + 1 := by simp
      rw [hsucc, logend_add_one]
  have hwall_e : (trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) := by
    simpa only [hlog_k, empty_tracking_zero_total, add_zero] using hFB.2.2.2.2.1
  have he_lt_phi : e < postPhiTwo a := by
    rw [he_post]
    have hfix : postEps a (postPhiTwo a) = postPhiTwo a :=
      (postPhiTwo_isLeast_fixed_point haE haW haArg).1
    exact hfix ▸ postEps_strictMono a hk_lt_phi
  have htot_lt_ap : (trackingPair [] e).total < alphaPlus stdΩ a := by
    rw [hwall_e]
    have hapE : IsEps (alphaPlus stdΩ a) := isEps_alphaPlus_towerID (n + 2)
    have hω1_lt : (ω : O) + 1 < alphaPlus stdΩ a := by
      have hw : ω < a := omega0_lt_of_eps haE
      exact (isSuccLimit_of_eps hapE).succ_lt (hw.trans (towerID_lt_alphaPlus_towerID (n + 2)))
    exact (epsMult₁₉ hapE).1 hFB.2.2.2.2.2.2.2 hω1_lt
  have hO := higher_tower_nextEps_orbit_mu_agrees_kappa_jumps hR n k
  dsimp only at hO
  have hN := native_wall_nextEps_all_A hR hprevA
  dsimp only at hN
  rw [← he_eq] at hN
  have hnu_iff : kappaVal R e = fixedOps.kappa [] e ↔
      ∀ ξ ≤ ω, nuVal R e ξ = fixedOps.nu [e] ξ := by
    rw [he_eq]
    exact (global_nextEps_nu_iff_kappa hR hprevW).symm
  have hwall_iff : kappaVal R e = fixedOps.kappa [] e ↔
      lhVal e = (trackingPair [] e).total := by
    rw [hN.2.1, hwall_e]
    exact (mul_omega_add_one_eq_iff _ _).symm
  have hlh2_iff : kappaVal R e = fixedOps.kappa [] e ↔
      lh2 R (nuVal R e (muVal R e)) = (trackingPair [] e).total := by
    rw [hN.2.2]
    exact hwall_iff
  have hle1 : kappaVal R e ≤ fixedOps.kappa [] e ↔
      lhVal e ≤ (trackingPair [] e).total := by
    rw [hN.2.1, hwall_e]
    exact (mul_omega_add_one_le_iff _ _).symm
  have hle2 : fixedOps.kappa [] e ≤ kappaVal R e ↔
      (trackingPair [] e).total ≤ lhVal e := by
    rw [hN.2.1, hwall_e]
    exact (mul_omega_add_one_le_iff _ _).symm
  exact ⟨hFB.1, hFB.2.1, he_lt_phi,
    (postPhiTwo_towerID_succ_succ_lt_muBase n).2.2.2.2.2.1,
    hFB.2.2.2.2.2.1, hFB.2.2.2.2.2.2.1, htot_lt_ap, alphaPlus_towerID_lt_succ (n + 2),
    hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2.2.1, hO.2.2.2.2.2.2.1,
    hN.2.1, hN.2.2, hwall_e, hnu_iff, hwall_iff, hlh2_iff, hle1, hle2⟩

/-- **First Higher-Tower Limit Epsilon `e_ω := postEps (towerID (n + 2)) ω` (`∀ n : ℕ`):**
unlike `BHO = towerID 1` (where both `kappaVal R` and `fixedOps.kappa []` return to the
identity at `postEps BHO ω`), at every higher tower level `a := towerID (n + 2)`:
1. `tsBase 1 e_ω = [a, e_ω]` and `tsBase a e_ω = [e_ω]`;
2. `muBase 1 e_ω = ω ≤ muVal R e_ω` and `lambdaOp stdΩ (baseΩ e_ω) e_ω = e_ω + 1`;
3. `(trackingPair [] e_ω).total = fixedOps.kappa [] e_ω * (ω + 1) + 1`;
4. `(trackingPair [] a).total < fixedOps.kappa [] e_ω < (trackingPair [] e_ω).total < alphaPlus stdΩ a`;
5. On the native side, `e_ω < chainValue (n + 4) < kappaVal R e_ω`, so both native and
   repaired-Wilken `κ` jump strictly above the identity at `e_ω`. -/
theorem higherTower_first_limit_eps_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) :
    let a := towerID (n + 2)
    let e := postEps a ω
    tsBase 1 e = [a, e] ∧
    tsBase a e = [e] ∧
    muBase 1 e = ω ∧
    ω ≤ muVal R e ∧
    lambdaOp stdΩ (baseΩ e) e = e + 1 ∧
    (trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) + 1 ∧
    (trackingPair [] a).total < fixedOps.kappa [] e ∧
    fixedOps.kappa [] e < (trackingPair [] e).total ∧
    (trackingPair [] e).total < alphaPlus stdΩ a ∧
    e ≤ muVal R a ∧
    e ≤ chainValue (n + 4) ∧
    chainValue (n + 4) < kappaVal R e ∧
    e < kappaVal R e := by
  intro a e
  obtain ⟨haE, haW, haArg, _⟩ := towerID_succ_postBand_hyp (n + 1)
  have hω_lt_a : ω < a := omega0_lt_of_eps haE
  have hω_lt_phi : ω < postPhiTwo a := hω_lt_a.trans (postPhiTwo_spec haW).2.1
  have hFB := higherTower_firstBand_repaired_wall n hω_lt_phi
  dsimp only at hFB
  have hlog_ω : logend (ω : O) = 1 := by
    simpa only [opow_one] using (mu_log_pow (1 : O))
  have htp1 : (trackingPair [] 1).total = 1 := by
    simpa using trackingPair_nat_total 1
  have hlam : lambdaOp stdΩ (baseΩ e) e = e + 1 := by
    simpa only [hlog_ω] using hFB.2.2.2.1
  have hwall : (trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) + 1 := by
    simpa only [hlog_ω, htp1] using hFB.2.2.2.2.1
  have htot_lt_ap : (trackingPair [] e).total < alphaPlus stdΩ a := by
    rw [hwall]
    have hapE : IsEps (alphaPlus stdΩ a) := isEps_alphaPlus_towerID (n + 2)
    have hω1_lt : (ω : O) + 1 < alphaPlus stdΩ a :=
      (isSuccLimit_of_eps hapE).succ_lt (hω_lt_a.trans (towerID_lt_alphaPlus_towerID (n + 2)))
    have hmul_lt : fixedOps.kappa [] e * (ω + 1) < alphaPlus stdΩ a :=
      (epsMult₁₉ hapE).1 hFB.2.2.2.2.2.2.2 hω1_lt
    exact (isSuccLimit_of_eps hapE).succ_lt hmul_lt
  have he_lt_phi : e < postPhiTwo a := by
    have hfix : postEps a (postPhiTwo a) = postPhiTwo a :=
      (postPhiTwo_isLeast_fixed_point haE haW haArg).1
    exact hfix ▸ postEps_strictMono a hω_lt_phi
  have heW : e < oneInf stdΩ := he_lt_phi.trans (postPhiTwo_spec haW).2.2.2
  have heA : e < A := answer.symm ▸ heW
  have heE : IsEps e := postEps_isEps a ω
  have hω_le_mu : ω ≤ muVal R e := omega0_le_muVal hR heA heE
  have hle_mu : e ≤ muVal R a := by
    change postEps a ω ≤ muVal R a
    rw [postEps_limit a Ordinal.isSuccLimit_omega0]
    refine Ordinal.iSup_le fun γ => ?_
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 γ.2
    rw [hk, postEps_nat a k]
    exact (higher_tower_nextEps_orbit_mu_agrees_kappa_jumps hR n k).1.le
  have hle_cv : e ≤ chainValue (n + 4) := by
    change postEps a ω ≤ chainValue (n + 4)
    rw [postEps_limit a Ordinal.isSuccLimit_omega0]
    refine Ordinal.iSup_le fun γ => ?_
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 γ.2
    rw [hk, postEps_nat a k]
    exact (higher_tower_nextEps_orbit_mu_agrees_kappa_jumps hR n k).2.2.1.le
  have hcv_lt_k : chainValue (n + 4) < kappaVal R e := by
    have hlh_a : lhVal a = chainValue (n + 4) :=
      (towerID_all_level_unconditional_bridge hR).2.1 (n + 2) |>.1
    rw [← hlh_a]
    exact lhVal_lt_kappaVal_of_lt hR (lt_postEps a ω) heA
  exact ⟨hFB.1, hFB.2.1, hFB.2.2.1, hω_le_mu, hlam, hwall,
    hFB.2.2.2.2.2.1, hFB.2.2.2.2.2.2.1, htot_lt_ap, hle_mu, hle_cv, hcv_lt_k,
    hle_cv.trans_lt hcv_lt_k⟩

end HigherTowerOrbitAndFirstLimit

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaMul2 : NONote := ⟨.oadd nOne.val 2 .zero, by decide⟩
private def nOmegaPowOmegaPlusOmega : NONote :=
  ⟨.oadd nOmega.val 1 nOmega.val, by decide⟩
private def nOmegaPowOmegaPlusOmegaEnd : NONote :=
  ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩
private def nOmegaPowOmegaMul2 : NONote :=
  ⟨.oadd nOmegaMul2.val 1 .zero, by decide⟩
private def nOmegaPowOmegaMul2End : NONote :=
  ⟨.oadd nOmegaMul2.val 1 (.oadd nOne.val 2 nOne.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω^ω + ω) = ω^ω + ω + 1` (checked directly in the kernel via `by decide`). -/
theorem r1calc_omega_pow_omega_plus_omega :
    endpoint nOmegaPowOmegaPlusOmega.val = nOmegaPowOmegaPlusOmegaEnd.val ∧
    intervalCheck nOmegaPowOmegaPlusOmega nOmegaPowOmegaPlusOmegaEnd = true := by decide

/-- Below `ε₀`: `endpoint (ω^(ω·2)) = ω^(ω·2) + ω·2 + 1` (checked directly in the kernel via `by decide`). -/
theorem r1calc_omega_pow_omega_mul2 :
    endpoint nOmegaPowOmegaMul2.val = nOmegaPowOmegaMul2End.val ∧
    intervalCheck nOmegaPowOmegaMul2 nOmegaPowOmegaMul2End = true := by decide

end R1CalculatorChecks

end

#print axioms muBase_one_lt_towerID
#print axioms muBase_one_lt_alphaPlus_towerID
#print axioms repaired_kappa_jump_in_tower_band
#print axioms postPhiTwo_eq_relPhiTwo
#print axioms postPhiTwo_towerID_succ_succ_lt_muBase
#print axioms higherTower_firstBand_tsBase
#print axioms repaired_wall_of_mu_omega_add_tail
#print axioms higherTower_firstBand_repaired_wall
#print axioms higherTower_nextEps_orbit_full_bridge
#print axioms higherTower_first_limit_eps_bridge
#print axioms r1calc_omega_pow_omega_plus_omega
#print axioms r1calc_omega_pow_omega_mul2

end LogicUnity.CrossRepo.WilkenBridgeHigherTowerBands
