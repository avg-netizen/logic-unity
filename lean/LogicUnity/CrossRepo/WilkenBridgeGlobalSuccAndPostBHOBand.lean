import LogicUnity.CrossRepo.WilkenBridgeGlobalNextEpsHigherTower
import LogicUnity.CrossRepo.WilkenBridgeSuccEpsAndE4Walls
import LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit
import LogicUnity.CrossRepo.WilkenBridgePostFixedVeblenBand
import LogicUnity.CrossRepo.WilkenBridgeFirstBandLimitWalls
import LogicUnity.CrossRepo.DotWilkenBridgeOmegaCopy
import LogicUnity.CrossRepo.DotWilkenBridgeFirstLimit
import LogicUnity.CrossRepo.DotSecondEpsilonExactMu
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy
import LogicUnity.CrossRepo.Wilken2021W102IntrinsicCountableAdditiveCut
import LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure
import LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection
import R1Calculator

/-!
# WILKEN-BRIDGE: Global Core-Wide Successor-Epsilon 4-Way Equivalence, Exact BHO Orbit Wall Closure,
and Post-BHO First Veblen Band `(nextEps BHO, postPhiTwo BHO]` Wall Reduction & Limit-Epsilon Bridge

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

## Main Results

1. **General `μ = ω` Repaired-Wilken Global Wall Formula (`repaired_wall_of_mu_omega_add_tail`):**
   For **every** epsilon ordinal `e < infOp 1` (`= oneInf stdΩ = A = C`) with `muBase 1 e = ω`
   and `lambdaOp stdΩ (baseΩ e) e = e + z` (`z < e`) — **without** assuming `fixedOps.kappa [] e = e`:
   `(trackingPair [] e).total = fixedOps.kappa [] e * (ω + 1) + (trackingPair [] z).total`.

2. **Global Core-Wide Successor-Epsilon 4-Way Equivalence (`∀ x < oneInf stdΩ = A = C`):**
   - `repaired_wall_nextEps_all_W`: for every `x < oneInf stdΩ`, letting `c := nextEps x`,
     `lambdaOp stdΩ (baseΩ c) c = c` and `(trackingPair [] c).total = fixedOps.kappa [] c * (ω + 1)`.
   - `global_nextEps_four_way_equivalence`: across the **entire** pure-`R₂` core `oneInf stdΩ = A = C`,
     at every successor epsilon `c := nextEps x`, unconditionally
     `muVal R c = ω = muBase 1 c`, `lhVal c = kappaVal R c * (ω + 1) = lh2 R (nuVal R c ω)`, and
     `(trackingPair [] c).total = fixedOps.kappa [] c * (ω + 1)`; moreover:
     - `kappaVal R c = fixedOps.kappa [] c`
       `↔ (∀ ξ ≤ ω, nuVal R c ξ = fixedOps.nu [c] ξ)`
       `↔ lhVal c = (trackingPair [] c).total`
       `↔ lh2 R (nuVal R c (muVal R c)) = (trackingPair [] c).total`,
     - `kappaVal R c ≤ fixedOps.kappa [] c ↔ lhVal c ≤ (trackingPair [] c).total`,
     - `fixedOps.kappa [] c ≤ kappaVal R c ↔ (trackingPair [] c).total ≤ lhVal c`.

3. **Exact 4-Way Closure on the Entire Strictly-Above-`BHO` `nextEps`-Orbit (Closing A-R1919):**
   - `BHO_orbit_exact_four_way_closure` & `BHO_nextEps_nonid_kappa_exact_four_way`:
     for every `k : ℕ`, at `e := nextEps^[k + 1] (towerID 1)` (including the non-identity-`κ` jump
     `c = nextEps (towerID 1)` where `κ(c) = c * c`), closes A-R1919's open upper-bound bracket
     into exact 4-way equality `lhVal e = (trackingPair [] e).total = κ(e) * (ω + 1)` and
     `lh2 R (nuVal R e (muVal R e)) = lhVal e`.

4. **General Post-Fixed-Point First-Band Repaired Wall & Post-`BHO` Band `(nextEps BHO, postPhiTwo BHO]`:**
   - `postFirstBand_repaired_wall_exact`: for every epsilon `b < oneInf stdΩ` with
     `stdΩ 1 * 2 + b ≤ arg0 stdΩ b` (covering `Γ₀`, `SVO`, `LVO`, `BHO = towerID 1`, and every
     higher tower landmark `towerID (n + 1)`) and every `η < postPhiTwo b`,
     `(trackingPair [] (postEps b η)).total = fixedOps.kappa [] (postEps b η) * (ω + 1) + (trackingPair [] (logend η)).total`.
   - `postBHO_firstBand_kappa_fixed`: for **every** epsilon `e` with
     `nextEps (towerID 1) < e ≤ postPhiTwo (towerID 1)`, `tsBase 1 e = [e]` and `fixedOps.kappa [] e = e`.
   - `postBHO_firstBand_repaired_wall_fixed`: for every `1 ≤ η < postPhiTwo (towerID 1)`,
     `(trackingPair [] (postEps (towerID 1) η)).total = postEps (towerID 1) η * (ω + 1) + (trackingPair [] (logend η)).total`,
     with explicit evaluations at `η = ω` (`+ 1`), `η = ω ^ (k + 1)` (`+ (k + 1)`), and `η = ω ^ ω` (`+ ω + 1`).
   - `postBHO_firstLimit_native_bridge`: at the first limit epsilon strictly above `BHO`,
     `e_ω := postEps (towerID 1) ω = nextEpsLimit (towerID 1)`:
     - Unconditionally: `kappaVal R e_ω = fixedOps.kappa [] e_ω = e_ω`, `Stops R e_ω`,
       `TerminalCapClosed R e_ω`, `muBase 1 e_ω = ω ≤ muVal R e_ω`, and
       `(trackingPair [] e_ω).total = e_ω * (ω + 1) + 1`.
     - Sharp native equivalence: `muVal R e_ω = ω ↔ lhVal e_ω < e_ω * (ω : O) ^ (2 : O)`.
     - Under `muVal R e_ω = ω`: full `ν`-agreement `∀ ξ ≤ ω, nuVal R e_ω ξ = fixedOps.nu [e_ω] ξ`
       and the nontrivial `+ 1` tail lower bound
       `(trackingPair [] e_ω).total = e_ω * (ω + 1) + 1 ≤ lhVal e_ω ∧ lhVal e_ω < e_ω * (ω + 2)`.
     *(Scope limit: unconditionally proving `muVal R e_ω ≤ ω` / `lhVal e_ω ≤ e_ω * (ω + 1) + 1`
     strictly above `BHO` remains open.)*

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`)** for the tail values `1, 2, ω`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion (kappaVal lhVal kappaVal_spec lhVal_lt_coreBound)
open RnCarlsonRow2Recurrence (muVal nuVal lh2 omega0_le_muVal muVal_exists_opow)
open DotWilkenHeight (towerID towerID_lt_W towerID_eq_thetaSup)
open HeightChainUpper (answer index)
open HeightStopsTerminalCaps (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightStopsNextEpsTower (nextEpsLimit nextEpsLimit_eq_iSup_shift nextEps_iter_isEps
  nextEps_iter_lt_nextEpsLimit)
open HeightCoreThetaDichotomy (coreBound_isSuccLimit)
open RoadmapHeight (Stops)
open RelativeEdgeStops (addIndec_one relKappa_one_eq boundedExceptions_one)
open RelativeKappaWallRecurrence (relKappa relLh)
open RelativeChartHypBounded (blockLaws_of_exceptional)
open RelativeRowTwoSkeleton (relMuVal relNuVal)
open DotWilkenBridgeNativeMu (relLh_one_eq relMu_one_eq)
open DotSecondEpsilonExactMu (rel_second_index_le_quotient)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula)
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor singletonScope)
open DotWilkenBridgePrincipalGridBound (first_sector_fixed_kappa_eval)
open DotWilkenBridgePaperEnumeration (all_earlier_arith_caps_lt_epsilon_below_BHO)
open DotWilkenBridgeOmegaTerminal (finite_native_nu_at_mu_omega native_nu_omega_exact
  terminal_wall_omega_bounds)
open DotWilkenBridgeOmegaCopy (omegaTail omega_tail_succ_of_cofinal_copy)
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
open WilkenBridgeGlobalNextEpsHigherTower
  (lambdaOp_nextEps_eq global_nextEps_mu_bridge fixedOps_nu_eps_nat
   fixedOps_nu_eps_omega global_nextEps_nu_iff_kappa)
open WilkenBridgeSuccEpsAndE4Walls (native_wall_nextEps_all_A nextEps_zetaDeg_zero)
open WilkenBridgeBHONextEpsOrbit
  (BHO_orbit_full_nu_and_wall_bridge BHO_nextEps_nonid_kappa_full_bridge
   BHO_nextEpsLimit_kappa_agreement)
open WilkenBridgePostFixedVeblenBand
  (postEps postPhiTwo postEps_zero postEps_add_one postEps_limit postEps_strictMono
   postEps_isEps lt_postEps postEps_nat postPhiTwo_spec postPhiTwo_lt_towerID_succ
   lt_postEps_of_lt_postPhiTwo thetaLim_postFirstBand thetaLim_postBand_lt_postPhiTwo
   muBase_postFirstBand muBase_eq_omega_in_postBand zetaDeg_postFirstBand
   lambdaOp_postFirstBand towerID_succ_postBand_hyp postEps_BHO_omega_bridge)
open WilkenBridgeFirstBandLimitWalls (trackingPair_nat_total trackingPair_omega_total)

noncomputable section
set_option maxHeartbeats 2000000

/-! ### Section 1: General `μ = ω` Repaired-Wilken Global Wall Formula -/

section GeneralMuOmegaWall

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

/-- **General `μ = ω` repaired-Wilken global wall formula across the entire first sector `e < infOp 1`:**
for **every** epsilon ordinal `e < infOp 1` (`= oneInf stdΩ`) with `muBase 1 e = ω` and
`lambdaOp stdΩ (baseΩ e) e = e + z` (`z < e`), without assuming `fixedOps.kappa [] e = e`,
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

end GeneralMuOmegaWall

/-! ### Section 2: Global Core-Wide Successor-Epsilon 4-Way Equivalence (`∀ x < oneInf stdΩ = A = C`) -/

section GlobalSuccessorEpsilon

/-- For **every** `x < oneInf stdΩ`, at `c := nextEps x`,
`lambdaOp stdΩ (baseΩ c) c = c` and `(trackingPair [] c).total = fixedOps.kappa [] c * (ω + 1)`. -/
theorem repaired_wall_nextEps_all_W {x : O} (hx : x < oneInf stdΩ) :
    let c := nextEps x
    lambdaOp stdΩ (baseΩ c) c = c ∧
    (trackingPair [] c).total = fixedOps.kappa [] c * (ω + 1) := by
  let c := nextEps x
  have hx1 : x < oneInf (baseΩ 1) := by simpa only [baseΩ_one] using hx
  have hxI : x < infOp 1 := by rwa [infOp_one]
  have hcE : IsEps c := nextEps_isEps x
  have hc1 : (1 : O) < c := one_lt_of_eps hcE
  have hlam0 := (lambdaOp_nextEps_eq (.inl rfl) hx1 hc1).2
  rw [baseΩ_one, nextEps_zetaDeg_zero hxI, add_zero] at hlam0
  have hcW : c < oneInf stdΩ := by
    simpa only [baseΩ_one] using
      WilkenBridgeGlobalNextEpsHigherTower.nextEps_lt_oneInf_baseΩ (.inl rfl) hx1
  have hcI : c < infOp 1 := by rwa [infOp_one]
  have hmu : muBase 1 c = ω :=
    WilkenBridgeGlobalNextEpsHigherTower.muBase_nextEps_eq_omega (.inl rfl) hx1 hc1
  have htot := repaired_wall_of_mu_omega_add_tail hcE hcI hmu (one_lt_of_eps hcE).pos
    (by simpa only [add_zero] using hlam0)
  rw [empty_tracking_zero_total, add_zero] at htot
  exact ⟨hlam0, htot⟩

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

/-- **Global Core-Wide Successor-Epsilon 4-Way Equivalence (`∀ x < oneInf stdΩ = A = C`):**
for every `R` presenting `(· ≤ 2)` and every `x < oneInf stdΩ`, letting `c := nextEps x`:
1. Unconditionally: `muVal R c = ω = muBase 1 c`,
   `lhVal c = kappaVal R c * (ω + 1) = lh2 R (nuVal R c (muVal R c))`, and
   `(trackingPair [] c).total = fixedOps.kappa [] c * (ω + 1)`.
2. Exact 4-way equivalence across the entire core `A = C = W`:
   `kappaVal R c = fixedOps.kappa [] c`
   `↔ (∀ ξ ≤ ω, nuVal R c ξ = fixedOps.nu [c] ξ)`
   `↔ lhVal c = (trackingPair [] c).total`
   `↔ lh2 R (nuVal R c (muVal R c)) = (trackingPair [] c).total`.
3. Order-preserving monotonicity between native and repaired-Wilken walls:
   `kappaVal R c ≤ fixedOps.kappa [] c ↔ lhVal c ≤ (trackingPair [] c).total` and
   `fixedOps.kappa [] c ≤ kappaVal R c ↔ (trackingPair [] c).total ≤ lhVal c`. -/
theorem global_nextEps_four_way_equivalence {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (hx : x < oneInf stdΩ) :
    let c := nextEps x
    muVal R c = ω ∧
    muBase 1 c = ω ∧
    lhVal c = kappaVal R c * (ω + 1) ∧
    lh2 R (nuVal R c (muVal R c)) = lhVal c ∧
    (trackingPair [] c).total = fixedOps.kappa [] c * (ω + 1) ∧
    (kappaVal R c = fixedOps.kappa [] c ↔
      ∀ ξ ≤ ω, nuVal R c ξ = fixedOps.nu [c] ξ) ∧
    (kappaVal R c = fixedOps.kappa [] c ↔
      lhVal c = (trackingPair [] c).total) ∧
    (kappaVal R c = fixedOps.kappa [] c ↔
      lh2 R (nuVal R c (muVal R c)) = (trackingPair [] c).total) ∧
    (kappaVal R c ≤ fixedOps.kappa [] c ↔
      lhVal c ≤ (trackingPair [] c).total) ∧
    (fixedOps.kappa [] c ≤ kappaVal R c ↔
      (trackingPair [] c).total ≤ lhVal c) := by
  let c := nextEps x
  have hxA : x < A := answer.symm ▸ hx
  have hB := global_nextEps_mu_bridge hR hx
  have hN := native_wall_nextEps_all_A hR hxA
  have hW := repaired_wall_nextEps_all_W hx
  have hnu_iff := (global_nextEps_nu_iff_kappa hR hx).symm
  have hwall_iff : kappaVal R c = fixedOps.kappa [] c ↔ lhVal c = (trackingPair [] c).total := by
    rw [hN.2.1, hW.2]
    exact (mul_omega_add_one_eq_iff _ _).symm
  have hlh2_iff : kappaVal R c = fixedOps.kappa [] c ↔
      lh2 R (nuVal R c (muVal R c)) = (trackingPair [] c).total := by
    rw [hN.2.2]
    exact hwall_iff
  have hle1 : kappaVal R c ≤ fixedOps.kappa [] c ↔ lhVal c ≤ (trackingPair [] c).total := by
    rw [hN.2.1, hW.2]
    exact (mul_omega_add_one_le_iff _ _).symm
  have hle2 : fixedOps.kappa [] c ≤ kappaVal R c ↔ (trackingPair [] c).total ≤ lhVal c := by
    rw [hN.2.1, hW.2]
    exact (mul_omega_add_one_le_iff _ _).symm
  exact ⟨hB.2.2.1, hB.2.2.2.1, hN.2.1, hN.2.2, hW.2, hnu_iff, hwall_iff, hlh2_iff, hle1, hle2⟩

end GlobalSuccessorEpsilon

/-! ### Section 3: Exact 4-Way Closure on the Entire Strictly-Above-`BHO` `nextEps`-Orbit (Closing A-R1919) -/

section BHOOrbitExactClosure

/-- **Exact 4-way closure along the entire `nextEps`-orbit of `BHO = towerID 1`:**
closes A-R1919's open upper-bound bracket into exact terminal-wall equality
`lhVal e = (trackingPair [] e).total = κ * (ω + 1)` and `lh2 R (nuVal R e (muVal R e)) = lhVal e`
for every `k : ℕ`, including at the non-identity-`κ` jump `k = 0` (`κ = c * c`) and every `k ≥ 1` (`κ = e`). -/
theorem BHO_orbit_exact_four_way_closure {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    let e := nextEps^[k + 1] (towerID 1)
    let κ := fixedOps.kappa [] e
    kappaVal R e = κ ∧
    muVal R e = muBase 1 e ∧
    muVal R e = ω ∧
    (∀ ξ ≤ ω, nuVal R e ξ = fixedOps.nu [e] ξ) ∧
    lhVal e = (trackingPair [] e).total ∧
    lhVal e = κ * (ω + 1) ∧
    lh2 R (nuVal R e (muVal R e)) = lhVal e := by
  have hprevW : ∀ m : ℕ, nextEps^[m] (towerID 1) < oneInf stdΩ := by
    intro m
    induction m with
    | zero => simpa using towerID_lt_W 1
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      simpa only [baseΩ_one] using
        WilkenBridgeGlobalNextEpsHigherTower.nextEps_lt_oneInf_baseΩ (.inl rfl)
          (by simpa only [baseΩ_one] using ih)
  let e := nextEps^[k + 1] (towerID 1)
  let κ := fixedOps.kappa [] e
  have hO := BHO_orbit_full_nu_and_wall_bridge hR k
  have hstep : e = nextEps (nextEps^[k] (towerID 1)) := Function.iterate_succ_apply' nextEps k (towerID 1)
  have hG := global_nextEps_four_way_equivalence hR (hprevW k)
  rw [← hstep] at hG
  have hwall_eq : lhVal e = (trackingPair [] e).total := hG.2.2.2.2.2.2.1.1 hO.1
  have hwall_val : lhVal e = κ * (ω + 1) := hwall_eq.trans hO.2.2.2.2.2.2.1
  exact ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hwall_eq, hwall_val, hG.2.2.2.1⟩

/-- **Spotlight at `c = nextEps (towerID 1)` (first non-identity-`κ` epsilon strictly above `BHO`):**
exact 4-way equality including `kappaVal R c = fixedOps.kappa [] c = c * c` and
`lhVal c = (trackingPair [] c).total = c * c * (ω + 1) = lh2 R (nuVal R c ω)`. -/
theorem BHO_nextEps_nonid_kappa_exact_four_way {R : Rows} (hR : presents (· ≤ 2) false R) :
    let c := nextEps (towerID 1)
    kappaVal R c = fixedOps.kappa [] c ∧
    kappaVal R c = c * c ∧
    muVal R c = muBase 1 c ∧
    muVal R c = ω ∧
    (∀ ξ ≤ ω, nuVal R c ξ = fixedOps.nu [c] ξ) ∧
    lhVal c = (trackingPair [] c).total ∧
    lhVal c = c * c * (ω + 1) ∧
    lh2 R (nuVal R c ω) = c * c * (ω + 1) := by
  have h0 := BHO_orbit_exact_four_way_closure hR 0
  have h1 := BHO_nextEps_nonid_kappa_full_bridge hR
  dsimp only at h0 h1 ⊢
  simp only [zero_add, Function.iterate_one] at h0
  have hK : fixedOps.kappa [] (nextEps (towerID 1)) = nextEps (towerID 1) * nextEps (towerID 1) :=
    h1.1.symm.trans h1.2.1
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h0.2.2.2.2.1,
    h0.2.2.2.2.2.1.trans (by rw [hK]), ?_⟩
  have hlh2 := h0.2.2.2.2.2.2
  rw [h0.2.2.1] at hlh2
  exact hlh2.trans (h0.2.2.2.2.2.1.trans (by rw [hK]))

end BHOOrbitExactClosure

/-! ### Section 4: Post-Fixed-Point First-Band Repaired Wall & Post-`BHO` Band `(nextEps BHO, postPhiTwo BHO]` -/

section PostBHOBandAndFirstLimit

/-- **General post-fixed-point first-band repaired-Wilken wall formula:**
for every epsilon `b < oneInf stdΩ` with `stdΩ 1 * 2 + b ≤ arg0 stdΩ b`
(covering `Γ₀`, `SVO`, `LVO`, `BHO = towerID 1`, and every higher Wilken tower landmark `towerID (n + 1)`)
and every `η < postPhiTwo b`, without assuming `fixedOps.kappa [] (postEps b η) = postEps b η`:
`(trackingPair [] (postEps b η)).total = fixedOps.kappa [] (postEps b η) * (ω + 1) + (trackingPair [] (logend η)).total`. -/
theorem postFirstBand_repaired_wall_exact {b η : O} (hbE : IsEps b) (hbW : b < oneInf stdΩ)
    (hbArg : stdΩ 1 * 2 + b ≤ arg0 stdΩ b) (hη : η < postPhiTwo b) :
    let e := postEps b η
    (trackingPair [] e).total =
      fixedOps.kappa [] e * (ω + 1) + (trackingPair [] (logend η)).total := by
  let e := postEps b η
  have heE : IsEps e := postEps_isEps b η
  have heφ : e < postPhiTwo b := by
    change postEps b η < postPhiTwo b
    rw [← thetaLim_postFirstBand hbE hbW hbArg hη]
    exact thetaLim_postBand_lt_postPhiTwo hbW hη
  have heI : e < infOp 1 := by
    rw [infOp_one]
    exact heφ.trans (postPhiTwo_spec hbW).2.2.2
  have hmu : muBase 1 e = ω := muBase_postFirstBand hbE hbW hbArg hη
  have hlam : lambdaOp stdΩ (baseΩ e) e = e + logend η := lambdaOp_postFirstBand hbE hbW hbArg hη
  have hlog_lt : logend η < e :=
    (logend_le_self η).trans_lt (lt_postEps_of_lt_postPhiTwo hbE hbW hbArg hη)
  exact repaired_wall_of_mu_omega_add_tail heE heI hmu hlog_lt hlam

/-- **Exact `κ`-identity across the entire post-`BHO` first Veblen band `(nextEps BHO, postPhiTwo BHO]`:**
for **every** epsilon ordinal `e` with `nextEps (towerID 1) < e ≤ postPhiTwo (towerID 1)`
(including at `postPhiTwo (towerID 1)` itself), `tsBase 1 e = [e]` and `fixedOps.kappa [] e = e`. -/
theorem postBHO_firstBand_kappa_fixed {e : O} (he : IsEps e)
    (hce : nextEps (towerID 1) < e) (heφ : e ≤ postPhiTwo (towerID 1)) :
    tsBase 1 e = [e] ∧ fixedOps.kappa [] e = e := by
  obtain ⟨hbE, hbW, hbArg, hφ_lt_2⟩ := towerID_succ_postBand_hyp 0
  have heW : e < oneInf stdΩ := heφ.trans_lt (hφ_lt_2.trans (towerID_lt_W 2))
  have heI : e < infOp 1 := by rwa [infOp_one]
  have he1 : (1 : O) < e := one_lt_of_eps he
  have hM := lemma_3_21_mult (.inl rfl : IsE1 (1 : O)) (epsP₁₉ he) (epsMult₁₉ he) he1 heI
  have hts : ∀ s : List O, MultPath 1 s e → tsBase 1 e = [e] := by
    intro s hP
    cases hP with
    | first _ hE _ => exact hE
    | @step _ b _ _ hb hbe hcov _ _ =>
      exfalso
      rcases lt_trichotomy b (towerID 1) with hba | rfl | hab
      · have h1 := (all_earlier_arith_caps_lt_epsilon_below_BHO hb hbE hba le_rfl).1
        exact (h1.trans ((lt_nextEps (towerID 1)).trans hce)).not_ge hcov
      · rw [HeightRichWilkenMuTowerExact.muBase_one_towerID_one] at hcov
        exact hce.not_ge hcov
      · have hbφ : b < postPhiTwo (towerID 1) := hbe.trans_le heφ
        have hmu_b : muBase 1 b = ω := muBase_eq_omega_in_postBand hbE hbW hbArg hab hbφ hb
        rw [hmu_b] at hcov
        exact ((omega0_le_of_opow_self (nextEps_isEps (towerID 1))).trans_lt hce).not_ge hcov
  have hts_eq : tsBase 1 e = [e] := hts _ hM
  have hZ := upsilonSeg_eq_zero_iff.2 (heI.trans_eq upsilon_one.symm)
  have htsExt : tsExt e = [e] := by simpa [tsExt, hZ, upsilon_zero, tsBase] using hts_eq
  have hK : fixedOps.kappa [] e = e := by
    rw [first_sector_fixed_kappa_eval (epsP₁₉ he) heI]
    change eval [e] = e
    rw [← htsExt]
    exact repaired_thm336.2.2.1 e (epsP₁₉ he)
  exact ⟨hts_eq, hK⟩

/-- **Exact repaired-Wilken wall reduction across the entire post-`BHO` first Veblen band `(nextEps BHO, postPhiTwo BHO)`:**
for every `1 ≤ η < postPhiTwo (towerID 1)`, letting `e := postEps (towerID 1) η`:
`fixedOps.kappa [] e = e`, `muBase 1 e = ω`, `fixedOps.nu [e] ω = e * ω`,
`lambdaOp stdΩ (baseΩ e) e = e + logend η`, and
`(trackingPair [] e).total = e * (ω + 1) + (trackingPair [] (logend η)).total`. -/
theorem postBHO_firstBand_repaired_wall_fixed {η : O} (h1 : (1 : O) ≤ η)
    (hη : η < postPhiTwo (towerID 1)) :
    let e := postEps (towerID 1) η
    fixedOps.kappa [] e = e ∧
    muBase 1 e = ω ∧
    fixedOps.nu [e] ω = e * ω ∧
    lambdaOp stdΩ (baseΩ e) e = e + logend η ∧
    (trackingPair [] e).total = e * (ω + 1) + (trackingPair [] (logend η)).total := by
  obtain ⟨hbE, hbW, hbArg, hφ_lt_2⟩ := towerID_succ_postBand_hyp 0
  let e := postEps (towerID 1) η
  have heE : IsEps e := postEps_isEps (towerID 1) η
  have hce : nextEps (towerID 1) < e := by
    rw [← postEps_zero (towerID 1)]
    exact postEps_strictMono (towerID 1) (zero_lt_one.trans_le h1)
  have heφ : e < postPhiTwo (towerID 1) := by
    change postEps (towerID (0 + 1)) η < postPhiTwo (towerID (0 + 1))
    rw [← thetaLim_postFirstBand hbE hbW hbArg hη]
    exact thetaLim_postBand_lt_postPhiTwo hbW hη
  have heI : e < infOp 1 := by
    rw [infOp_one]
    exact heφ.trans (hφ_lt_2.trans (towerID_lt_W 2))
  have hK : fixedOps.kappa [] e = e := (postBHO_firstBand_kappa_fixed heE hce heφ.le).2
  have hmu : muBase 1 e = ω := muBase_postFirstBand hbE hbW hbArg hη
  have hnu : fixedOps.nu [e] ω = e * ω := by
    rw [fixedOps_nu_eps_omega heE heI, hK]
  have hlam : lambdaOp stdΩ (baseΩ e) e = e + logend η := lambdaOp_postFirstBand hbE hbW hbArg hη
  have htot : (trackingPair [] e).total = e * (ω + 1) + (trackingPair [] (logend η)).total := by
    rw [postFirstBand_repaired_wall_exact hbE hbW hbArg hη, hK]
  exact ⟨hK, hmu, hnu, hlam, htot⟩

/-- Explicit repaired-Wilken walls at concrete limit landmarks strictly above `BHO`:
- `η = ω`: `(trackingPair [] (postEps (towerID 1) ω)).total = e_ω * (ω + 1) + 1`,
- `η = ω ^ (k + 1)` (`k : ℕ`): `(trackingPair [] (postEps (towerID 1) (ω ^ (k + 1)))).total = e * (ω + 1) + (k + 1)`,
- `η = ω ^ ω`: `(trackingPair [] (postEps (towerID 1) (ω ^ ω))).total = e * (ω + 1) + ω + 1`. -/
theorem postBHO_firstBand_concrete_repaired_walls :
    (let eω := postEps (towerID 1) ω;
      (trackingPair [] eω).total = eω * (ω + 1) + 1) ∧
    (∀ k : ℕ, let e := postEps (towerID 1) ((ω : O) ^ ((k + 1 : ℕ) : O));
      (trackingPair [] e).total = e * (ω + 1) + ((k + 1 : ℕ) : O)) ∧
    (let eσ := postEps (towerID 1) ((ω : O) ^ ω);
      (trackingPair [] eσ).total = eσ * (ω + 1) + ω + 1) := by
  obtain ⟨hbE, hbW, _, _⟩ := towerID_succ_postBand_hyp 0
  obtain ⟨hφE, _, _, _⟩ := postPhiTwo_spec hbW
  have hω_lt_φ : (ω : O) < postPhiTwo (towerID 1) := by
    have h := (Ordinal.isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps hφE)
    rwa [Ordinal.opow_one, hφE] at h
  have hωω_lt_φ : (ω : O) ^ ω < postPhiTwo (towerID 1) := by
    have h := (Ordinal.isNormal_opow one_lt_omega0).strictMono hω_lt_φ
    rwa [hφE] at h
  have hlog_opow : ∀ x : O, logend ((ω : O) ^ x) = x := fun x => by
    have h1 := opow_logend_of_principal (isPrincipal_add_omega0_opow x) (opow_pos x omega0_pos).ne'
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective h1
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have h := (postBHO_firstBand_repaired_wall_fixed one_lt_omega0.le hω_lt_φ).2.2.2.2
    have hlogω : logend (ω : O) = 1 := by
      simpa only [opow_one] using hlog_opow 1
    have h1t : (trackingPair [] (1 : O)).total = 1 := by
      simpa only [Nat.cast_one] using trackingPair_nat_total 1
    rw [h, hlogω, h1t]
  · intro k
    dsimp only
    have hlt_k : (ω : O) ^ ((k + 1 : ℕ) : O) < postPhiTwo (towerID 1) :=
      ((Ordinal.isNormal_opow one_lt_omega0).strictMono (natCast_lt_omega0 (k + 1))).trans hωω_lt_φ
    have h1_le : (1 : O) ≤ (ω : O) ^ ((k + 1 : ℕ) : O) :=
      (opow_zero (ω : O)).symm.le.trans (opow_le_opow_right omega0_pos zero_le)
    have h := (postBHO_firstBand_repaired_wall_fixed h1_le hlt_k).2.2.2.2
    rw [h, hlog_opow, trackingPair_nat_total (k + 1)]
  · dsimp only
    have h1_le : (1 : O) ≤ (ω : O) ^ ω :=
      (opow_zero (ω : O)).symm.le.trans (opow_le_opow_right omega0_pos zero_le)
    have h := (postBHO_firstBand_repaired_wall_fixed h1_le hωω_lt_φ).2.2.2.2
    rw [h, hlog_opow, trackingPair_omega_total, add_assoc]

/-- Identification of the first post-`BHO` limit epsilon:
`postEps (towerID 1) ω = nextEpsLimit (towerID 1)`. -/
theorem postEps_BHO_omega_eq_nextEpsLimit :
    postEps (towerID 1) ω = nextEpsLimit (towerID 1) := by
  rw [postEps_limit (towerID 1) isSuccLimit_omega0, nextEpsLimit_eq_iSup_shift (towerID 1) 1]
  apply le_antisymm
  · refine Ordinal.iSup_le fun γ => ?_
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 γ.2
    rw [hk, postEps_nat (towerID 1) k]
    exact Ordinal.le_iSup (fun m : ℕ => nextEps^[m + 1] (towerID 1)) k
  · refine Ordinal.iSup_le fun k => ?_
    rw [← postEps_nat (towerID 1) k]
    exact Ordinal.le_iSup (fun γ : Set.Iio (ω : O) => postEps (towerID 1) γ.1)
      ⟨(k : O), natCast_lt_omega0 k⟩

/-- **Strictly-Above-`BHO` Limit-Epsilon Bridge at `e_ω := postEps (towerID 1) ω = nextEpsLimit (towerID 1)`:**
1. Unconditionally: `kappaVal R e_ω = fixedOps.kappa [] e_ω = e_ω`, `Stops R e_ω`,
   `TerminalCapClosed R e_ω`, `muBase 1 e_ω = ω ≤ muVal R e_ω`, and
   `(trackingPair [] e_ω).total = e_ω * (ω + 1) + 1`.
2. Sharp native equivalence:
   `muVal R e_ω = ω ↔ lhVal e_ω < e_ω * (ω : O) ^ (2 : O)`.
3. Conditional on `muVal R e_ω = ω`:
   - Full `ν`-agreement on `[0, ω]`: `∀ ξ ≤ ω, nuVal R e_ω ξ = fixedOps.nu [e_ω] ξ`,
   - Nontrivial `+ 1` tail lower bound:
     `(trackingPair [] e_ω).total = e_ω * (ω + 1) + 1 ≤ lhVal e_ω` and `lhVal e_ω < e_ω * (ω + 2)`.
*(Scope limit: unconditionally proving `muVal R e_ω ≤ ω` / `lhVal e_ω ≤ e_ω * (ω + 1) + 1`
strictly above `BHO` remains open.)* -/
theorem postBHO_firstLimit_native_bridge {R : Rows} (hR : presents (· ≤ 2) false R) :
    let eω := postEps (towerID 1) ω
    eω = nextEpsLimit (towerID 1) ∧
    kappaVal R eω = fixedOps.kappa [] eω ∧
    kappaVal R eω = eω ∧
    Stops R eω ∧
    TerminalCapClosed R eω ∧
    muBase 1 eω = ω ∧
    (ω : O) ≤ muVal R eω ∧
    (trackingPair [] eω).total = eω * (ω + 1) + 1 ∧
    (muVal R eω = ω ↔ lhVal eω < eω * (ω : O) ^ (2 : O)) ∧
    (muVal R eω = ω →
      (∀ ξ ≤ ω, nuVal R eω ξ = fixedOps.nu [eω] ξ) ∧
      (trackingPair [] eω).total ≤ lhVal eω ∧
      eω * (ω + 1) + 1 ≤ lhVal eω ∧
      lhVal eω < eω * (ω + 2)) := by
  let eω := postEps (towerID 1) ω
  have heq : eω = nextEpsLimit (towerID 1) := postEps_BHO_omega_eq_nextEpsLimit
  have hbr := postEps_BHO_omega_bridge hR
  have hlim := BHO_nextEpsLimit_kappa_agreement hR
  rw [← heq] at hlim
  have heωE : IsEps eω := postEps_isEps (towerID 1) ω
  have heωA : eω < A := hbr.2.2.2.2.1
  have heωI : eω < infOp 1 := by
    rw [infOp_one]
    exact answer ▸ heωA
  have heω0 : (0 : O) < eω := (one_lt_of_eps heωE).pos
  have htot : (trackingPair [] eω).total = eω * (ω + 1) + 1 :=
    postBHO_firstBand_concrete_repaired_walls.1
  -- Equivalence `muVal R eω = ω ↔ lhVal eω < eω * ω ^ 2`
  have hiff : muVal R eω = ω ↔ lhVal eω < eω * (ω : O) ^ (2 : O) := by
    constructor
    · intro hmu
      have hbd := (terminal_wall_omega_bounds hR heωA heωE hmu).2
      rw [hlim.2.1] at hbd
      have hlt2 : (ω : O) + 2 < (ω : O) ^ (2 : O) := by
        have h2 : (2 : O) < ω := natCast_lt_omega0 2
        calc (ω : O) + 2 < ω + ω := (add_lt_add_iff_left ω).2 h2
          _ = ω * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]
          _ < ω * ω := (Ordinal.isNormal_mul_right omega0_pos).strictMono h2
          _ = ω ^ (2 : O) := by rw [← one_add_one_eq_two, opow_add, opow_one]
      exact hbd.trans ((Ordinal.isNormal_mul_right heω0).strictMono hlt2)
    · intro wr
      have rp : (1 : O) * ω ^ eω = eω := by rw [one_mul, heωE]
      have BL := blockLaws_of_exceptional addIndec_one rp (boundedExceptions_one hR heωA)
      have κ : relKappa 1 eω = eω := (relKappa_one_eq hR heωA).trans hlim.2.1
      rw [relLh_one_eq hR heωA, κ] at BL
      let μ := relMuVal 1 eω (lhVal eω)
      have μnative : μ = muVal R eω := by
        have H := relMu_one_eq hR heωA
        rw [relLh_one_eq hR heωA, κ] at H
        exact H
      have muBound : μ < (ω : O) ^ (2 : O) := by
        by_contra! h
        have Hν := RelativeRowTwoSkeleton.nuVal_mem_nuSet zero_lt_one BL (show μ ≤ μ from le_rfl)
        obtain ⟨q, Q⟩ := Hν.2.1
        have ht := rel_second_index_le_quotient zero_lt_one BL μ le_rfl
        rw [Q, Ordinal.mul_div_cancel _ heω0.ne'] at ht
        have lo : eω * (ω : O) ^ (2 : O) ≤ relNuVal 1 eω (lhVal eω) μ :=
          (mul_le_mul_right (h.trans ht) eω).trans_eq Q.symm
        exact wr.not_ge (lo.trans Hν.1.2)
      have hi : muVal R eω < (ω : O) ^ (2 : O) := μnative ▸ muBound
      have low := omega0_le_muVal hR heωA heωE
      obtain ⟨z, _, zmu⟩ := muVal_exists_opow hR heωA heωE
      have zl : (1 : O) ≤ z := by
        by_contra! lt
        exact low.not_gt (zmu.trans_lt
          (((opow_lt_opow_iff_right one_lt_omega0).2 lt).trans_eq (opow_one ω)))
      have zu : z < (1 : O) + 1 := (opow_lt_opow_iff_right one_lt_omega0).1 (by
        rw [one_add_one_eq_two]
        exact zmu ▸ hi)
      rw [zmu, (Order.lt_add_one_iff.1 zu).antisymm zl, opow_one]
  -- Conditional full `ν` + `+1` tail lower bound under `muVal R eω = ω`
  have hcond : muVal R eω = ω →
      (∀ ξ ≤ ω, nuVal R eω ξ = fixedOps.nu [eω] ξ) ∧
      (trackingPair [] eω).total ≤ lhVal eω ∧
      eω * (ω + 1) + 1 ≤ lhVal eω ∧
      lhVal eω < eω * (ω + 2) := by
    intro hmu
    have hnu_all : ∀ ξ ≤ ω, nuVal R eω ξ = fixedOps.nu [eω] ξ := by
      intro ξ hξ
      rcases hξ.lt_or_eq with hlt | rfl
      · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
        rw [finite_native_nu_at_mu_omega hR heωA heωE hmu n,
          fixedOps_nu_eps_nat heωE heωI n, hlim.1, Nat.cast_add, Nat.cast_one]
      · rw [native_nu_omega_exact hR heωA heωE hmu,
          fixedOps_nu_eps_omega heωE heωI, hlim.1]
    have hbd := terminal_wall_omega_bounds hR heωA heωE hmu
    rw [hlim.2.1] at hbd
    have hreach : omegaTail R eω 0 ≤ lhVal eω := by
      simpa [omegaTail, hlim.2.1, add_zero] using hbd.1
    have hjk : (0 : O) < kappaVal R eω := by rw [hlim.2.1]; exact heω0
    have hcof : ∀ z < eω, ∃ β, z < β ∧ β < eω ∧ (ω : O) ^ β = β ∧ muVal R β = ω ∧
        omegaTail R β 0 ≤ lhVal β := by
      intro z hz
      rw [heq, nextEpsLimit_eq_iSup_shift (towerID 1) 1] at hz
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hz
      let β := nextEps^[k + 1] (towerID 1)
      have hO := BHO_orbit_exact_four_way_closure hR k
      refine ⟨β, hk, heq ▸ nextEps_iter_lt_nextEpsLimit (towerID 1) (k + 1),
        nextEps_iter_isEps (towerID 1) k, hO.2.2.1, ?_⟩
      change kappaVal R β * (ω + 1) + 0 ≤ lhVal β
      rw [add_zero, hO.1]
      exact hO.2.2.2.2.2.1.ge
    have hbc : omegaTail R eω 0 + 1 < Alexander313.Carlson.coreBound :=
      coreBound_isSuccLimit.add_one_lt (hreach.trans_lt (lhVal_lt_coreBound heωA))
    have hrow := omega_tail_succ_of_cofinal_copy hR heωA heωE hmu hjk hreach hcof hbc
    have hge1 : eω * (ω + 1) + 1 ≤ lhVal eω := by
      have hle := (kappaVal_spec hR heωA).2.1.2 hrow
      simpa [omegaTail, hlim.2.1, add_zero] using hle
    exact ⟨hnu_all, htot.symm ▸ hge1, hge1, hbd.2⟩
  exact ⟨heq, hlim.1, hlim.2.1, hlim.2.2.1, hlim.2.2.2, hbr.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htot, hiff, hcond⟩

end PostBHOBandAndFirstLimit

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaEnd : NONote := ⟨.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaPast : NONote := ⟨.oadd nOne.val 1 nTwo.val, by decide⟩

/-- Below `ε₀`: `endpoint 1 = 1`, `endpoint 2 = 2`, `endpoint ω = ω + 1` (`by decide`),
matching the repaired-Wilken tail values `(trackingPair [] 1).total = 1`,
`(trackingPair [] 2).total = 2`, and `(trackingPair [] ω).total = ω + 1`. -/
theorem r1calc_tail_one :
    endpoint nOne.val = nOne.val ∧ intervalCheck nOne nOne = true := by decide

theorem r1calc_tail_two :
    endpoint nTwo.val = nTwo.val ∧ intervalCheck nTwo nTwo = true := by decide

theorem r1calc_tail_omega :
    endpoint nOmega.val = nOmegaEnd.val ∧
    intervalCheck nOmega nOmegaEnd = true ∧
    intervalCheck nOmega nOmegaPast = false := by decide

end R1CalculatorChecks

end

#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.repaired_wall_of_mu_omega_add_tail
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.repaired_wall_nextEps_all_W
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.global_nextEps_four_way_equivalence
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.BHO_orbit_exact_four_way_closure
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.BHO_nextEps_nonid_kappa_exact_four_way
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.postFirstBand_repaired_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.postBHO_firstBand_kappa_fixed
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.postBHO_firstBand_repaired_wall_fixed
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.postBHO_firstBand_concrete_repaired_walls
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.postEps_BHO_omega_eq_nextEpsLimit
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.postBHO_firstLimit_native_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.r1calc_tail_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.r1calc_tail_two
#print axioms LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand.r1calc_tail_omega

end LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand