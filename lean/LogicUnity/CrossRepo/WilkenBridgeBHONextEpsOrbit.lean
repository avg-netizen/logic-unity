import LogicUnity.CrossRepo.HeightChainUpperBHO
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.DotWilkenBridgeOmegaTerminal
import LogicUnity.CrossRepo.DotWilkenBridgeNuRayReduction
import LogicUnity.CrossRepo.HeightStopsNextEpsOrbitLaw
import LogicUnity.CrossRepo.HeightStopsExactSmallMuTail

/-!
# WILKEN-BRIDGE: Unconditional 4-Way Closure at BHO and First Strictly-Above-BHO
Native / Repaired-Wilken Bridge Along the `nextEps`-Orbit of `towerID 1`

Advances `ROADMAP.md` (`WILKEN-BRIDGE`) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

Note on scope:
- Every ordinal here is `≥ towerID 1 = BHO > ε₀`, so `R1Calculator` (`< ε₀`) does not apply.
- At `BHO = towerID 1`: unconditional full 4-way agreement (`κ`, `μ`, initial-cycle + terminal `ν`,
  and exact terminal wall `lhVal a = (trackingPair [] a).total = chainValue 3`).
- Strictly above `BHO`, for EVERY `k : ℕ` with `e = nextEps^[k + 1] (towerID 1)`:
  exact agreement of `κ`, `μ`, and full `ν` (`∀ ξ ≤ ω`) — including the first non-identity-`κ`
  full `ν`-agreement at `c = nextEps (towerID 1)` (`κ(c) = c * c`) and the return of `κ` to the
  identity at `k ≥ 1` (`κ(e) = e`) — plus exact repaired Wilken tracking total
  `(trackingPair [] e).total = κ(e) * (ω + 1)` and the native wall bracket
  `(trackingPair [] e).total ≤ lhVal e ∧ lhVal e < κ(e) * (ω + 2)`.
  Closing the strict native upper bound `lhVal e ≤ κ(e) * (ω + 1)` remains open.
- At `L = nextEpsLimit (towerID 1)`: exact `κ`-agreement `kappaVal R L = fixedOps.kappa [] L = L`
  with `Stops R L` and `TerminalCapClosed R L`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit

open Ordinal Order OriginalProblems.Patterns Set Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A towerID_eq_thetaSup)
open RnChainVeblenCube (chainValue)
open RnKappaRecursion (kappaVal lhVal)
open RnCarlsonRow2Recurrence (muVal nuVal)
open RoadmapHeight (Stops)
open HeightStopsTerminalCaps (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightStopsNextEpsTower (nextEpsLimit nextEps_iter_isEps nextEps_iter_lt_A
  nextEps_iter_strictMono nextEps_iter_lt_nextEpsLimit isEpsLimit_nextEpsLimit
  nextEpsLimit_lt_A nextEpsLimit_eq_iSup_shift)
open Wilken2021W22Witness (theta0_data theta0_argD)
open Wilken2021W25Evaluator (repaired_thm336)
open Wilken2021W26PrincipalComponents (eval nuPrincipal)
open Wilken2021W37FullLocalNu (fullNu_zero fullNu_successor fullNu_principal
  queried depthOffset dualAt)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W86CanonicalTrackingOperators (Scope scope_unique)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W99UniformFiniteKappaTail (scope_nat)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W177CriticalKappaEvaluation (local_kappa_at_stack_base tracking_pair_from_state)
open DotWilkenBridgeEpsilonGridIdentity
open DotWilkenBridgeLowKappaLinear (singletonScope primaryBlock)
open DotWilkenBridgePrincipalGridBound (first_sector_fixed_kappa_eval)
open DotWilkenBridgePaperEnumeration (all_earlier_arith_caps_lt_epsilon_below_BHO)
open DotWilkenBridgeBHOTerminalWall (BHO_repaired_nu_terminal)
open DotWilkenBridgeBHOKappaJump (BHO_nextEps_wilken_kappa BHO_nextEps_square_ts
  kappa_agreement_through_BHO_nextEps_iff_host)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula BHO_global_wilken_wall_exact
  BHO_native_wall_agrees_iff_host)
open DotWilkenBridgeRepairedLowRho (fixed_singleton_fullNu native_repaired_nu_eq_through_first_cycle)
open DotWilkenBridgeNativeMu (pureMu_eq_omega_at_nextEps pureMuBridge_nextEps)
open DotWilkenBridgeOmegaTerminal (finite_native_nu_at_mu_omega native_nu_omega_exact
  terminal_wall_omega_bounds)
open DotWilkenBridgeNuRayReduction (fixedOffset)
open HeightChainUpper (host data intrinsic chain)
open HeightStopsNextEpsOrbitLaw (kappaVal_nextEps_iter_eq_lhVal_mul
  kappaVal_nextEpsLimit_eq_lhVal_mul stops_nextEpsLimit_iff_of_kappa_lt)
open HeightStopsSmallMuClosure (mul_eps_eq_of_lt)

noncomputable section
set_option maxHeartbeats 900000

abbrev a : O := towerID 1
abbrev c : O := nextEps a

private theorem ae : IsEps a := by
  change IsEps (towerID 1)
  rw [towerID_eq_thetaSup]
  exact HeightTowerLocChains.isEps_thetaSup 1

private theorem ce : IsEps c := nextEps_isEps a
private theorem ac : a < c := lt_nextEps a
private theorem aA : a < A := by
  change towerID 1 < A
  rw [← host]
  exact nativeChainIndex_lt_A 1
private theorem aI : a < infOp 1 := eps_first_sector_bho_inf le_rfl
private theorem amu : muBase 1 a = c := HeightRichWilkenMuTowerExact.muBase_one_towerID_one

/-! ### Section 1: Unconditional 4-way closure at `BHO = towerID 1` -/

theorem BHO_unconditional_four_way_bridge {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R a = fixedOps.kappa [] a ∧
    kappaVal R a = a ∧
    muVal R a = muBase 1 a ∧
    muVal R a = c ∧
    (∀ ξ ≤ a * ω, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    nuVal R a (muVal R a) = fixedOps.nu [a] (muBase 1 a) ∧
    nuVal R a (muVal R a) = c ∧
    lhVal a = (trackingPair [] a).total ∧
    lhVal a = c * ω + c ∧
    lhVal a = chainValue 3 := by
  have hd := data hR
  have hK : kappaVal R a = a := hd.1
  have hM : muVal R a = c := hd.2.1
  have hMW : muVal R a = muBase 1 a := hd.2.2.1
  have hNuTop : nuVal R a (muVal R a) = c := hd.2.2.2.1
  have hLhC : lhVal a = chainValue 3 := hd.2.2.2.2
  have hKF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity ae le_rfl
  have hWall : lhVal a = (trackingPair [] a).total :=
    (BHO_native_wall_agrees_iff_host hR host.ge).2 host
  have hNuCycle : ∀ ξ ≤ a * ω, nuVal R a ξ = fixedOps.nu [a] ξ := by
    intro ξ hξ
    have hwa : a * ω ≤ c := by
      have hω_lt_c : (ω : O) < c := (omega0_le_of_opow_self ae).trans_lt ac
      exact ((epsMult₁₉ ce).1 ac hω_lt_c).le
    exact native_repaired_nu_eq_through_first_cycle hR aA ae le_rfl hK ξ hξ
      (hξ.trans (hwa.trans_eq hM.symm)) (hξ.trans (hwa.trans_eq amu.symm))
  refine ⟨hK.trans hKF.symm, hK, hMW, hM, hNuCycle, ?_, hNuTop, hWall,
    hWall.trans BHO_global_wilken_wall_exact, hLhC⟩
  rw [hNuTop, amu, BHO_repaired_nu_terminal]

theorem kappa_agreement_through_BHO_nextEps_unconditional {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    ∀ b ≤ c, IsEps b → kappaVal R b = fixedOps.kappa [] b :=
  (kappa_agreement_through_BHO_nextEps_iff_host hR).2 host

/-! ### Section 2: Exact `θ₀`-parametrization, `zetaDeg = 0`, and `λ = id` on the `nextEps`-orbit of `BHO` -/

private theorem omega1_TLim : TLim stdΩ 1 (stdΩ 1) := by
  rw [← thetaLim_zero stdLadder 1]
  exact .high le_rfl (stdLadder.pos 3) (.lowΩ (stdLadder.pos 1))

private theorem omega1_TLim0 : TLim stdΩ 0 (stdΩ 1) := by
  rw [← thetaLim_zero stdLadder 1]
  exact .high (by decide) (stdLadder.pos 3) (.lowΩ (stdLadder.pos 0))

private theorem band_dom_of_lt_inf {t : O} (ht : t < infOp 1) :
    stdΩ 1 + t < thetaLimSup stdΩ 1 ∧
      IsEps (thetaLim stdΩ 0 (stdΩ 1 + t)) ∧
      thetaLim stdΩ 0 (stdΩ 1 + t) < infOp 1 ∧
      t < thetaLim stdΩ 0 (stdΩ 1 + t) := by
  have ht1 : t < oneInf stdΩ := by simpa [infOp_one] using ht
  have htΩ : t < stdΩ 1 := ht1.trans (oneInf_lt stdLadder)
  have htT : TLim stdΩ 0 t := (TLim_zero_iff_lt_oneInf stdLadder htΩ).2 ht1
  have dom : stdΩ 1 + t < thetaLimSup stdΩ 1 :=
    dom_add stdLadder omega1_TLim htΩ
      (stdLadder.principal 2 (stdLadder.lt_succ 1) (htΩ.trans (stdLadder.lt_succ 1)))
  have b := (theta0_data stdLadder dom (.add omega1_TLim0 htT)).2
  refine ⟨dom, ((thetaLim_epsilon_iff stdLadder dom).2 le_self_add).1,
    by simpa [infOp_one] using b, lt_thetaLim_add stdLadder (dvd_refl _) htΩ dom⟩

theorem thetaLim_omega1_add_lt_BHO {σ : O} (hσ : σ < a) :
    thetaLim stdΩ 0 (stdΩ 1 + σ) < a := by
  have hσI : σ < infOp 1 := hσ.trans aI
  obtain ⟨dom, _, _, _⟩ := band_dom_of_lt_inf hσI
  have hσΩ : σ < stdΩ 1 := (hσI.trans_eq infOp_one).trans (oneInf_lt stdLadder)
  have hnest_gt : stdΩ 1 < nest stdΩ 2 1 := HeightRichChain3Tower.Omega1_lt_nest_succ 0
  have hsum_lt_nest : stdΩ 1 + σ < nest stdΩ 2 1 :=
    HeightTowerLocChains.nest_isPrincipal hnest_gt (hσΩ.trans hnest_gt)
  have hdom_nest : nest stdΩ 2 1 < thetaLimSup stdΩ 1 :=
    HeightTowerLocChains.nest_lt_thetaLimSup (n := 2) (m := 1) (by omega)
  have hstar_lt : starLim stdΩ 0 (stdΩ 1 + σ) < thetaLim stdΩ 0 (nest stdΩ 2 1) := by
    have h1 : starLim stdΩ 0 (stdΩ 1 + σ) ≤ max (starLim stdΩ 0 (stdΩ 1)) σ :=
      starLim_add_low stdLadder omega1_TLim hσΩ
    have h2 : starLim stdΩ 0 (stdΩ 1) = 0 := by
      rcases starLim_mem stdLadder omega1_TLim with h | ⟨hsub, _, hge, hlt⟩
      · exact h
      · exfalso
        have h0 : (0 : O) < thetaLimSup stdΩ 2 :=
          zero_le.trans_lt (HeightTowerLocChains.nest_lt_thetaLimSup (n := 3) (m := 2) (by omega))
        rcases Sub.app_cases stdLadder (by rwa [thetaLim_zero stdLadder 1]) h0 with heq | ⟨_, hsub0⟩
        · rw [thetaLim_zero stdLadder 1] at heq
          exact hlt.ne heq
        · have hle0 := hsub0.le_of_lt_Omega stdLadder (stdLadder.pos 1)
          exact ((stdLadder.pos 0).trans_le hge).not_ge hle0
    rw [h2, max_eq_right zero_le] at h1
    rw [← HeightTowerLocChains.thetaSup_eq_thetaLim_nest 1, ← towerID_eq_thetaSup 1]
    exact h1.trans_lt hσ
  change thetaLim stdΩ 0 (stdΩ 1 + σ) < towerID 1
  rw [towerID_eq_thetaSup 1, HeightTowerLocChains.thetaSup_eq_thetaLim_nest 1]
  exact thetaLim_lt_of_lt (m := 0) stdLadder dom hdom_nest hsum_lt_nest hstar_lt

theorem isSupPt_BHO : IsSupPt stdΩ (stdΩ 1) a :=
  fun _ hσ => (thetaLim_omega1_add_lt_BHO hσ).le

theorem thetaLim_BHO_nextEps : thetaLim stdΩ 0 (stdΩ 1 + a) = c := by
  have ha1 : a < oneInf stdΩ := by simpa [infOp_one] using aI
  obtain ⟨t, hta, ht_eq, _, _⟩ := DotWilkenBridgeArithmetic.successorEps_band_arg ha1
  have hteq_a : t = a := by
    refine le_antisymm hta ?_
    by_contra! hlt
    have hlt_a := thetaLim_omega1_add_lt_BHO hlt
    rw [ht_eq] at hlt_a
    exact hlt_a.not_ge ac.le
  rwa [hteq_a] at ht_eq

theorem thetaLim_BHO_orbit (k : ℕ) :
    thetaLim stdΩ 0 (stdΩ 1 + (a + (k : O))) = nextEps^[k + 1] a ∧
      nextEps^[k + 1] a < infOp 1 := by
  induction k with
  | zero =>
    have hcI : thetaLim stdΩ 0 (stdΩ 1 + a) < infOp 1 := (band_dom_of_lt_inf aI).2.2.1
    rw [thetaLim_BHO_nextEps] at hcI
    simpa [Nat.cast_zero, add_zero] using And.intro thetaLim_BHO_nextEps hcI
  | succ k ih =>
    let β := nextEps^[k + 1] a
    have hβI : β < infOp 1 := ih.2
    have hβ1 : β < oneInf stdΩ := by simpa [infOp_one] using hβI
    have hnext : nextEps^[k + 2] a = nextEps β :=
      Function.iterate_succ_apply' nextEps (k + 1) a
    have hargI : a + ((k + 1 : ℕ) : O) < infOp 1 := by
      have h1 : ((k + 1 : ℕ) : O) < infOp 1 :=
        (natCast_lt_omega0 (k + 1)).trans ((omega0_le_of_opow_self ae).trans_lt aI)
      exact (principal_of_eps (opow_infOp (.inl rfl))) aI h1
    obtain ⟨dom_succ, heps_succ, _, _⟩ := band_dom_of_lt_inf hargI
    obtain ⟨t, htle, ht_eq, _, hnext_inf⟩ := DotWilkenBridgeArithmetic.successorEps_band_arg hβ1
    have htI : t < infOp 1 := htle.trans_lt hβI
    obtain ⟨dom_t, _, _, _⟩ := band_dom_of_lt_inf htI
    have htΩ : t < stdΩ 1 := (htI.trans_eq infOp_one).trans (oneInf_lt stdLadder)
    have harg_prev_Ω : a + (k : O) < stdΩ 1 := by
      have h1 : a + (k : O) < infOp 1 :=
        (principal_of_eps (opow_infOp (.inl rfl))) aI
          ((natCast_lt_omega0 k).trans ((omega0_le_of_opow_self ae).trans_lt aI))
      exact (h1.trans_eq infOp_one).trans (oneInf_lt stdLadder)
    have harg_succ_Ω : a + ((k + 1 : ℕ) : O) < stdΩ 1 :=
      (hargI.trans_eq infOp_one).trans (oneInf_lt stdLadder)
    have hstep_lt : a + (k : O) < a + ((k + 1 : ℕ) : O) := by
      rw [Nat.cast_succ, ← add_assoc]
      exact lt_add_one _
    have hteq : t = a + ((k + 1 : ℕ) : O) := by
      rcases lt_trichotomy t (a + ((k + 1 : ℕ) : O)) with hlt | heq | hgt
      · have hle : t ≤ a + (k : O) := by
          rw [Nat.cast_succ, ← add_assoc] at hlt
          exact Order.lt_add_one_iff.1 hlt
        have hF_le : thetaLim stdΩ 0 (stdΩ 1 + t) ≤ β := by
          rcases hle.lt_or_eq with htlt | rfl
          · have hdom_prev := (band_dom_of_lt_inf (hstep_lt.trans hargI)).1
            exact (thetaLim_add_lt stdLadder (dvd_refl _) htlt harg_prev_Ω hdom_prev).le.trans
              ih.1.le
          · exact ih.1.le
        rw [ht_eq] at hF_le
        exact (hF_le.not_gt (lt_nextEps β)).elim
      · exact heq
      · have h1 : β < thetaLim stdΩ 0 (stdΩ 1 + (a + ((k + 1 : ℕ) : O))) := by
          change nextEps^[k + 1] a < _
          rw [← ih.1]
          exact thetaLim_add_lt stdLadder (dvd_refl _) hstep_lt harg_succ_Ω dom_succ
        have h2 : nextEps β ≤ thetaLim stdΩ 0 (stdΩ 1 + (a + ((k + 1 : ℕ) : O))) :=
          nextEps_le_of_lt_eps h1 heps_succ
        have h3 : thetaLim stdΩ 0 (stdΩ 1 + (a + ((k + 1 : ℕ) : O))) < nextEps β :=
          ht_eq ▸ thetaLim_add_lt stdLadder (dvd_refl _) hgt htΩ dom_t
        exact (h2.not_gt h3).elim
    rw [hnext, ← hteq]
    exact ⟨ht_eq, by simpa [infOp_one] using hnext_inf⟩

theorem BHO_orbit_zetaDeg_zero (k : ℕ) :
    zetaDeg stdΩ (nextEps^[k + 1] a) = 0 := by
  let e := nextEps^[k + 1] a
  have hargI : a + (k : O) < infOp 1 :=
    (principal_of_eps (opow_infOp (.inl rfl))) aI
      ((natCast_lt_omega0 k).trans ((omega0_le_of_opow_self ae).trans_lt aI))
  obtain ⟨dom, _, _, _⟩ := band_dom_of_lt_inf hargI
  have hargΩ : a + (k : O) < stdΩ 1 :=
    (hargI.trans_eq infOp_one).trans (oneInf_lt stdLadder)
  have heq : thetaLim stdΩ 0 (stdΩ 1 + (a + (k : O))) = e := (thetaLim_BHO_orbit k).1
  have hD : argD stdΩ e = stdΩ 1 := by
    rw [← heq]
    exact theta0_argD stdLadder dom (dvd_refl _) hargΩ
  have hE : argE stdΩ e = a + (k : O) := by
    rw [← heq]
    unfold argE
    rw [arg0_thetaLim stdLadder dom, (lvl_split0 stdLadder (dvd_refl _) hargΩ).2]
  rw [zetaDeg_eq_zero_iff, hD, hE]
  cases k with
  | zero =>
    left
    simpa only [Nat.cast_zero, add_zero] using isSupPt_BHO
  | succ m =>
    right; right
    rw [Nat.cast_succ, ← add_assoc]
    have hne : a + (m : O) + 1 ≠ 0 := (zero_le.trans_lt (lt_add_one _)).ne'
    have h1 := opow_logend hne
    rw [logend_add_one, opow_zero] at h1
    exact h1.symm

theorem BHO_orbit_lambda_eq_self (k : ℕ) :
    lambdaOp stdΩ (baseΩ (nextEps^[k + 1] a)) (nextEps^[k + 1] a) = nextEps^[k + 1] a := by
  let e := nextEps^[k + 1] a
  have he : IsEps e := nextEps_iter_isEps a k
  have heI : e < infOp 1 := (thetaLim_BHO_orbit k).2
  have hargI : a + (k : O) < infOp 1 :=
    (principal_of_eps (opow_infOp (.inl rfl))) aI
      ((natCast_lt_omega0 k).trans ((omega0_le_of_opow_self ae).trans_lt aI))
  obtain ⟨dom, _, _, _⟩ := band_dom_of_lt_inf hargI
  have hargΩ : a + (k : O) < stdΩ 1 :=
    (hargI.trans_eq infOp_one).trans (oneInf_lt stdLadder)
  have hD : argD stdΩ e ≠ 0 := by
    change argD stdΩ (nextEps^[k + 1] a) ≠ 0
    rw [← (thetaLim_BHO_orbit k).1, theta0_argD stdLadder dom (dvd_refl _) hargΩ]
    exact (stdLadder.pos 1).ne'
  have hθ := evalTheta (.inl rfl : IsE1 (1 : O)) (epsP₁₉ he) (one_lt_of_eps he).le heI
  rw [baseΩ_one] at hθ
  have hlam := (lemma_3_14a stdLadder (baseLadder (.inr he)) (baseΩ_zero e) hθ hD).2
  have hmu : muOp stdΩ (baseΩ e) e = ω := by
    have hprevI : nextEps^[k] a < infOp 1 := by
      cases k with
      | zero => simpa using aI
      | succ m => exact (thetaLim_BHO_orbit m).2
    have hstep : e = nextEps (nextEps^[k] a) := Function.iterate_succ_apply' nextEps k a
    rw [← baseΩ_one]
    change muBase 1 e = ω
    rw [hstep]
    exact DotWilkenBridgeArithmetic.muBase_one_nextEps hprevI
  have logw : logend (ω : O) = 1 := by
    have E := opow_logend_of_principal isPrincipal_add_omega0 omega0_ne_zero
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective (E.trans (opow_one ω).symm)
  have ch : chi (baseΩ e) (limPart (logend ω)) = 0 := by
    rw [logw]
    have p : limPart (1 : O) = 0 := by
      unfold limPart
      rw [Ordinal.div_eq_zero_of_lt one_lt_omega0, mul_zero]
    rw [p]
    exact chi_of_lt ((baseLadder (.inr he)).pos 0)
  rw [hmu, rhoOp_of_chi_zero ch, logw, baseΩ_zero, mul_one, BHO_orbit_zetaDeg_zero k, add_zero] at hlam
  exact hlam

/-! ### Section 3: Exact `tsBase 1` and `κ`-agreement along the orbit and at `nextEpsLimit (towerID 1)` -/

private theorem eps_between_BHO_and_nextEpsLimit {b : O} (hb : IsEps b) (hab : a < b)
    (hbL : b < nextEpsLimit a) : ∃ j : ℕ, b = nextEps^[j + 1] a := by
  have hex : ∃ m : ℕ, b < nextEps^[m + 1] a := by
    rw [nextEpsLimit_eq_iSup_shift a 1] at hbL
    exact Ordinal.lt_iSup_iff.1 hbL
  have hm : b < nextEps^[Nat.find hex + 1] a := Nat.find_spec hex
  cases hm_eq : Nat.find hex with
  | zero =>
    rw [hm_eq] at hm
    have hm0 : b < nextEps a := by simpa using hm
    exact ((nextEps_le_of_lt_eps hab hb).not_gt hm0).elim
  | succ j =>
    rw [hm_eq] at hm
    have hle : nextEps^[j + 1] a ≤ b := not_lt.1 (Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self j))
    refine ⟨j, le_antisymm ?_ hle⟩
    by_contra! hlt
    have hstep : nextEps^[j + 2] a = nextEps (nextEps^[j + 1] a) :=
      Function.iterate_succ_apply' nextEps (j + 1) a
    rw [hstep] at hm
    exact hm.not_ge (nextEps_le_of_lt_eps hlt hb)

private theorem nextEpsLimit_BHO_lt_inf : nextEpsLimit a < infOp 1 := by
  have hL : nextEpsLimit a < towerID 2 :=
    HeightStopsExactSmallMuTail.nextEpsLimit_lt_towerID_succ 1
      (HeightChainUpper.interval.1.trans HeightChainUpper.interval.2)
  exact hL.trans (by
    rw [infOp_one]
    exact DotWilkenHeight.towerID_lt_W 2)

theorem tsBase_one_of_gt_c_le_nextEpsLimit {e : O} (he : IsEps e) (hce : c < e)
    (heL : e ≤ nextEpsLimit a) : tsBase 1 e = [e] ∧ fixedOps.kappa [] e = e := by
  have heI : e < infOp 1 := heL.trans_lt nextEpsLimit_BHO_lt_inf
  have he1 : (1 : O) < e := one_lt_of_eps he
  have hM := lemma_3_21_mult (.inl rfl : IsE1 (1 : O)) (epsP₁₉ he) (epsMult₁₉ he) he1 heI
  have hts : ∀ s : List O, MultPath 1 s e → tsBase 1 e = [e] := by
    intro s hP
    cases hP with
    | first _ hE _ => exact hE
    | @step _ b _ _ hb hbe hcov _ _ =>
      exfalso
      rcases lt_trichotomy b a with hba | rfl | hab
      · have h1 := (all_earlier_arith_caps_lt_epsilon_below_BHO hb ae hba le_rfl).1
        exact (h1.trans (ac.trans hce)).not_ge hcov
      · rw [amu] at hcov
        exact hce.not_ge hcov
      · obtain ⟨j, rfl⟩ := eps_between_BHO_and_nextEpsLimit hb hab (hbe.trans_le heL)
        have hprevI : nextEps^[j] a < infOp 1 := by
          cases j with
          | zero => simpa using aI
          | succ m => exact (thetaLim_BHO_orbit m).2
        have hstep : nextEps^[j + 1] a = nextEps (nextEps^[j] a) :=
          Function.iterate_succ_apply' nextEps j a
        have hmu : muBase 1 (nextEps^[j + 1] a) = ω :=
          hstep ▸ DotWilkenBridgeArithmetic.muBase_one_nextEps hprevI
        rw [hmu] at hcov
        exact ((omega0_le_of_opow_self ce).trans_lt hce).not_ge hcov
  have hts_eq : tsBase 1 e = [e] := hts _ hM
  have hZ := upsilonSeg_eq_zero_iff.2 (heI.trans_eq upsilon_one.symm)
  have htsExt : tsExt e = [e] := by simpa [tsExt, hZ, upsilon_zero, tsBase] using hts_eq
  have hK : fixedOps.kappa [] e = e := by
    rw [first_sector_fixed_kappa_eval (epsP₁₉ he) heI]
    change eval [e] = e
    rw [← htsExt]
    exact repaired_thm336.2.2.1 e (epsP₁₉ he)
  exact ⟨hts_eq, hK⟩

private theorem lhVal_BHO_lt_of_gt_c {e : O} (he : IsEps e) (hce : c < e) : lhVal a < e := by
  have hlh : lhVal a = c * ω + c := by
    have hd := (data RnWilken313.presents_rows).2.2.2.2
    rw [hd, chain, mul_add_one]
  rw [hlh]
  exact (principal_of_eps he) ((epsMult₁₉ he).1 hce ((omega0_le_of_opow_self ce).trans_lt hce)) hce

theorem BHO_orbit_kappa_agreement {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    let e := nextEps^[k + 1] a
    kappaVal R e = fixedOps.kappa [] e ∧
      (k = 0 → kappaVal R e = c * c) ∧
      (0 < k → kappaVal R e = e) := by
  cases k with
  | zero =>
    have hK : kappaVal R c = c * c := (intrinsic hR).2.2.2.2.1
    exact ⟨hK.trans BHO_nextEps_wilken_kappa.symm, fun _ => hK, fun h => (Nat.lt_irrefl 0 h).elim⟩
  | succ m =>
    let e := nextEps^[m + 2] a
    have he : IsEps e := nextEps_iter_isEps a (m + 1)
    have hce : c < e := nextEps_iter_strictMono a (by omega : 1 < m + 2)
    have heL : e ≤ nextEpsLimit a := (nextEps_iter_lt_nextEpsLimit a (m + 2)).le
    have hlh_pos : (0 : O) < lhVal a := by
      have hd := (data hR).2.2.2.2
      rw [hd, chain]
      exact mul_pos (one_lt_of_eps ce).pos (lt_add_one _ |> zero_le.trans_lt)
    have hK_nat : kappaVal R e = e := by
      rw [(kappaVal_nextEps_iter_eq_lhVal_mul hR aA ae (m + 1)).1]
      exact mul_eps_eq_of_lt hlh_pos (lhVal_BHO_lt_of_gt_c he hce) he
    have hK_wilk : fixedOps.kappa [] e = e := (tsBase_one_of_gt_c_le_nextEpsLimit he hce heL).2
    exact ⟨hK_nat.trans hK_wilk.symm, fun h => (Nat.succ_ne_zero m h).elim, fun _ => hK_nat⟩

theorem BHO_nextEpsLimit_kappa_agreement {R : Rows} (hR : presents (· ≤ 2) false R) :
    let L := nextEpsLimit a
    kappaVal R L = fixedOps.kappa [] L ∧
      kappaVal R L = L ∧
      Stops R L ∧
      TerminalCapClosed R L := by
  let L := nextEpsLimit a
  have hL : IsEps L := (isEpsLimit_nextEpsLimit a).1
  have hcL : c < L := nextEps_iter_lt_nextEpsLimit a 1
  have hlh_lt : lhVal a < L := lhVal_BHO_lt_of_gt_c hL hcL
  have hK_a : kappaVal R a = a := (data hR).1
  have hst_iff := stops_nextEpsLimit_iff_of_kappa_lt hR aA ae (hK_a.symm ▸ (ac.trans hcL))
  have hst : Stops R L := hst_iff.1.2 hlh_lt
  have hK_nat : kappaVal R L = L := hst_iff.2.1.1 hst
  have htc : TerminalCapClosed R L := hst_iff.2.2.1 hst
  have hK_wilk : fixedOps.kappa [] L = L := (tsBase_one_of_gt_c_le_nextEpsLimit hL hcL le_rfl).2
  exact ⟨hK_nat.trans hK_wilk.symm, hK_nat, hst, htc⟩

/-! ### Section 4: Uniform full `ν`-agreement and repaired Wilken terminal wall along the `nextEps`-orbit of `BHO` -/

private theorem logend_nat (n : ℕ) : logend (n : O) = 0 := by
  cases n with
  | zero => simp [logend]
  | succ m =>
    rw [Nat.cast_succ]
    exact logend_add_one (m : O)

private theorem fixed_nu_nat_at_mu_omega {e : O} (he : IsEps e) (heI : e < infOp 1)
    (hmu : muBase 1 e = ω) (n : ℕ) :
    fixedOps.nu [e] (n : O) = fixedOps.kappa [] e * ((n : O) + 1) := by
  let S := singletonScope e he heI
  have hEv : eval [e] = fixedOps.kappa [] e :=
    (first_sector_fixed_kappa_eval (epsP₁₉ he) heI).symm
  have hpair0 : trackingPair [e] 0 = (0, 0) := by
    let N : Nonempty (Scope [e]) := ⟨S⟩
    have ne : ([e] : List O) ≠ [] := by simp
    rw [trackingPair, if_neg ne, dif_pos N, scope_unique ne (Classical.choice N) S]
    simpa using scope_nat S 0
  have hle : ∀ m : ℕ, (m : O) ≤ muBase 1 e := fun m => hmu.symm ▸ (natCast_lt_omega0 m).le
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, mul_one, fixed_singleton_fullNu he heI zero_le, fullNu_zero]
    exact hEv
  | succ m ih =>
    have hm_lt : (m : O) < muBase 1 e := hmu.symm ▸ natCast_lt_omega0 m
    have hm_inf : (m : O) < oneInf (baseΩ e) :=
      hm_lt.trans (evalMuBounds (.inl rfl : IsE1 (1 : O)) he (one_lt_of_eps he) heI).2
    have hq : queried e (m : O) = 0 := by
      rw [queried, rhoExt_of_ne hm_inf.ne,
        DotWilkenHeight.wilken_rho_at_low_exponent he (by rw [logend_nat]; exact zero_le),
        logend_nat, mul_zero]
    have hchi : chiExt (baseΩ e) (m : O) = 0 := by
      rw [chiExt_of_ne hm_inf.ne]
      cases m with
      | zero =>
        simp only [Nat.cast_zero]
        exact chi_of_lt (by simpa [baseΩ_zero] using (one_lt_of_eps he).pos)
      | succ j =>
        have hne : ((j + 1 : ℕ) : O) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        have htEnd : tEnd (((j + 1 : ℕ) : O)) = 1 := by
          have h1 := opow_logend hne
          rw [logend_nat, opow_zero] at h1
          exact h1.symm
        rw [chi_tEnd (baseLadder (.inr he)) hne, htEnd]
        exact chi_of_lt (by simpa [baseΩ_zero] using one_lt_of_eps he)
    have hoff : fixedOffset e (m : O) = 0 := by
      simp [fixedOffset, depthOffset, hq, hpair0]
    have hdual : dualAt e (m : O) = 1 := by simp [dualAt, hchi]
    rw [fixed_singleton_fullNu he heI (hle (m + 1)), Nat.cast_succ, fullNu_successor,
      ← fixed_singleton_fullNu he heI (hle m)]
    change fixedOps.nu [e] (m : O) + fixedOffset e (m : O) + (dualAt e (m : O) : O) * eval [e] = _
    rw [hoff, add_zero, hdual, Nat.cast_one, one_mul, hEv, ih, ← mul_add_one]

private theorem fixed_nu_omega_of_tsBase {e x : O} (he : IsEps e) (heI : e < infOp 1)
    (hmu : muBase 1 e = ω) (hxP : IsAddPrincipal x) (hx1 : (1 : O) < x) (hxI : x < infOp 1)
    (hts : tsBase 1 x = [e]) :
    fixedOps.nu [e] ω = x * ω := by
  have h1 : fixedOps.nu [e] ω = eval [e, ω] :=
    (fixed_singleton_fullNu he heI hmu.symm.le).trans
      (fullNu_principal _ _ _ _ ⟨isPrincipal_add_omega0, omega0_ne_zero⟩ one_lt_omega0)
  rw [h1]
  have hR := case2_join_base (.inl rfl : IsE1 (1 : O)) hxP hx1 hxI (c := [])
    (by simpa using hts) he (by simpa using one_lt_of_eps he) (one_lt_of_eps he) heI [ω]
    (by simp) (show InMNF [ω] from ⟨by simp, by
      intro y hy; simp at hy; subst y
      exact ⟨multPrincipal_edges.2, ⟨isPrincipal_add_omega0, omega0_ne_zero⟩⟩⟩)
    (by intro y hy; simp at hy; subst y; exact omega0_le_of_opow_self he)
    (by simp [hmu])
  rw [hts] at hR
  have hxωI : x * ω < infOp 1 :=
    (epsMult₁₉ (opow_infOp (.inl rfl))).1 hxI ((omega0_le_of_opow_self he).trans_lt heI)
  have hZ := upsilonSeg_eq_zero_iff.2 (hxωI.trans_eq upsilon_one.symm)
  have htsExt : tsExt (x * ω) = [e, ω] := by
    simpa [tsExt, hZ, upsilon_zero, tsBase] using hR
  exact htsExt ▸ (repaired_thm336.2.2.1 (x * ω)
    (eval_mul_principal hxP ⟨isPrincipal_add_omega0, omega0_ne_zero⟩))

private theorem trackingPair_self_total {e : O} (he : IsEps e) (heI : e < infOp 1) :
    (trackingPair [e] e).total = fixedOps.kappa [] e := by
  let S := singletonScope e he heI
  let s : State primaryBlock :=
    ⟨S.stack, e, S.legal, stack_base_cap S.legal, lt_infOp (S.stack.baseE S.legal)⟩
  have hpair := tracking_pair_from_state s (by change [e] ≠ []; simp)
  change trackingPair [e] e = localCountableFix s at hpair
  have h1 := local_kappa_at_stack_base S.stack S.legal (by change [e] ≠ []; simp) he
  change (localCountableFix s).1 = eval [e] at h1
  have hsx : s.x = e := rfl
  have hsb : s.stack.base = e := rfl
  have h2 : (localCountableFix s).2 = 0 := by
    rw [localCountableFix, localFix_unfold, repairedBody, body]
    simp [selectPlan, hsx, hsb, epsP₁₉ he, (one_lt_of_eps he).pos.ne']
  rw [hpair, Pair.total, h1, h2, add_zero]
  exact (first_sector_fixed_kappa_eval (epsP₁₉ he) heI).symm

/-- **Main strictly-above-BHO bridge along the entire `nextEps`-orbit of `towerID 1`:**
for EVERY `k : ℕ`, letting `e := nextEps^[k + 1] (towerID 1)` and `κ := fixedOps.kappa [] e`,
- `kappaVal R e = κ` (with `κ = c * c` at `k = 0`, `κ = e` for `k ≥ 1`),
- `muVal R e = muBase 1 e = ω`,
- `∀ ξ ≤ ω, nuVal R e ξ = fixedOps.nu [e] ξ` (`= κ * (n + 1)` for `ξ = n : ℕ`, `= κ * ω` at `ξ = ω`),
- `(trackingPair [] e).total = κ * (ω + 1)`, and
- `(trackingPair [] e).total ≤ lhVal e ∧ lhVal e < κ * (ω + 2)`. -/
theorem BHO_orbit_full_nu_and_wall_bridge {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    let e := nextEps^[k + 1] a
    let κ := fixedOps.kappa [] e
    kappaVal R e = κ ∧
    muVal R e = muBase 1 e ∧
    muVal R e = ω ∧
    (∀ ξ ≤ ω, nuVal R e ξ = fixedOps.nu [e] ξ) ∧
    (∀ n : ℕ, nuVal R e (n : O) = κ * ((n : O) + 1)) ∧
    nuVal R e ω = κ * ω ∧
    (trackingPair [] e).total = κ * (ω + 1) ∧
    (trackingPair [] e).total ≤ lhVal e ∧
    lhVal e < κ * (ω + 2) := by
  let e := nextEps^[k + 1] a
  let κ := fixedOps.kappa [] e
  have he : IsEps e := nextEps_iter_isEps a k
  have heA : e < A := nextEps_iter_lt_A hR aA (k + 1)
  have heI : e < infOp 1 := (thetaLim_BHO_orbit k).2
  have hprevA : nextEps^[k] a < A := nextEps_iter_lt_A hR aA k
  have hprevI : nextEps^[k] a < infOp 1 := by
    cases k with
    | zero => simpa using aI
    | succ m => exact (thetaLim_BHO_orbit m).2
  have hstep : e = nextEps (nextEps^[k] a) := Function.iterate_succ_apply' nextEps k a
  have hK : kappaVal R e = κ := (BHO_orbit_kappa_agreement hR k).1
  have hM_nat : muVal R e = ω := hstep ▸ pureMu_eq_omega_at_nextEps hR hprevA
  have hM_wilk : muBase 1 e = ω := hstep ▸ DotWilkenBridgeArithmetic.muBase_one_nextEps hprevI
  have hκ_data : IsAddPrincipal κ ∧ (1 : O) < κ ∧ κ < infOp 1 ∧ tsBase 1 κ = [e] := by
    cases k with
    | zero =>
      have hκc : κ = c * c := BHO_nextEps_wilken_kappa
      have hc1 : (1 : O) < c := one_lt_of_eps ce
      have hcI : c < infOp 1 := (thetaLim_BHO_orbit 0).2
      have hccI : c * c < infOp 1 := (epsMult₁₉ (opow_infOp (.inl rfl))).1 hcI hcI
      have hZ := upsilonSeg_eq_zero_iff.2 (hccI.trans_eq upsilon_one.symm)
      have hts : tsBase 1 (c * c) = [c] := by
        have h := BHO_nextEps_square_ts
        simpa [tsExt, hZ, upsilon_zero, tsBase] using h
      refine ⟨hκc ▸ eval_mul_principal (epsP₁₉ ce) (epsP₁₉ ce),
        hκc ▸ (hc1.trans (by simpa only [mul_one] using mul_lt_mul_of_pos_left hc1 hc1.pos)),
        hκc ▸ hccI, hκc ▸ hts⟩
    | succ m =>
      have hce : c < e := nextEps_iter_strictMono a (by omega : 1 < m + 2)
      have heL : e ≤ nextEpsLimit a := (nextEps_iter_lt_nextEpsLimit a (m + 2)).le
      have hts_k := tsBase_one_of_gt_c_le_nextEpsLimit he hce heL
      have hκe : κ = e := hts_k.2
      rw [hκe]
      exact ⟨epsP₁₉ he, one_lt_of_eps he, heI, hts_k.1⟩
  have hnu_nat_n : ∀ n : ℕ, nuVal R e (n : O) = κ * ((n : O) + 1) := fun n => by
    rw [finite_native_nu_at_mu_omega hR heA he hM_nat n, hK]
  have hnu_nat_ω : nuVal R e ω = κ * ω := by
    rw [native_nu_omega_exact hR heA he hM_nat, hK]
  have hnu_wilk_ω : fixedOps.nu [e] ω = κ * ω :=
    fixed_nu_omega_of_tsBase he heI hM_wilk hκ_data.1 hκ_data.2.1 hκ_data.2.2.1 hκ_data.2.2.2
  have hnu_all : ∀ ξ ≤ ω, nuVal R e ξ = fixedOps.nu [e] ξ := by
    intro ξ hξ
    rcases hξ.lt_or_eq with hlt | rfl
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
      rw [hnu_nat_n n, fixed_nu_nat_at_mu_omega he heI hM_wilk n]
    · exact hnu_nat_ω.trans hnu_wilk_ω.symm
  have htot : (trackingPair [] e).total = κ * (ω + 1) := by
    have hM1 : (1 : O) < muBase 1 e := hM_wilk ▸ one_lt_omega0
    rw [global_epsilon_wall_formula he heI hM1, hM_wilk, hnu_wilk_ω,
      BHO_orbit_lambda_eq_self k, trackingPair_self_total he heI]
    change κ + (κ * ω + κ) = κ * (ω + 1)
    have hκ0 : (0 : O) < κ := zero_lt_one.trans hκ_data.2.1
    have hκω : κ < κ * ω := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 hκ0
    have hP : IsPrincipal (· + ·) (κ * ω) :=
      (eval_mul_principal hκ_data.1 ⟨isPrincipal_add_omega0, omega0_ne_zero⟩).1
    rw [← add_assoc, hP.add_eq_right hκω, mul_add_one]
  have hbd := terminal_wall_omega_bounds hR heA he hM_nat
  rw [hK] at hbd
  exact ⟨hK, hM_nat.trans hM_wilk.symm, hM_nat, hnu_all, hnu_nat_n, hnu_nat_ω, htot,
    htot ▸ hbd.1, hbd.2⟩

/-- **Explicit non-identity-`κ` bridge at `c = nextEps (towerID 1)`** (the very first epsilon
ordinal strictly above `BHO`, where `κ(c) = c * c ≠ c`): exact agreement of `κ`, `μ`, and full
`ν` (`∀ ξ ≤ ω`), exact repaired Wilken total `(trackingPair [] c).total = c * c * (ω + 1)`,
and native wall bracket `c * c * (ω + 1) ≤ lhVal c < c * c * (ω + 2)`. -/
theorem BHO_nextEps_nonid_kappa_full_bridge {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R c = fixedOps.kappa [] c ∧
    kappaVal R c = c * c ∧
    muVal R c = muBase 1 c ∧
    muVal R c = ω ∧
    (∀ ξ ≤ ω, nuVal R c ξ = fixedOps.nu [c] ξ) ∧
    (∀ n : ℕ, nuVal R c (n : O) = c * c * ((n : O) + 1)) ∧
    nuVal R c ω = c * c * ω ∧
    (trackingPair [] c).total = c * c * (ω + 1) ∧
    c * c * (ω + 1) ≤ lhVal c ∧
    lhVal c < c * c * (ω + 2) := by
  have h := BHO_orbit_full_nu_and_wall_bridge hR 0
  change kappaVal R c = fixedOps.kappa [] c ∧
    muVal R c = muBase 1 c ∧
    muVal R c = ω ∧
    (∀ ξ ≤ ω, nuVal R c ξ = fixedOps.nu [c] ξ) ∧
    (∀ n : ℕ, nuVal R c (n : O) = fixedOps.kappa [] c * ((n : O) + 1)) ∧
    nuVal R c ω = fixedOps.kappa [] c * ω ∧
    (trackingPair [] c).total = fixedOps.kappa [] c * (ω + 1) ∧
    (trackingPair [] c).total ≤ lhVal c ∧
    lhVal c < fixedOps.kappa [] c * (ω + 2) at h
  have hκ : fixedOps.kappa [] c = c * c := BHO_nextEps_wilken_kappa
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [hκ] at h5 h6 h7 h9
  exact ⟨h1, h1.trans hκ, h2, h3, h4, h5, h6, h7, h7 ▸ h8, h9⟩

/-- **Explicit higher-iterate bridge at `e = nextEps^[m + 2] (towerID 1)` (`m : ℕ`)**, where `κ`
returns to the identity: exact agreement of `κ`, `μ`, and full `ν` (`∀ ξ ≤ ω`), exact repaired
Wilken total `(trackingPair [] e).total = e * (ω + 1)`, and native wall bracket
`e * (ω + 1) ≤ lhVal e < e * (ω + 2)`. -/
theorem BHO_orbit_higher_full_bridge {R : Rows} (hR : presents (· ≤ 2) false R) (m : ℕ) :
    let e := nextEps^[m + 2] a
    kappaVal R e = fixedOps.kappa [] e ∧
    kappaVal R e = e ∧
    muVal R e = muBase 1 e ∧
    muVal R e = ω ∧
    (∀ ξ ≤ ω, nuVal R e ξ = fixedOps.nu [e] ξ) ∧
    (∀ n : ℕ, nuVal R e (n : O) = e * ((n : O) + 1)) ∧
    nuVal R e ω = e * ω ∧
    (trackingPair [] e).total = e * (ω + 1) ∧
    e * (ω + 1) ≤ lhVal e ∧
    lhVal e < e * (ω + 2) := by
  let e := nextEps^[m + 2] a
  have h := BHO_orbit_full_nu_and_wall_bridge hR (m + 1)
  dsimp only at h
  have hκ : fixedOps.kappa [] e = e :=
    (BHO_orbit_kappa_agreement hR (m + 1)).1.symm.trans
      ((BHO_orbit_kappa_agreement hR (m + 1)).2.2 (Nat.succ_pos m))
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [hκ] at h5 h6 h7 h9
  exact ⟨h1, h1.trans hκ, h2, h3, h4, h5, h6, h7, h7 ▸ h8, h9⟩

end
end LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit

#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.BHO_unconditional_four_way_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.kappa_agreement_through_BHO_nextEps_unconditional
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.thetaLim_omega1_add_lt_BHO
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.isSupPt_BHO
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.thetaLim_BHO_nextEps
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.thetaLim_BHO_orbit
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.BHO_orbit_zetaDeg_zero
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.BHO_orbit_lambda_eq_self
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.tsBase_one_of_gt_c_le_nextEpsLimit
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.BHO_orbit_kappa_agreement
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.BHO_nextEpsLimit_kappa_agreement
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.BHO_orbit_full_nu_and_wall_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.BHO_nextEps_nonid_kappa_full_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgeBHONextEpsOrbit.BHO_orbit_higher_full_bridge
