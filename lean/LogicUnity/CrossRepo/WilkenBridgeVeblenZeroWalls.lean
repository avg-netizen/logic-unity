import LogicUnity.CrossRepo.DotWilkenBridgeVeblenAnchors
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall
import LogicUnity.CrossRepo.Wilken2021W211KappaPrincipalRays

/-!
# WILKEN-BRIDGE: Full 4-Way Native / Repaired-Wilken Agreement (Including Terminal Walls)
at All Finite Veblen Zero Anchors `φ(n+1, 0)` and the First Limit Veblen Anchor `φ(ω, 0)`

Proves unconditionally for every `R : Rows` with `presents (· ≤ 2) false R`:
1. **`veblen_zero_lambda_exact`**: for every `0 < γ < Γ₀`, with `a = veblen γ 0`,
   `lambdaOp stdΩ (baseΩ a) a = a * γ`.
2. **`finite_veblen_zero_repaired_lambda_total`** & **`limit_veblen_zero_repaired_lambda_total`**:
   - At `a = forkBase n = φ(n+1, 0)`:
     `(trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total = a * ((n+1 : ℕ) : O)` (depth `0`).
   - At `a = limitForkBase = φ(ω, 0)`:
     `trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * ω, 1)`, so `.total = a * ω + 1` (depth `1`).
3. **`finite_veblen_zero_native_wall_exact`** & **`limit_veblen_zero_native_wall_exact`**:
   - At `a = forkBase n`:
     `lhVal a = a * (ω : O) ^ ((n+1 : ℕ) : O) + a * ((n+1 : ℕ) : O)` and
     `lh2 R (nuVal R a (muVal R a)) = lhVal a`.
   - At `a = limitForkBase`:
     `lhVal a = p3Roof = a * (ω : O) ^ ω + a * ω + 1 = p3Value` and
     `lh2 R (nuVal R a (muVal R a)) = p3Middle = a * (ω : O) ^ ω + a * ω` (strictly below `lhVal a` by `1`).
4. **`finite_veblen_zero_full_repaired_comparison`** & **`limit_veblen_zero_full_repaired_comparison`**:
   Full 4-way native / repaired-Wilken agreement (`κ`, `μ`, `ν`, and `lhVal a = (trackingPair [] a).total`)
   at all `φ(n+1, 0)` (`n : ℕ`) and at `φ(ω, 0)`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnKappaIndex (laws)
open HeightThetaGammaZero (gamma0_lt_stdΩ_one theta_std_two_one_Omega1
  theta_std_two_zero_veblen veblenShift_zero veblen_lt_gamma0_of_lt
  isSuccLimit_gamma0_local bigTheta_std_two_two_zero_eq_gamma0
  bigTheta_std_two_two_zero_lt_oneInf lt_veblen_zero_of_lt_gamma0 omega0_lt_gamma0_local)
open DotWilkenBridgeVeblenAnchors (wilken_mu_at_veblen_zero pure_mu_bridge_at_finite_veblen
  pure_mu_bridge_at_omega_veblen)
open DotWilkenBridgeFiniteVeblenUpper (forkBase fork_at_power_block)
open DotWilkenBridgeLimitVeblenUpper (limitForkBase)
open DotWilkenBridgeExactP3 (native_mu_at_finite_veblen native_mu_at_omega_veblen
  p3Start p3Middle p3Roof p3_literal_edges exact_native_p3_value)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgePowerTerminal (powerTail terminal_wall_power_bounds)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf first_sector_epsilon_grid_identity)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula)
open DotWilkenBridgeFullCommonNu (native_repaired_nu_entire_common_domain)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope primary_floor)
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_one repaired_singleton_base)
open DotWilkenBridgeNextEpsilonCone (epsilon_scope_local_principal_before_next)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open RnSharpWilkenLandmarks (forkPos_of_vec fork_sharp_source_le p3_sharp_source_le)
open RnSigmaRefutation (p3Value)
open Wilken2021W22Witness (theta0_argD)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W211KappaPrincipalRays (public_same_principal_band_sum)

noncomputable section
set_option maxHeartbeats 1600000

private theorem gamma0_le_towerID_one : (Γ₀ : O) ≤ towerID 1 := by
  rw [← bigTheta_std_two_two_zero_eq_gamma0, DotWilkenHeight.towerID_eq_thetaSup]
  exact (lt_thetaSup (n := 2) (j := 0) stdLadder (by decide) 2).le

private theorem veblen_zero_isEps {γ : O} (gp : 0 < γ) : IsEps (veblen γ 0) :=
  (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp 0)

private theorem forkBase_lt_gamma (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    (zero_le.trans_lt omega0_lt_gamma0_local)

private theorem limitForkBase_lt_gamma : limitForkBase < Γ₀ :=
  veblen_lt_gamma0_of_lt omega0_lt_gamma0_local (zero_le.trans_lt omega0_lt_gamma0_local)

/-! ### Section 1: Exact Wilken `lambdaOp` at every positive Veblen zero anchor `φ(γ, 0)` -/

/-- Exact Wilken `λ`-value at every positive Veblen zero anchor `a = φ(γ, 0)` with `0 < γ < Γ₀`:
`lambdaOp stdΩ (baseΩ a) a = a * γ`. -/
theorem veblen_zero_lambda_exact {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀) :
    let a := veblen γ 0
    lambdaOp stdΩ (baseΩ a) a = a * γ := by
  let a := veblen γ 0
  let D := stdΩ 1 * γ
  let L := stdLadder
  have Lpos := L.pos 1
  have dsmall : D < stdΩ 1 * stdΩ 1 :=
    (Ordinal.isNormal_mul_right Lpos).strictMono (gΓ.trans gamma0_lt_stdΩ_one)
  have sq : bigTheta stdΩ 2 2 1 = stdΩ 1 * stdΩ 1 := by
    rw [bigTheta_top (Ω := stdΩ) (n := 2) (k := 2) (j := 1) (by omega)]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [theta_zero (by omega) L, theta_std_two_one_Omega1]
  have d2 : D < thetaSup stdΩ 2 1 :=
    dsmall.trans (sq ▸ lt_thetaSup (n := 2) (j := 1) L (by decide) 2)
  have dom : D < thetaLimSup stdΩ 1 :=
    d2.trans_le (Ordinal.le_iSup (fun n => thetaSup stdΩ (n + 2) 1) 0)
  have eval : thetaLim stdΩ 0 D = a := by
    rw [thetaLim_eq L (by decide) d2, ← add_zero D]
    change theta stdΩ 2 0 (stdΩ 1 * γ + 0) = _
    rw [theta_std_two_zero_veblen _ gΓ _ Lpos, veblenShift_zero]
  have ep : IsEps a := veblen_zero_isEps gp
  have cut : a < oneInf stdΩ :=
    (veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt).trans
      (bigTheta_std_two_two_zero_eq_gamma0 ▸ bigTheta_std_two_two_zero_lt_oneInf)
  have ha1 : a < stdΩ 1 := cut.trans (oneInf_lt L)
  have hθ0 : IsTheta0 stdΩ a :=
    ⟨(TLim_zero_iff_lt_oneInf L ha1).2 cut, (epsP₁₉ ep).1,
      (stdΩ_zero ▸ (one_lt_of_eps ep).le : stdΩ 0 ≤ a), ha1⟩
  have harg0 : arg0 stdΩ a = D := by
    rw [← eval]
    exact arg0_thetaLim L dom
  have hargD : argD stdΩ a = D := by
    rw [← eval]
    have T := theta0_argD L (s := 0) (d := D)
      (by simpa only [add_zero] using dom) (dvd_mul_right _ _) Lpos
    simpa only [add_zero] using T
  have hargD_ne : argD stdΩ a ≠ 0 := by
    rw [hargD]
    exact (mul_pos Lpos gp).ne'
  have hargE : argE stdΩ a = 0 := by
    have hsum := argD_add_argE (Ω := stdΩ) a
    rw [hargD, harg0] at hsum
    exact add_left_cancel (hsum.trans (add_zero D).symm)
  have hzeta : zetaDeg stdΩ a = 0 :=
    zetaDeg_eq_zero_iff.2 (Or.inr (Or.inl hargE))
  let M := baseLadder (.inr ep)
  have h314 := (lemma_3_14a L M (baseΩ_zero a) hθ0 hargD_ne).2
  have hmu : muOp stdΩ (baseΩ a) a = (ω : O) ^ γ := by
    have h := wilken_mu_at_veblen_zero gp gΓ
    unfold muBase at h
    rwa [baseΩ_one] at h
  have low : limPart γ < baseΩ a 0 := by
    rw [baseΩ_zero]
    exact (Ordinal.mul_div_le γ ω).trans_lt (lt_veblen_zero_of_lt_gamma0 gΓ)
  have hchi : chi (baseΩ a) (limPart γ) = 0 := chi_of_lt low
  change lambdaOp stdΩ (baseΩ a) a = a * γ
  rw [h314, hzeta, add_zero, hmu]
  unfold rhoOp
  rw [baseΩ_zero, mu_log_pow, hchi, Nat.cast_zero, Ordinal.sub_zero, limPart_add_mod]

/-! ### Section 2: Repaired Wilken `trackingPair` on `lambdaOp` at `φ(n+1, 0)` and `φ(ω, 0)` -/

/-- Exact repaired Wilken tracking pair on `lambdaOp` at `a = forkBase n = φ(n+1, 0)`:
`trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * (n+1), 0)`. -/
theorem finite_veblen_zero_repaired_lambda_pair (n : ℕ) :
    let a := forkBase n
    trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * ((n + 1 : ℕ) : O), 0) := by
  let a := forkBase n
  have gp : (0 : O) < ((n + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos n
  have gΓ : ((n + 1 : ℕ) : O) < Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have E : IsEps a := veblen_zero_isEps gp
  have H : a ≤ towerID 1 := (forkBase_lt_gamma n).le.trans gamma0_le_towerID_one
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have hlam : lambdaOp stdΩ (baseΩ a) a = a * ((n + 1 : ℕ) : O) :=
    veblen_zero_lambda_exact gp gΓ
  let S := singletonScope a E ai
  have hcap : S.stack.cap = a * ((n + 1 : ℕ) : O) := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = _
    rw [primary_floor, baseΩ_one, hlam]
  have ap : 0 < a := (one_lt_of_eps E).pos
  have P : IsAddPrincipal a := epsP₁₉ E
  have hinf : a * ((n + 1 : ℕ) : O) < infOp a := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  have basePair : trackingPair [a] a = (a, 0) := by
    have hale : a ≤ S.stack.cap := by
      rw [hcap]
      nth_rw 1 [← mul_one a]
      exact mul_le_mul_right (by exact_mod_cast Nat.succ_pos n) a
    let s : State primaryBlock := ⟨S.stack, a, S.legal, hale, lt_infOp (.inr E)⟩
    have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
    exact F.trans (repaired_singleton_base E H s rfl rfl)
  have calcPair : ∀ j ≤ n, trackingPair [a] (a * ((j + 1 : ℕ) : O)) = (a * ((j + 1 : ℕ) : O), 0) := by
    intro j hj
    induction j with
    | zero => simpa using basePair
    | succ j ih =>
      have Cj : a * ((j + 1 + 1 : ℕ) : O) ≤ a * ((n + 1 : ℕ) : O) :=
        mul_le_mul_right (by exact_mod_cast Nat.succ_le_succ hj) a
      have sum : a + a * ((j + 1 : ℕ) : O) = a * ((j + 1 + 1 : ℕ) : O) := by
        calc
          a + a * ((j + 1 : ℕ) : O) = a * (1 + ((j + 1 : ℕ) : O)) := by rw [mul_add, mul_one]
          _ = a * ((j + 1 + 1 : ℕ) : O) := by rw [← Nat.cast_one, ← Nat.cast_add]; congr 2; omega
      have V : ValidKappa [a] (a + a * ((j + 1 : ℕ) : O)) := by
        apply Or.inr
        refine ⟨S, by simp, Or.inl ⟨?_, ?_⟩⟩
        · change a + a * ((j + 1 : ℕ) : O) ≤ S.stack.cap
          rwa [sum, hcap]
        · exact (sum.trans_le Cj).trans_lt hinf
      have F := public_same_principal_band_sum P
        (mul_pos ap (by exact_mod_cast Nat.succ_pos j))
        (sum.trans_lt ((isNormal_mul_right ap).strictMono (natCast_lt_omega0 _))) V
      rw [← sum, F, basePair, ih ((Nat.le_succ j).trans hj)]
      simp only [Pair.total, add_zero, sum]
  change trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = _
  rw [hlam]
  exact calcPair n le_rfl

/-- Exact repaired Wilken tracking pair on `lambdaOp` at `a = limitForkBase = φ(ω, 0)`:
`trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * ω, 1)`. -/
theorem limit_veblen_zero_repaired_lambda_pair :
    let a := limitForkBase
    trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * ω, 1) := by
  let a := limitForkBase
  let cap := a * ω
  have E : IsEps a := veblen_zero_isEps omega0_pos
  have H : a ≤ towerID 1 := limitForkBase_lt_gamma.le.trans gamma0_le_towerID_one
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have hlam : lambdaOp stdΩ (baseΩ a) a = cap :=
    veblen_zero_lambda_exact omega0_pos omega0_lt_gamma0_local
  let T := singletonScope a E ai
  have inside : cap < infOp a := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  have L : T.stack.cap = cap := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = cap
    rw [primary_floor, baseΩ_one, hlam]
  let s : State primaryBlock := ⟨T.stack, cap, T.legal, L.ge, inside⟩
  have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
  change trackingPair [a] cap = localCountableFix s at F
  change trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (cap, 1)
  rw [hlam, F]
  have ap : 0 < a := (one_lt_of_eps E).pos
  have P0 : (ω : O) ^ (a + 1) = cap := by rw [opow_add_one, E]
  have P : IsAddPrincipal s.x := by
    change IsAddPrincipal cap
    rw [← P0]
    exact ⟨isPrincipal_add_omega0_opow _, opow_ne_zero _ omega0_pos.ne'⟩
  have upper : a < cap := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 ap
  have B : cap < nextEps a := by
    have cp := nextEps_isEps a
    have al := lt_nextEps a
    have w : (ω : O) < nextEps a := (omega0_le_of_opow_self E).trans_lt al
    exact (epsMult₁₉ cp).1 al w
  have N : ¬ IsEps s.x := fun e => B.not_ge (nextEps_le_of_lt_eps upper e)
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal) upper s.inside P N
  let t := cutCall s _ J.1 J.2
  have X : t.dst.x = 1 := by
    change log ω (cap / a) = 1
    rw [Ordinal.mul_div_cancel _ ap.ne']
    nth_rw 2 [← opow_one (ω : O)]
    exact log_opow one_lt_omega0 1
  have g := repaired_singleton_one E t.dst rfl X
  have k := epsilon_scope_local_principal_before_next (C := primaryBlock) (s := s)
    rfl rfl rfl E H P upper B
  have D := congrArg Prod.snd
    (fixed_log (fun y h => (globalFix y (h.trans primaryBlock.small)).2) s P upper N)
  change (localCountableFix s).2 = (localCountableFix t.dst).total at D
  rw [g] at D
  exact Prod.ext k (by simpa only [Pair.total, add_zero] using D)

/-! ### Section 3: Exact Native Terminal Walls (`lhVal` and `lh2`) at `φ(n+1, 0)` and `φ(ω, 0)` -/

/-- Exact native terminal wall and `lh2` at `a = forkBase n = φ(n+1, 0)`:
both `lhVal a` and `lh2 R (nuVal R a (muVal R a))` equal `a * ω^(n+1) + a * (n+1)`. -/
theorem finite_veblen_zero_native_wall_exact {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let a := forkBase n
    let top := a * (ω : O) ^ ((n + 1 : ℕ) : O) + a * ((n + 1 : ℕ) : O)
    lhVal a = top ∧ lh2 R (nuVal R a (muVal R a)) = top := by
  let a := forkBase n
  let m : O := ((n + 1 : ℕ) : O)
  let top := a * (ω : O) ^ m + a * m
  have mp : (0 : O) < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
  have aΓ : a < Γ₀ := forkBase_lt_gamma n
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : (ω : O) ^ a = a := veblen_zero_isEps mp
  have kap : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le E).1
  have M : muVal R a = (ω : O) ^ m := native_mu_at_finite_veblen hR n
  have small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have hlo : top ≤ lhVal a := by
    have W := (terminal_wall_power_bounds hR aA E mp M.symm small).1
    simpa only [powerTail, kap, mul_add, add_zero] using W
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have ap : 0 < a := zero_lt_one.trans a1
  let ξ : O := (ω : O) ^ m
  let c0 := nuVal R a ξ
  have hc0 : c0 = a * ξ := by
    have N := nuVal_power_exact_of_small hR aA E small mp M.ge
    rwa [kap] at N
  let y0 (i : Fin (n + 1)) : O := c0 + a * ((i.val + 1 : ℕ) : O)
  have hy0_le (i : Fin (n + 1)) : y0 i ≤ top := by
    change c0 + a * ((i.val + 1 : ℕ) : O) ≤ a * ξ + a * m
    rw [hc0]
    exact add_le_add_right (mul_le_mul_right (by dsimp only [m]; exact_mod_cast (show i.val + 1 ≤ n + 1 by omega)) a) _
  have hy0_last : y0 (Fin.last n) = top := by
    change c0 + a * ((n + 1 : ℕ) : O) = a * ξ + a * m
    rw [hc0]
  have hN := nuVal_mem_nuSet hR a1 aA ai M.ge
  have hy0_bar (i : Fin (n + 1)) : y0 i ∈ blockJBar R a ξ := by
    rw [blockJBar, M, if_neg (lt_irrefl _)]
    exact ⟨le_self_add, (hy0_le i).trans hlo⟩
  have hy0_r2 (i : Fin (n + 1)) : R 2 c0 (y0 i) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai M.ge).2
      ⟨hy0_bar i, dvd_add hN.2.1 (kap.symm ▸ dvd_mul_right _ _)⟩
  have hhi : lhVal a ≤ top := by
    by_contra! hlt
    let Z : Finset O := insert c0 (Finset.univ.image y0)
    have hZ : ∀ z ∈ Z, z < lhVal a := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · have h1 : c0 < top := by
          change c0 < a * ξ + a * m
          rw [hc0]
          exact lt_add_of_pos_right _ (mul_pos ap mp)
        exact h1.trans hlt
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz'
        exact (hy0_le i).trans_lt hlt
    obtain ⟨f, hf, hfb, _⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 hZ
    have hM (i : Fin (n + 1)) : y0 i ∈ Z :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hC : c0 ∈ Z := Finset.mem_insert_self _ _
    have h0' : c0 < y0 ⟨0, Nat.succ_pos _⟩ := by
      simpa only [y0, Fin.val_mk, zero_add, Nat.cast_one, mul_one] using lt_add_of_pos_right c0 ap
    have hinc' (i : Fin n) : y0 ⟨i.val, by omega⟩ < y0 ⟨i.val + 1, by omega⟩ := by
      apply (add_lt_add_iff_left c0).2
      apply (Ordinal.isNormal_mul_right ap).strictMono
      exact_mod_cast (show i.val + 1 < (i.val + 1) + 1 by omega)
    have Fk := forkPos_of_vec (fun i => f (y0 i)) (hf.1 _ hC _ (hM _) h0')
      (fun i => hf.1 _ (hM _) _ (hM _) (hinc' i))
      (fun i => hf.2.2 _ hC _ (hM _) (hy0_r2 i))
    have low := fork_sharp_source_le hR Fk
    have Hle : a ≤ f c0 := (Ordinal.le_mul_left _ (opow_pos _ omega0_pos)).trans
      (by simpa only [a, forkBase, Nat.cast_succ] using low)
    exact (kap ▸ hfb c0 hC).not_ge Hle
  have hwall : lhVal a = top := le_antisymm hhi hlo
  have hlh2 : lh2 R (nuVal R a (muVal R a)) = top := by
    have htop_le : top ≤ lh2 R (nuVal R a (muVal R a)) := by
      rw [M, ← hy0_last]
      exact (isLhK_two_lh2_of_mem_compI hR aA hN.1).2 (y0 (Fin.last n)) (hy0_r2 (Fin.last n))
    have hle_wall : lh2 R (nuVal R a (muVal R a)) ≤ lhVal a :=
      (nuVal_le_lh2_le_lhVal hR a1 aA ai le_rfl).2.1
    exact le_antisymm (hle_wall.trans_eq hwall) htop_le
  exact ⟨hwall, hlh2⟩

/-- Exact native terminal wall and `lh2` at `a = limitForkBase = φ(ω, 0)`:
`lhVal a = p3Roof = a * ω^ω + a * ω + 1 = p3Value`, while
`lh2 R (nuVal R a (muVal R a)) = p3Middle = a * ω^ω + a * ω` (strictly below `lhVal a` by `1`). -/
theorem limit_veblen_zero_native_wall_exact {R : Rows} (hR : presents (· ≤ 2) false R) :
    lhVal limitForkBase = p3Roof ∧
    lhVal limitForkBase = p3Value ∧
    lh2 R (nuVal R limitForkBase (muVal R limitForkBase)) = p3Middle ∧
    lh2 R (nuVal R limitForkBase (muVal R limitForkBase)) + 1 = lhVal limitForkBase := by
  let a := limitForkBase
  have aΓ : a < Γ₀ := limitForkBase_lt_gamma
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : (ω : O) ^ a = a := veblen_zero_isEps omega0_pos
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have kap : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le E).1
  have M : muVal R a = (ω : O) ^ ω := native_mu_at_omega_veblen hR
  have small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have hmid_le : p3Middle ≤ lhVal a := by
    have W := (terminal_wall_power_bounds hR aA E omega0_pos M.symm small).1
    simpa only [powerTail, kap, p3Middle, p3Start, mul_add, add_zero] using W
  obtain ⟨ab, bc, r2, r1⟩ := p3_literal_edges hR
  have ha_le_mid : kappaVal R a ≤ p3Middle := by
    rw [kap]
    exact (Ordinal.le_mul_left a (opow_pos ω omega0_pos)).trans le_self_add
  have hroof_le : p3Roof ≤ lhVal a := by
    have h1 : R 1 (kappaVal R a) p3Middle :=
      (laws hR).between (kappaVal_spec hR aA).2.1.1 ha_le_mid hmid_le
    exact (kappaVal_spec hR aA).2.1.2 ((laws hR).trans h1 r1)
  have hwall_le : lhVal a ≤ p3Roof := by
    by_contra! hlt
    let Z : Finset O := {p3Start, p3Middle, p3Roof}
    have hZ : ∀ z ∈ Z, z < lhVal a := by
      intro z hz
      rcases (by simpa [Z] using hz : z = p3Start ∨ z = p3Middle ∨ z = p3Roof) with rfl | rfl | rfl
      · exact ab.trans (bc.trans hlt)
      · exact bc.trans hlt
      · exact hlt
    obtain ⟨f, hf, hfb, _⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 hZ
    have hS : p3Start ∈ Z := by simp [Z]
    have hM : p3Middle ∈ Z := by simp [Z]
    have hR' : p3Roof ∈ Z := by simp [Z]
    have sharp := p3_sharp_source_le hR (hf.1 _ hS _ hM ab) (hf.1 _ hM _ hR' bc)
      (hf.2.2 _ hS _ hM r2) (hf.2.1 _ hM _ hR' r1)
    have low : a ≤ f p3Start := (Ordinal.le_mul_left _ (opow_pos _ omega0_pos)).trans sharp
    exact (kap ▸ hfb p3Start hS).not_ge low
  have hwall : lhVal a = p3Roof := le_antisymm hwall_le hroof_le
  have hnu : nuVal R a (muVal R a) = p3Start := by
    rw [M]
    have N := nuVal_power_exact_of_small hR aA E small omega0_pos M.ge
    rw [kap] at N
    exact N
  have hN := nuVal_mem_nuSet hR a1 aA ai (le_rfl : muVal R a ≤ muVal R a)
  have hlh2_ge : p3Middle ≤ lh2 R (nuVal R a (muVal R a)) := by
    have h2 : R 2 (nuVal R a (muVal R a)) p3Middle := hnu.symm ▸ r2
    exact (isLhK_two_lh2_of_mem_compI hR aA hN.1).2 p3Middle h2
  have hlh2_le : lh2 R (nuVal R a (muVal R a)) ≤ p3Middle := by
    have hle_roof : lh2 R (nuVal R a (muVal R a)) ≤ p3Middle + 1 :=
      (nuVal_le_lh2_le_lhVal hR a1 aA ai le_rfl).2.1.trans_eq hwall
    rcases hle_roof.eq_or_lt with heq | hlt
    · exfalso
      have h2 : R 2 (nuVal R a (muVal R a)) (p3Middle + 1) :=
        heq ▸ (isLhK_two_lh2_of_mem_compI hR aA hN.1).1
      have hdvd : kappaVal R a ∣ p3Middle + 1 :=
        ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai le_rfl).1 h2).2
      rw [kap] at hdvd
      have hdvd_mid : a ∣ p3Middle := by
        change a ∣ a * (ω : O) ^ ω + a * ω
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
      obtain ⟨q1, hq1⟩ := hdvd
      obtain ⟨q2, hq2⟩ := hdvd_mid
      have hq : q2 < q1 := by
        by_contra! hge
        have : p3Middle + 1 ≤ p3Middle := hq1 ▸ hq2 ▸ mul_le_mul_right hge a
        exact (lt_add_one p3Middle).not_ge this
      have h1 : a * (q2 + 1) ≤ a * q1 := mul_le_mul_right (Order.add_one_le_of_lt hq) a
      rw [mul_add_one, ← hq2, ← hq1] at h1
      exact a1.not_ge ((add_le_add_iff_left p3Middle).1 h1)
    · exact Order.lt_add_one_iff.1 hlt
  have hlh2 : lh2 R (nuVal R a (muVal R a)) = p3Middle := le_antisymm hlh2_le hlh2_ge
  exact ⟨hwall, hwall.trans (exact_native_p3_value hR).symm, hlh2, by rw [hlh2, hwall]; rfl⟩

/-! ### Section 4: Full 4-Way Native / Repaired-Wilken Agreement -/

/-- **Full 4-way native / repaired-Wilken agreement at all finite Veblen zero anchors
`a = φ(n+1, 0)` (`n : ℕ`)**: `κ`, `μ`, full `ν`, terminal wall `lhVal a = (trackingPair [] a).total`,
and `lh2 R (nuVal R a (muVal R a)) = lhVal a`. -/
theorem finite_veblen_zero_full_repaired_comparison {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let a := forkBase n
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a = (trackingPair [] a).total ∧
    lh2 R (nuVal R a (muVal R a)) = lhVal a := by
  let a := forkBase n
  let m : O := ((n + 1 : ℕ) : O)
  have mp : (0 : O) < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
  have mΓ : m < Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have aΓ : a < Γ₀ := forkBase_lt_gamma n
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : IsEps a := veblen_zero_isEps mp
  have H : a ≤ towerID 1 := aΓ.le.trans gamma0_le_towerID_one
  have I : a < infOp 1 := eps_first_sector_bho_inf H
  have K : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le E).1
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have M : muVal R a = muBase 1 a := pure_mu_bridge_at_finite_veblen hR n
  have N : ∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    native_repaired_nu_entire_common_domain hR aA E H K ξ hξ (hξ.trans_eq M)
  obtain ⟨hwall, hlh2⟩ := finite_veblen_zero_native_wall_exact hR n
  have hmu_eq : muBase 1 a = (ω : O) ^ m := wilken_mu_at_veblen_zero mp mΓ
  have hmu_gt1 : (1 : O) < muBase 1 a := by
    rw [hmu_eq]
    exact (opow_zero (ω : O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 mp)
  have small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have hnu_top : fixedOps.nu [a] (muBase 1 a) = a * (ω : O) ^ m := by
    rw [← M, ← N (muVal R a) le_rfl, native_mu_at_finite_veblen hR n]
    have hv := nuVal_power_exact_of_small hR aA E small mp (native_mu_at_finite_veblen hR n).ge
    rw [K] at hv
    exact hv
  have hlam_tot : (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total = a * m := by
    rw [finite_veblen_zero_repaired_lambda_pair n]
    simp only [Pair.total, add_zero]
    rfl
  have htot : (trackingPair [] a).total = a * (ω : O) ^ m + a * m := by
    rw [global_epsilon_wall_formula E I hmu_gt1, KF, hnu_top, hlam_tot, ← add_assoc]
    have hP : IsPrincipal (· + ·) (a * (ω : O) ^ m) := by
      have : a * (ω : O) ^ m = (ω : O) ^ (a + m) := by rw [opow_add, E]
      rw [this]; exact isPrincipal_add_omega0_opow _
    have hlt : a < a * (ω : O) ^ m :=
      (mul_one a).symm.trans_lt (mul_lt_mul_of_pos_left (hmu_eq ▸ hmu_gt1) (one_lt_of_eps E).pos)
    rw [hP.add_eq_right hlt]
  exact ⟨K.trans KF.symm, M, N, hwall.trans htot.symm, hlh2.trans hwall.symm⟩

/-- **Full 4-way native / repaired-Wilken agreement at the first limit Veblen anchor
`a = limitForkBase = φ(ω, 0)`**: `κ`, `μ`, full `ν`, terminal wall
`lhVal a = (trackingPair [] a).total = p3Value`, and `lh2 R (nuVal R a (muVal R a)) = p3Middle`
with `lh2 + 1 = lhVal`. -/
theorem limit_veblen_zero_full_repaired_comparison {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    let a := limitForkBase
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a = (trackingPair [] a).total ∧
    lhVal a = p3Value ∧
    lh2 R (nuVal R a (muVal R a)) = p3Middle ∧
    lh2 R (nuVal R a (muVal R a)) + 1 = lhVal a := by
  let a := limitForkBase
  have aΓ : a < Γ₀ := limitForkBase_lt_gamma
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : IsEps a := veblen_zero_isEps omega0_pos
  have H : a ≤ towerID 1 := aΓ.le.trans gamma0_le_towerID_one
  have I : a < infOp 1 := eps_first_sector_bho_inf H
  have K : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le E).1
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have M : muVal R a = muBase 1 a := pure_mu_bridge_at_omega_veblen hR
  have N : ∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    native_repaired_nu_entire_common_domain hR aA E H K ξ hξ (hξ.trans_eq M)
  obtain ⟨hwall, hp3, hlh2, hstep⟩ := limit_veblen_zero_native_wall_exact hR
  have hmu_eq : muBase 1 a = (ω : O) ^ ω := wilken_mu_at_veblen_zero omega0_pos omega0_lt_gamma0_local
  have hmu_gt1 : (1 : O) < muBase 1 a := by
    rw [hmu_eq]
    exact (opow_zero (ω : O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 omega0_pos)
  have small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have hnu_top : fixedOps.nu [a] (muBase 1 a) = a * (ω : O) ^ ω := by
    rw [← M, ← N (muVal R a) le_rfl, native_mu_at_omega_veblen hR]
    have hv := nuVal_power_exact_of_small hR aA E small omega0_pos (native_mu_at_omega_veblen hR).ge
    rw [K] at hv
    exact hv
  have hlam_tot : (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total = a * ω + 1 := by
    rw [limit_veblen_zero_repaired_lambda_pair]
  have htot : (trackingPair [] a).total = p3Roof := by
    rw [global_epsilon_wall_formula E I hmu_gt1, KF, hnu_top, hlam_tot, ← add_assoc]
    have hP : IsPrincipal (· + ·) (a * (ω : O) ^ ω) := by
      have : a * (ω : O) ^ ω = (ω : O) ^ (a + ω) := by rw [opow_add, E]
      rw [this]; exact isPrincipal_add_omega0_opow _
    have hlt : a < a * (ω : O) ^ ω :=
      (mul_one a).symm.trans_lt (mul_lt_mul_of_pos_left (hmu_eq ▸ hmu_gt1) (one_lt_of_eps E).pos)
    rw [hP.add_eq_right hlt, ← add_assoc]
    rfl
  exact ⟨K.trans KF.symm, M, N, hwall.trans htot.symm, hp3, hlh2, hstep⟩

end

#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls.veblen_zero_lambda_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls.finite_veblen_zero_repaired_lambda_pair
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls.limit_veblen_zero_repaired_lambda_pair
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls.finite_veblen_zero_native_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls.limit_veblen_zero_native_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls.finite_veblen_zero_full_repaired_comparison
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls.limit_veblen_zero_full_repaired_comparison

end LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls
