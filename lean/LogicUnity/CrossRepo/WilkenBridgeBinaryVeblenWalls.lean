import LogicUnity.CrossRepo.DotWilkenBridgeVeblenAnchors
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall
import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu
import LogicUnity.CrossRepo.DotWilkenBridgePairedGammaFull
import LogicUnity.CrossRepo.Wilken2021W211KappaPrincipalRays

namespace LogicUnity.CrossRepo.WilkenBridgeBinaryVeblenWalls
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnKappaIndex (laws)
open RnSigmaRefutation (p3Value p3Value_le RealizesP3)
open RnSharpWilkenLandmarks (forkPos_of_vec fork_sharp_source_le)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor singletonScope)
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_one repaired_singleton_base)
open DotWilkenBridgeFiniteVeblenUpper (forkBase)
open DotWilkenBridgeLimitVeblenUpper (limitForkBase)
open DotWilkenBridgeExactP3 (native_mu_at_finite_veblen native_mu_at_omega_veblen
  p3Start p3Middle p3Roof p3_literal_edges exact_native_p3_value)
open DotWilkenBridgeVeblenAnchors (wilken_mu_at_veblen_zero
  pure_mu_bridge_at_finite_veblen pure_mu_bridge_at_omega_veblen)
open DotWilkenBridgePowerStarts DotWilkenBridgePowerTerminal
open DotWilkenBridgeNativeCellFold DotWilkenBridgeNativePairFold DotWilkenBridgeBlockFold
open DotWilkenBridgeVeblenLower DotWilkenBridgeVeblenCofinality
open DotWilkenBridgeBHOArithmeticDonors (donor donor_lt_BHO)
open HeightThetaGammaZero (gamma0_lt_stdΩ_one theta_std_two_one_Omega1
  theta_std_two_zero_veblen veblenShift_zero veblen_lt_gamma0_of_lt
  isSuccLimit_gamma0_local bigTheta_std_two_two_zero_eq_gamma0
  bigTheta_std_two_two_zero_lt_oneInf lt_veblen_zero_of_lt_gamma0 omega0_lt_gamma0_local)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open Wilken2021W22Witness (theta0_argD)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W211KappaPrincipalRays (public_same_principal_band_sum)

noncomputable section
set_option maxHeartbeats 2000000

private theorem gamma0_lt_towerID_one : (Γ₀ : O) < towerID 1 :=
  DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸ donor_lt_BHO 2

private theorem forkBase_lt_gamma0 (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt

private theorem forkBase_isEps (n : ℕ) : IsEps (forkBase n) :=
  (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos n) 0)

private theorem limitForkBase_lt_gamma0 : limitForkBase < Γ₀ :=
  veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local.bot_lt

private theorem limitForkBase_isEps : IsEps limitForkBase :=
  (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt omega0_pos 0)

/-! ### 1. Exact `lambdaOp` at all binary Veblen zero landmarks below `Γ₀` -/

/-- Exact Wilken `lambdaOp` at every positive binary Veblen zero landmark `φ(γ, 0)` below `Γ₀`. -/
theorem wilken_lambda_at_veblen_zero {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀) :
    lambdaOp stdΩ (baseΩ (veblen γ 0)) (veblen γ 0) = veblen γ 0 * γ := by
  let e := veblen γ 0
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
  have eval : thetaLim stdΩ 0 D = e := by
    rw [thetaLim_eq L (by decide) d2, ← add_zero D]
    change theta stdΩ 2 0 (stdΩ 1 * γ + 0) = _
    rw [theta_std_two_zero_veblen _ gΓ _ Lpos, veblenShift_zero]
  have ep : IsEps e := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp 0)
  have cut : e < oneInf stdΩ :=
    (veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt).trans
      (bigTheta_std_two_two_zero_eq_gamma0 ▸ bigTheta_std_two_two_zero_lt_oneInf)
  have eΩ : e < stdΩ 1 := cut.trans (oneInf_lt L)
  have hT0 : IsTheta0 stdΩ e :=
    ⟨(TLim_zero_iff_lt_oneInf L eΩ).2 cut, (epsP₁₉ ep).1, (one_lt_of_eps ep).le, eΩ⟩
  have harg0 : arg0 stdΩ e = D := by
    rw [← eval, arg0_thetaLim L dom]
  have hargD : argD stdΩ e = D := by
    rw [← eval]
    have T := theta0_argD L (s := 0) (d := D)
      (by simpa only [add_zero] using dom) (dvd_mul_right _ _) Lpos
    simpa only [add_zero] using T
  have hnz : argD stdΩ e ≠ 0 := by
    rw [hargD]
    exact (mul_pos Lpos gp).ne'
  have hzarg : arg0 stdΩ e % stdΩ 1 = 0 := by
    rw [harg0]
    exact (Ordinal.dvd_iff_mod_eq_zero).1 (dvd_mul_right _ _)
  have hz : zetaDeg stdΩ e = 0 := zetaDeg_eq_zero_iff.2 (.inr (.inl hzarg))
  let M := baseLadder (.inr ep)
  rw [(lemma_3_14a L M (baseΩ_zero e) hT0 hnz).2, hz, add_zero]
  have hmu : muOp stdΩ (baseΩ e) e = (ω : O) ^ γ := by
    simpa only [muBase, baseΩ_one] using wilken_mu_at_veblen_zero gp gΓ
  rw [hmu]
  have hlog : logend ((ω : O) ^ γ) = γ := mu_log_pow γ
  have hlow : limPart (logend ((ω : O) ^ γ)) < baseΩ e 0 := by
    rw [hlog, baseΩ_zero]
    exact (Ordinal.mul_div_le γ ω).trans_lt (lt_veblen_zero_of_lt_gamma0 gΓ)
  rw [rhoOp_of_chi_zero (chi_of_lt hlow), baseΩ_zero, hlog]

theorem finite_veblen_lambda_exact (n : ℕ) :
    lambdaOp stdΩ (baseΩ (forkBase n)) (forkBase n) = forkBase n * ((n + 1 : ℕ) : O) :=
  wilken_lambda_at_veblen_zero (by exact_mod_cast Nat.succ_pos n)
    ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)

theorem omega_veblen_lambda_exact :
    lambdaOp stdΩ (baseΩ limitForkBase) limitForkBase = limitForkBase * ω :=
  wilken_lambda_at_veblen_zero omega0_pos omega0_lt_gamma0_local

/-! ### 2. Repaired Wilken `trackingPair` on `lambdaOp` -/

private theorem same_scope_base_pair {a : O} (A : IsEps a) (H : a ≤ towerID 1) :
    trackingPair [a] a = (a, 0) := by
  let S := singletonScope a A (eps_first_sector_bho_inf H)
  let s : State primaryBlock := ⟨S.stack, a, S.legal, stack_base_cap S.legal, lt_infOp (.inr A)⟩
  have E := tracking_pair_from_state s (by change [a] ≠ []; simp)
  exact E.trans (repaired_singleton_base A H s rfl rfl)

theorem finite_veblen_repaired_lambda_pair (n : ℕ) :
    let a := forkBase n
    trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * ((n + 1 : ℕ) : O), 0) := by
  let a := forkBase n
  let c := a * ((n + 1 : ℕ) : O)
  have E : IsEps a := forkBase_isEps n
  have H : a ≤ towerID 1 := ((forkBase_lt_gamma0 n).trans gamma0_lt_towerID_one).le
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  let S := singletonScope a E ai
  have hlam : lambdaOp stdΩ (baseΩ a) a = c := finite_veblen_lambda_exact n
  have C : S.stack.cap = c := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = c
    rw [primary_floor, baseΩ_one, hlam]
  have ap := (one_lt_of_eps E).pos
  have Pa : IsAddPrincipal a := epsP₁₉ E
  have cin : c < infOp a := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  have valOf {x : O} (hx : x ≤ c) : ValidKappa [a] x :=
    Or.inr ⟨S, by simp, Or.inl ⟨by change x ≤ S.stack.cap; rwa [C], hx.trans_lt cin⟩⟩
  have hray (r : ℕ) (hr : r ≤ n) :
      trackingPair [a] (a * ((r + 1 : ℕ) : O)) = (a * ((r + 1 : ℕ) : O), 0) := by
    induction r with
    | zero => simpa using same_scope_base_pair E H
    | succ r IH =>
      have hle : a * ((r + 1 + 1 : ℕ) : O) ≤ c :=
        mul_le_mul_right (by exact_mod_cast Nat.succ_le_succ hr) a
      have sum : a + a * ((r + 1 : ℕ) : O) = a * ((r + 1 + 1 : ℕ) : O) := by
        calc
          a + a * ((r + 1 : ℕ) : O) = a * (1 + ((r + 1 : ℕ) : O)) := by rw [mul_add, mul_one]
          _ = a * ((r + 1 + 1 : ℕ) : O) := by rw [← Nat.cast_one, ← Nat.cast_add]; congr 2; omega
      have F := public_same_principal_band_sum Pa (mul_pos ap (by exact_mod_cast Nat.succ_pos r))
        (sum.trans_lt ((isNormal_mul_right ap).strictMono (natCast_lt_omega0 _)))
        (valOf (sum.trans_le hle))
      rw [← sum, F, same_scope_base_pair E H, IH ((Nat.le_succ r).trans hr)]
      simp only [Pair.total, add_zero, sum]
  change trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * ((n + 1 : ℕ) : O), 0)
  rw [hlam]
  exact hray n le_rfl

theorem omega_veblen_repaired_lambda_pair :
    let a := limitForkBase
    trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * ω, 1) := by
  let a := limitForkBase
  let cap := a * ω
  have E : IsEps a := limitForkBase_isEps
  have H : a ≤ towerID 1 := (limitForkBase_lt_gamma0.trans gamma0_lt_towerID_one).le
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  let T := singletonScope a E ai
  have hlam : lambdaOp stdΩ (baseΩ a) a = cap := omega_veblen_lambda_exact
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
  have ap := (one_lt_of_eps E).pos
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

/-! ### 3. Exact native terminal walls at `forkBase n` and `limitForkBase` -/

theorem finite_veblen_native_wall_exact {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let a := forkBase n
    let top := a * (ω : O) ^ ((n + 1 : ℕ) : O) + a * ((n + 1 : ℕ) : O)
    lhVal a = top ∧ lh2 R (nuVal R a (muVal R a)) = top := by
  let a := forkBase n
  let m : O := ((n + 1 : ℕ) : O)
  let ξ : O := (ω : O) ^ m
  have aΓ : a < Γ₀ := forkBase_lt_gamma0 n
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : IsEps a := forkBase_isEps n
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have mp : (0 : O) < m := by
    change (0 : O) < ((n + 1 : ℕ) : O)
    exact_mod_cast Nat.succ_pos n
  have ma : m < a := (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self E)
  have K : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le E).1
  have M : muVal R a = ξ := native_mu_at_finite_veblen hR n
  have small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have nv : nuVal R a ξ = a * ξ :=
    (nuVal_power_exact_of_small hR aA E small mp M.ge).trans (congrArg (· * ξ) K)
  have hN := nuVal_mem_nuSet hR a1 aA ai M.ge
  let c := nuVal R a ξ
  let top := a * ξ + a * m
  -- Lower bound: top ≤ lhVal a via terminal_cap_floor + chart_adjunction
  have hlow : top ≤ lhVal a := by
    have H := terminal_cap_floor hR aA E ma M.symm
    unfold terminalCap at H
    have L := (chart_adjunction hR aA E hN.1.2).2 H
    change liftChart R a c (a * m) ≤ lhVal a at L
    rw [← add_zero (a * m), lift_mul_add ap, kappaVal_zero hR, add_zero, K] at L
    simpa only [top, c, nv] using L
  -- Fork witness y i = c + a * (i + 1) inside blockJBar R a ξ
  let y (i : Fin (n + 1)) : O := c + a * ((i.val + 1 : ℕ) : O)
  have ym (i : Fin (n + 1)) : y i ≤ top := by
    change c + a * ((i.val + 1 : ℕ) : O) ≤ a * ξ + a * m
    rw [show c = a * ξ from nv]
    apply add_le_add_right
    apply mul_le_mul_right
    change ((i.val + 1 : ℕ) : O) ≤ ((n + 1 : ℕ) : O)
    exact_mod_cast (show i.val + 1 ≤ n + 1 by omega)
  have BL (i : Fin (n + 1)) : y i ∈ blockJBar R a ξ := by
    rw [blockJBar, M, if_neg (lt_irrefl _)]
    exact ⟨le_self_add, (ym i).trans hlow⟩
  have h0 : c < y ⟨0, Nat.succ_pos _⟩ := by
    simpa only [y, Fin.val_mk, zero_add, Nat.cast_one, mul_one] using lt_add_of_pos_right c ap
  have inc (i : Fin n) : y ⟨i.val, by omega⟩ < y ⟨i.val + 1, by omega⟩ := by
    apply (add_lt_add_iff_left c).2
    apply (Ordinal.isNormal_mul_right ap).strictMono
    exact_mod_cast (show i.val + 1 < (i.val + 1) + 1 by omega)
  have rows (i : Fin (n + 1)) : R 2 c (y i) := by
    have hdvd : kappaVal R a ∣ a * ((i.val + 1 : ℕ) : O) := by
      rw [K]
      exact dvd_mul_right a _
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai M.ge).2 ⟨BL i, dvd_add hN.2.1 hdvd⟩
  -- Upper bound: lhVal a ≤ top via covering_lt_of_rowOne on {c, y 0, ..., y n}
  have hhigh : lhVal a ≤ top := by
    by_contra! strict
    let Z : Finset O := insert c (Finset.univ.image y)
    have bound (z : O) (hz : z ∈ Z) : z < lhVal a := by
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact (h0.trans_le (ym _)).trans strict
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz'
        exact (ym i).trans_lt strict
    obtain ⟨f, F, fb, _⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 bound
    have hMem (i : Fin (n + 1)) : y i ∈ Z :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hC : c ∈ Z := Finset.mem_insert_self _ _
    have Fk := forkPos_of_vec (fun i => f (y i)) (F.1 _ hC _ (hMem _) h0)
      (fun i => F.1 _ (hMem _) _ (hMem _) (inc i))
      (fun i => F.2.2 _ hC _ (hMem _) (rows i))
    have low := fork_sharp_source_le hR Fk
    have hle : a ≤ f c := (Ordinal.le_mul_left _ (opow_pos _ omega0_pos)).trans
      (by simpa only [a, forkBase, Nat.cast_succ] using low)
    exact (K ▸ fb c hC).not_ge hle
  have hlh : lhVal a = top := hhigh.antisymm hlow
  -- Exact lh2 at the terminal nu-point
  have hlast : y ⟨n, Nat.lt_succ_self n⟩ = top := by
    change c + a * ((n + 1 : ℕ) : O) = a * ξ + a * m
    rw [show c = a * ξ from nv]
  have hlh2 : lh2 R (nuVal R a (muVal R a)) = top := by
    have h1 : top ≤ lh2 R (nuVal R a (muVal R a)) := by
      rw [M]
      exact (isLhK_two_lh2_of_mem_compI hR aA hN.1).2 top (hlast ▸ rows ⟨n, Nat.lt_succ_self n⟩)
    have h2 : lh2 R (nuVal R a (muVal R a)) ≤ top :=
      (nuVal_le_lh2_le_lhVal hR a1 aA ai (ξ := muVal R a) le_rfl).2.1.trans hhigh
    exact h2.antisymm h1
  exact ⟨hlh, hlh2⟩

theorem omega_veblen_native_wall_exact {R : Rows} (hR : presents (· ≤ 2) false R) :
    lhVal limitForkBase = p3Roof ∧
    lhVal limitForkBase = p3Value ∧
    lh2 R (nuVal R limitForkBase (muVal R limitForkBase)) = p3Middle := by
  let a := limitForkBase
  let m : O := (ω : O) ^ ω
  have aΓ : a < Γ₀ := limitForkBase_lt_gamma0
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : IsEps a := limitForkBase_isEps
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have K : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le E).1
  have M : muVal R a = m := native_mu_at_omega_veblen hR
  have small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have nv : nuVal R a m = p3Start :=
    (nuVal_power_exact_of_small hR aA E small omega0_pos M.ge).trans (congrArg (· * m) K)
  have hN := nuVal_mem_nuSet hR a1 aA ai M.ge
  obtain ⟨ab, bc, r2, r1⟩ := p3_literal_edges hR
  -- Lower bound: p3Middle ≤ lhVal a, then p3Roof = p3Middle + 1 ≤ lhVal a
  have hmid_le : p3Middle ≤ lhVal a := by
    have W := (terminal_wall_power_bounds hR aA E omega0_pos M.symm small).1
    simpa only [DotWilkenBridgePowerTerminal.powerTail, p3Middle, p3Start, mul_add, add_zero, K] using W
  have hmid_lt : p3Middle < lhVal a := by
    apply hmid_le.lt_of_ne
    intro heq
    have hsp := (kappaVal_spec hR aA).2.1
    have hr : R 1 (kappaVal R a) p3Roof := (laws hR).trans hsp.1 (heq ▸ r1)
    have hle : p3Roof ≤ lhVal a := hsp.2 hr
    exact bc.not_ge (heq.symm ▸ hle)
  have hlow : p3Roof ≤ lhVal a := Order.add_one_le_of_lt hmid_lt
  -- Upper bound: lhVal a ≤ p3Roof via covering reflection of {p3Start, p3Middle, p3Roof}
  have hhigh : lhVal a ≤ p3Roof := by
    by_contra! strict
    let Z : Finset O := {p3Start, p3Middle, p3Roof}
    have bound (z : O) (hz : z ∈ Z) : z < lhVal a := by
      simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (ab.trans bc).trans strict
      · exact bc.trans strict
      · exact strict
    obtain ⟨f, F, fb, _⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 bound
    have hS : p3Start ∈ Z := by simp [Z]
    have hM : p3Middle ∈ Z := by simp [Z]
    have hRf : p3Roof ∈ Z := by simp [Z]
    let g : Fin 3 → O := ![f p3Start, f p3Middle, f p3Roof]
    have hReal : RealizesP3 R g := by
      refine ⟨?_, F.2.2 _ hS _ hM r2, F.2.1 _ hM _ hRf r1⟩
      intro i j ij
      fin_cases i <;> fin_cases j <;> try contradiction
      · exact F.1 _ hS _ hM ab
      · exact F.1 _ hS _ hRf (ab.trans bc)
      · exact F.1 _ hM _ hRf bc
    have hval : p3Value ≤ f p3Roof := p3Value_le hR hReal
    rw [exact_native_p3_value hR] at hval
    have ha_le : a ≤ p3Roof :=
      (Ordinal.le_mul_left a (opow_pos ω omega0_pos)).trans (ab.trans bc).le
    exact (K ▸ fb p3Roof hRf).not_ge (ha_le.trans hval)
  have hlh : lhVal a = p3Roof := hhigh.antisymm hlow
  -- Exact lh2 at the terminal nu-point: p3Middle (strictly below p3Roof since a ∤ p3Roof)
  have hlh2_ge : p3Middle ≤ lh2 R (nuVal R a (muVal R a)) := by
    rw [M]
    exact (isLhK_two_lh2_of_mem_compI hR aA hN.1).2 p3Middle (nv.symm ▸ r2)
  have hlh2_le_roof : lh2 R (nuVal R a (muVal R a)) ≤ p3Roof :=
    (nuVal_le_lh2_le_lhVal hR a1 aA ai (ξ := muVal R a) le_rfl).2.1.trans hhigh
  have hlh2_lt : lh2 R (nuVal R a (muVal R a)) < p3Roof := by
    apply hlh2_le_roof.lt_of_ne
    intro heq
    have hr2 : R 2 (nuVal R a m) p3Roof := by
      rw [M] at heq
      rw [← heq]
      exact (isLhK_two_lh2_of_mem_compI hR aA hN.1).1
    have hdvd : a ∣ p3Roof := K ▸ ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai M.ge).1 hr2).2
    have hmod0 : p3Roof % a = 0 := (Ordinal.dvd_iff_mod_eq_zero).1 hdvd
    have hmod1 : p3Roof % a = 1 := by
      change (a * m + a * ω + 1) % a = 1
      rw [← mul_add, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt a1]
    exact one_ne_zero (hmod1.symm.trans hmod0)
  have hlh2 : lh2 R (nuVal R a (muVal R a)) = p3Middle :=
    (Order.le_of_lt_add_one hlh2_lt).antisymm hlh2_ge
  exact ⟨hlh, hlh.trans (exact_native_p3_value hR).symm, hlh2⟩

/-! ### 4. Full 4-way native / repaired-Wilken agreement -/

theorem finite_veblen_full_repaired_comparison {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let a := forkBase n
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a = (trackingPair [] a).total ∧
    lh2 R (nuVal R a (muVal R a)) = lhVal a := by
  let a := forkBase n
  let m : O := ((n + 1 : ℕ) : O)
  let ξ : O := (ω : O) ^ m
  have aΓ : a < Γ₀ := forkBase_lt_gamma0 n
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : IsEps a := forkBase_isEps n
  have H : a ≤ towerID 1 := (aΓ.trans gamma0_lt_towerID_one).le
  have I : a < infOp 1 := eps_first_sector_bho_inf H
  have mp : (0 : O) < m := by
    change (0 : O) < ((n + 1 : ℕ) : O)
    exact_mod_cast Nat.succ_pos n
  have K : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le E).1
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hM : muVal R a = muBase 1 a := pure_mu_bridge_at_finite_veblen hR n
  have hMval : muVal R a = ξ := native_mu_at_finite_veblen hR n
  have hN : ∀ b ≤ muVal R a, nuVal R a b = fixedOps.nu [a] b := fun b hb =>
    DotWilkenBridgeFullCommonNu.native_repaired_nu_entire_common_domain hR aA E H K b hb
      (hb.trans_eq hM)
  have small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have nv : nuVal R a (muVal R a) = a * ξ := by
    rw [hMval]
    exact (nuVal_power_exact_of_small hR aA E small mp hMval.ge).trans (congrArg (· * ξ) K)
  have h1ξ : (1 : O) < ξ := (opow_zero (ω : O)).symm ▸ (opow_lt_opow_iff_right one_lt_omega0).2 mp
  have h1M : (1 : O) < muBase 1 a := h1ξ.trans_eq (hMval.symm.trans hM)
  have AS : a + a * ξ = a * ξ := by
    calc
      a + a * ξ = a * (1 + ξ) := by rw [mul_add, mul_one]
      _ = a * ξ := by rw [(isPrincipal_add_omega0_opow m).add_eq_right h1ξ]
  obtain ⟨hW, hW2⟩ := finite_veblen_native_wall_exact hR n
  refine ⟨K.trans KF.symm, hM, hN, ?_, hW2.trans hW.symm⟩
  change lhVal a = (trackingPair [] a).total
  rw [DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E I h1M, KF, ← hM, ← hN _ le_rfl, nv,
    ← add_assoc, AS, finite_veblen_repaired_lambda_pair n]
  simpa only [Pair.total, add_zero] using hW

theorem omega_veblen_full_repaired_comparison {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    let a := limitForkBase
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a = (trackingPair [] a).total ∧
    lh2 R (nuVal R a (muVal R a)) = p3Middle := by
  let a := limitForkBase
  let m : O := (ω : O) ^ ω
  have aΓ : a < Γ₀ := limitForkBase_lt_gamma0
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : IsEps a := limitForkBase_isEps
  have H : a ≤ towerID 1 := (aΓ.trans gamma0_lt_towerID_one).le
  have I : a < infOp 1 := eps_first_sector_bho_inf H
  have K : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le E).1
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hM : muVal R a = muBase 1 a := pure_mu_bridge_at_omega_veblen hR
  have hMval : muVal R a = m := native_mu_at_omega_veblen hR
  have hN : ∀ b ≤ muVal R a, nuVal R a b = fixedOps.nu [a] b := fun b hb =>
    DotWilkenBridgeFullCommonNu.native_repaired_nu_entire_common_domain hR aA E H K b hb
      (hb.trans_eq hM)
  have small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have nv : nuVal R a (muVal R a) = a * m := by
    rw [hMval]
    exact (nuVal_power_exact_of_small hR aA E small omega0_pos hMval.ge).trans (congrArg (· * m) K)
  have h1m : (1 : O) < m :=
    (opow_zero (ω : O)).symm ▸ (opow_lt_opow_iff_right one_lt_omega0).2 omega0_pos
  have h1M : (1 : O) < muBase 1 a := h1m.trans_eq (hMval.symm.trans hM)
  have AS : a + a * m = a * m := by
    calc
      a + a * m = a * (1 + m) := by rw [mul_add, mul_one]
      _ = a * m := by rw [(isPrincipal_add_omega0_opow ω).add_eq_right h1m]
  obtain ⟨hW, _, hW2⟩ := omega_veblen_native_wall_exact hR
  refine ⟨K.trans KF.symm, hM, hN, ?_, hW2⟩
  change lhVal a = (trackingPair [] a).total
  rw [DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E I h1M, KF, ← hM, ← hN _ le_rfl, nv,
    ← add_assoc, AS, omega_veblen_repaired_lambda_pair]
  simpa only [Pair.total, p3Roof, p3Middle, p3Start, add_assoc] using hW

#print axioms wilken_lambda_at_veblen_zero
#print axioms finite_veblen_lambda_exact
#print axioms omega_veblen_lambda_exact
#print axioms finite_veblen_repaired_lambda_pair
#print axioms omega_veblen_repaired_lambda_pair
#print axioms finite_veblen_native_wall_exact
#print axioms omega_veblen_native_wall_exact
#print axioms finite_veblen_full_repaired_comparison
#print axioms omega_veblen_full_repaired_comparison
end
end LogicUnity.CrossRepo.WilkenBridgeBinaryVeblenWalls
