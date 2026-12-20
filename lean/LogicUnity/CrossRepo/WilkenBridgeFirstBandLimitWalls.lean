import LogicUnity.CrossRepo.DotWilkenBridgeWilkenFirstBand
import LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails
import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall
import LogicUnity.CrossRepo.DotWilkenBridgePairedGammaFull
import LogicUnity.CrossRepo.RnSigmaExactUnconditional
import LogicUnity.CrossRepo.RnNuExact
import LogicUnity.CrossRepo.Wilken2021W72FirstBandLambda
import LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
import LogicUnity.CrossRepo.Wilken2021W102IntrinsicCountableAdditiveCut
import LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure
import LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection

/-!
# First-band `zetaDeg`/`lambdaOp`/repaired-wall reduction and full 4-way agreement at `ε_(ω^(k+1))` and `σ = ε_(ω^ω)`

This module establishes:
1. Across the **entire** first Veblen band `η < unit = φ(2, 0)`:
   - Exact Wilken collapsing arguments `argD stdΩ (ε_ η) = stdΩ 1` and `argE stdΩ (ε_ η) = η`,
   - Exact `zetaDeg stdΩ (ε_ η) = logend η`,
   - Exact `lambdaOp stdΩ (baseΩ (ε_ η)) (ε_ η) = ε_ η + logend η`,
   - Exact repaired-Wilken wall reduction
     `(trackingPair [] (ε_ η)).total = ε_ η * (ω + 1) + (trackingPair [] (logend η)).total`,
   - Exact native `lh2 R (nuVal R (ε_ η) (muVal R (ε_ η))) = ε_ η * (ω + 1)`.
2. Explicit repaired-tracking tail evaluations `(trackingPair [] (n : O)).total = n` (`n : ℕ`) and
   `(trackingPair [] ω).total = ω + 1`.
3. Full 4-way native / repaired-Wilken agreement (`κ`, `μ`, full `ν`, nontrivial-tail terminal wall
   `lhVal a = (trackingPair [] a).total`, and `lh2`) at:
   - Every sibling landmark root `a = ε_(ω^(k+1))` (`k : ℕ`), where `lhVal a = B(k+1) = a·(ω+1) + (k+1)`,
   - The sibling supremum `σ = ε_(ω^ω)`, where `lhVal σ = ν = V(S_ω) = σ·(ω+1) + ω + 1`.
4. `R1Calculator` (`by decide`) verification of the tail values `0, 1, 2, 3, ω` below `ε₀`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeFirstBandLimitWalls
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnKappaIndex (IsLh laws)
open RnQ2DirectUpper (unit unit_epsilon_fixed)
open DotWilkenBridgeFirstVeblenBand (native_mu_eq_omega_below_phi_two)
open DotWilkenBridgeWilkenFirstBand (unit_lt_wilken_cut theta_first_veblen_band
  wilken_mu_eq_omega_below_phi_two pure_mu_bridge_below_phi_two)
open DotWilkenBridgeFirstBandTails (first_veblen_lt_gamma first_veblen_lt_answer
  kappa_fixed_below_first_veblen)
open DotWilkenBridgeOmegaTerminal (native_nu_omega_exact terminal_wall_omega_bounds
  native_pair_at_mu_omega)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor singletonScope)
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base)
open DotWilkenBridgeBHOArithmeticDonors (donor donor_lt_BHO)
open Wilken2021W22Witness (theta0_argD)
open Wilken2021W43CanonicalLambda (lambda_in_segment epsilon_delta_ne_zero)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W84CorrectedGlobalKappaDepth (rootState blockOf paperGlobalPrincipal)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W99UniformFiniteKappaTail (global_nat fixed_nat)
open Wilken2021W102IntrinsicCountableAdditiveCut (intrinsic_additive_cut)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)
open Wilken2021W197PublicScopeProjection (virtual_state_is_global)

noncomputable section
set_option maxHeartbeats 2000000

private theorem gamma0_lt_towerID_one : (Γ₀ : O) < towerID 1 :=
  DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸ donor_lt_BHO 2

private theorem unit_lt_towerID_one : unit < towerID 1 :=
  first_veblen_lt_gamma.trans gamma0_lt_towerID_one

private theorem eps_lt_unit {η : O} (small : η < unit) : ε_ η < unit :=
  ((veblen_right_strictMono 1) small).trans_eq unit_epsilon_fixed

private theorem zero_lt_unit : (0 : O) < unit :=
  (epsilon_pos 0).trans_le
    (((veblen_right_strictMono 1).monotone zero_le).trans_eq unit_epsilon_fixed)

private theorem eps0_lt_unit : ε₀ < unit :=
  ((veblen_right_strictMono 1) zero_lt_unit).trans_eq unit_epsilon_fixed

private theorem omegaPowOmega_lt_unit : (ω : O) ^ ω < unit :=
  (((opow_lt_opow_iff_right one_lt_omega0).2 (omega0_lt_epsilon 0)).trans_eq
    (omega0_opow_epsilon 0)).trans eps0_lt_unit

private theorem omegaPowNat_lt_unit (n : ℕ) : (ω : O) ^ (n : O) < unit :=
  ((opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_omega0 n)).trans omegaPowOmega_lt_unit

private theorem band_dom_local {η : O} (small : η < unit) :
    stdΩ 1 + η < thetaLimSup stdΩ 1 := by
  have ηΩ : η < stdΩ 1 := small.trans (unit_lt_wilken_cut.trans (oneInf_lt stdLadder))
  have hω1 : TLim stdΩ 1 (stdΩ 1) := by
    rw [← thetaLim_zero stdLadder 1]
    exact .high le_rfl (stdLadder.pos 3) (.lowΩ (stdLadder.pos 1))
  exact dom_add stdLadder hω1 ηΩ
    (stdLadder.principal 2 (stdLadder.lt_succ 1) (ηΩ.trans (stdLadder.lt_succ 1)))

/-! ### 1. Exact `argD`, `argE`, `zetaDeg`, and `lambdaOp` on the entire first Veblen band -/

/-- Exact Wilken collapsing argument decomposition for every `ε_ η` below `φ(2, 0)`. -/
theorem first_band_arg_data {η : O} (small : η < unit) :
    thetaLim stdΩ 0 (stdΩ 1 + η) = ε_ η ∧
    argD stdΩ (ε_ η) = stdΩ 1 ∧
    argE stdΩ (ε_ η) = η := by
  have S : thetaLim stdΩ 0 (stdΩ 1 + η) = ε_ η := theta_first_veblen_band η small
  have dom : stdΩ 1 + η < thetaLimSup stdΩ 1 := band_dom_local small
  have ηΩ : η < stdΩ 1 := small.trans (unit_lt_wilken_cut.trans (oneInf_lt stdLadder))
  refine ⟨S, ?_, ?_⟩
  · rw [← S]
    exact theta0_argD stdLadder dom (dvd_refl (stdΩ 1)) ηΩ
  · rw [← S, argE, arg0_thetaLim stdLadder dom]
    exact (lvl_split0 stdLadder (dvd_refl (stdΩ 1)) ηΩ).2

/-- Exact `zetaDeg` on the entire first Veblen band: `zetaDeg stdΩ (ε_ η) = logend η`
for every `η < φ(2, 0)`. -/
theorem first_band_zetaDeg {η : O} (small : η < unit) :
    zetaDeg stdΩ (ε_ η) = logend η := by
  obtain ⟨_, hD, hE⟩ := first_band_arg_data small
  change (if IsSupPt stdΩ (argD stdΩ (ε_ η)) (argE stdΩ (ε_ η)) then 0 else
    logend (argE stdΩ (ε_ η))) = logend η
  rw [hD, hE]
  by_cases Z : η = 0
  · rw [Z]
    have S : IsSupPt stdΩ (stdΩ 1) 0 := fun _ H => False.elim (not_lt_zero H)
    rw [if_pos S]
    exact ((Wilken2021W72FirstBandLambda.logend_zero_iff_zero_or_succ 0).2 (.inl rfl)).symm
  have NS : ¬ IsSupPt stdΩ (stdΩ 1) η := by
    intro S
    have V (j : O) (J : j < η) : ε_ j ≤ η :=
      (theta_first_veblen_band j (J.trans small)).symm.trans_le (S j J)
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with h | ⟨j, rfl⟩ | H
    · exact Z h
    · have hj : j < unit := (Order.lt_succ j).trans small
      have hlt : j < ε_ j := EffectiveSelfIndexedEpsilon.strict_epsilon_below_top hj
      have hlim : IsSuccLimit (ε_ j) := isSuccLimit_of_eps (omega0_opow_epsilon j)
      have hsucc : Order.succ j < ε_ j := by
        rw [Order.succ_eq_add_one]
        exact hlim.add_one_lt hlt
      exact hsucc.not_ge (V j (Order.lt_succ j))
    · have hlt : η < ε_ η := EffectiveSelfIndexedEpsilon.strict_epsilon_below_top small
      apply hlt.not_ge
      change veblen 1 η ≤ η
      rw [(isNormal_veblen 1).apply_of_isSuccLimit H]
      exact Ordinal.iSup_le fun j => V j.val j.property
  exact if_neg NS

/-- Exact `lambdaOp` on the entire first Veblen band:
`lambdaOp stdΩ (baseΩ (ε_ η)) (ε_ η) = ε_ η + logend η` for every `η < φ(2, 0)`. -/
theorem first_band_lambdaOp {η : O} (small : η < unit) :
    lambdaOp stdΩ (baseΩ (ε_ η)) (ε_ η) = ε_ η + logend η := by
  let a : O := ε_ η
  have aU : a < unit := eps_lt_unit small
  have E : IsEps a := omega0_opow_epsilon η
  have a1 : (1 : O) < a := one_lt_of_eps E
  have acut : a < oneInf stdΩ := aU.trans unit_lt_wilken_cut
  have ai : a < infOp 1 := by rwa [infOp_one]
  have θ0 := evalTheta (.inl rfl : IsE1 (1 : O)) (epsP₁₉ E) a1.le ai
  have θ : IsTheta0 stdΩ a := by simpa only [baseΩ_one] using θ0
  have nz := epsilon_delta_ne_zero (.inl rfl : IsE1 (1 : O)) E a1 θ0
  rw [baseΩ_one] at nz
  let L := stdLadder
  let M := baseLadder (.inr E)
  rw [(lemma_3_14a L M (baseΩ_zero a) θ nz).2, first_band_zetaDeg small]
  have hmu : muOp stdΩ (baseΩ a) a = ω := by
    simpa only [muBase, baseΩ_one] using wilken_mu_eq_omega_below_phi_two aU E
  rw [hmu]
  have hlog : logend (ω : O) = 1 := by
    simpa only [opow_one] using (mu_log_pow (1 : O))
  have hlow : limPart (logend (ω : O)) < baseΩ a 0 := by
    rw [hlog, baseΩ_zero]
    exact (Ordinal.mul_div_le (1 : O) ω).trans_lt a1
  rw [rhoOp_of_chi_zero (chi_of_lt hlow), baseΩ_zero, hlog, mul_one]

/-! ### 2. Exact repaired-Wilken wall reduction across the first Veblen band -/

private theorem erased_tail_evaluates_globally {a : O} (H : a ≤ towerID 1)
    (s : State primaryBlock) (S : s.stack = .push .unit a) (X : s.x < a) :
    localCountableFix s = trackingPair [] s.x := by
  have floor := primary_floor
  have I := X.trans (eps_first_sector_bho_inf H)
  let u : State primaryBlock := ⟨.unit, s.x, trivial,
    by change s.x ≤ infOp primaryBlock.floor; rw [floor]; exact I.le,
    by change s.x < infOp primaryBlock.floor; rw [floor]; exact I⟩
  have F := repaired_erase_above s.x s u a rfl rfl S X
  have ct : s.x < (ω₁ : O) := I.trans
    (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  rw [F, trackingPair, if_pos rfl, dif_pos ct]
  exact virtual_state_is_global u rfl ct

private theorem empty_tracking_zero_total : (trackingPair [] 0).total = 0 := by
  have C : (0 : O) < (ω₁ : O) := zero_le.trans_lt
    (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  rw [trackingPair, if_pos rfl, dif_pos C, globalFix.eq_def, dif_pos rfl]
  simp [Pair.total]

private theorem logend_lt_eps_first_band {η : O} (small : η < unit) :
    logend η < ε_ η :=
  (logend_le_self η).trans_lt (EffectiveSelfIndexedEpsilon.strict_epsilon_below_top small)

/-- Exact evaluation of the repaired-Wilken `trackingPair` on `lambdaOp` across the
entire first Veblen band `η < φ(2, 0)`. -/
theorem first_band_repaired_lambda_total {η : O} (small : η < unit) :
    (trackingPair [ε_ η] (lambdaOp stdΩ (baseΩ (ε_ η)) (ε_ η))).total =
      ε_ η + (trackingPair [] (logend η)).total := by
  let a : O := ε_ η
  let z : O := logend η
  have aU : a < unit := eps_lt_unit small
  have E : IsEps a := omega0_opow_epsilon η
  have H : a ≤ towerID 1 := (aU.trans unit_lt_towerID_one).le
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have ap : (0 : O) < a := (one_lt_of_eps E).pos
  have Z : z < a := logend_lt_eps_first_band small
  have hlam : lambdaOp stdΩ (baseΩ a) a = a + z := first_band_lambdaOp small
  let S := singletonScope a E ai
  have hcap : S.stack.cap = a + z := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = a + z
    rw [primary_floor, baseΩ_one, hlam]
  have hin : a + z < infOp a := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  let s : State primaryBlock := ⟨S.stack, a + z, S.legal,
    by change a + z ≤ S.stack.cap; rw [hcap],
    by change a + z < infOp S.stack.base; exact hin⟩
  have htp : trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = localCountableFix s := by
    rw [hlam]
    exact tracking_pair_from_state s (by change [a] ≠ []; simp)
  rw [htp]
  change (localCountableFix s).total = a + (trackingPair [] z).total
  by_cases j : z = 0
  · have V := repaired_singleton_base E H s rfl (by change a + z = a; rw [j, add_zero])
    rw [V, j, empty_tracking_zero_total, add_zero]
    simp [Pair.total]
  have J : a < s.x := by
    change a < a + z
    simpa only [add_zero] using (add_lt_add_iff_left a).2 (pos_iff_ne_zero.2 j)
  have nz : s.x ≠ 0 := (ap.trans J).ne'
  have notP : ¬ IsAddPrincipal s.x := fun p => (p.1 J (Z.trans J)).ne rfl
  have hlog : log ω s.x = a := by
    refine (log_eq_iff one_lt_omega0 nz a).2 ⟨E.le.trans le_self_add, ?_⟩
    rw [opow_add_one, E]
    have U : a + z < a * 2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 Z
    exact U.trans ((Ordinal.isNormal_mul_right ap).strictMono
      (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
  let C := chosenCut s nz notP
  have U := intrinsic_additive_cut s nz notP
  change C.g = ω ^ log ω s.x ∧ C.d = s.x - ω ^ log ω s.x at U
  rw [hlog, E] at U
  have hD : C.d = z := U.2.trans (Ordinal.add_sub_cancel a z)
  have hP := repaired_singleton_base E H (s.cut C.g C.gle) rfl U.1
  have hDlt : (s.cut C.d C.dle).x < a := by change C.d < a; rwa [hD]
  have hT := erased_tail_evaluates_globally H (s.cut C.d C.dle) rfl hDlt
  change localCountableFix (s.cut C.d C.dle) = trackingPair [] C.d at hT
  have hT' : localCountableFix (s.cut C.d C.dle) = trackingPair [] z :=
    hT.trans (congrArg (trackingPair []) hD)
  rw [localCountableFix, fixed_sum _ s nz notP]
  change Pair.total ((localCountableFix (s.cut C.g C.gle)).total +
    (localCountableFix (s.cut C.d C.dle)).1, (localCountableFix (s.cut C.d C.dle)).2) = _
  rw [hP, hT']
  simp only [Pair.total, add_zero, add_assoc]

/-- **First-band repaired-Wilken wall reduction**: for EVERY `η < φ(2, 0)`,
`(trackingPair [] (ε_ η)).total = ε_ η * (ω + 1) + (trackingPair [] (logend η)).total`. -/
theorem first_band_repaired_wall_reduction {η : O} (small : η < unit) :
    (trackingPair [] (ε_ η)).total =
      ε_ η * (ω + 1) + (trackingPair [] (logend η)).total := by
  let a : O := ε_ η
  have hR := RnWilken313.presents_rows
  have aU : a < unit := eps_lt_unit small
  have aA : a < A := aU.trans first_veblen_lt_answer
  have E : IsEps a := omega0_opow_epsilon η
  have H : a ≤ towerID 1 := (aU.trans unit_lt_towerID_one).le
  have I : a < infOp 1 := eps_first_sector_bho_inf H
  have K : kappaVal RnWilken313.rows a = a := kappa_fixed_below_first_veblen hR aU.le E
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hM : muVal RnWilken313.rows a = muBase 1 a := pure_mu_bridge_below_phi_two hR aU E
  have hMval : muVal RnWilken313.rows a = ω := native_mu_eq_omega_below_phi_two hR aU E
  have hM1 : (1 : O) < muBase 1 a := (hMval.symm.trans hM) ▸ one_lt_omega0
  have hnu : fixedOps.nu [a] (muBase 1 a) = a * ω := by
    rw [← hM]
    rw [← DotWilkenBridgeFullCommonNu.native_repaired_nu_entire_common_domain hR aA E H K
      (muVal RnWilken313.rows a) le_rfl hM.le]
    rw [hMval, native_nu_omega_exact hR aA E hMval, K]
  have hAS : a + a * ω = a * ω := by
    calc
      a + a * ω = a * (1 + ω) := by rw [mul_add, mul_one]
      _ = a * ω := by rw [Ordinal.one_add_omega0]
  rw [DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E I hM1, KF, hnu,
    first_band_repaired_lambda_total small, ← add_assoc, hAS, ← add_assoc, ← mul_add_one]

/-- Repaired-Wilken global tracking total on every finite ordinal `n : ℕ`. -/
theorem trackingPair_nat_total (n : ℕ) :
    (trackingPair [] (n : O)).total = (n : O) := by
  have hc : (n : O) < ω₁ := (natCast_lt_omega0 n).trans omega0_lt_omega_one
  rw [trackingPair, if_pos rfl, dif_pos hc, global_nat]
  simp [Pair.total]

/-- Repaired-Wilken global tracking total on `ω`: `(trackingPair [] ω).total = ω + 1`. -/
theorem trackingPair_omega_total :
    (trackingPair [] ω).total = ω + 1 := by
  have hωc : (ω : O) < ω₁ := omega0_lt_omega_one
  have hp : IsAddPrincipal (ω : O) :=
    ⟨by simpa only [opow_one] using (isPrincipal_add_omega0_opow (1 : O)), omega0_ne_zero⟩
  have hω_lt_up1 : (ω : O) < upsilon 1 := by
    rw [upsilon_one_eq]
    exact (omega0_lt_epsilon 0).trans (eps0_lt_unit.trans unit_lt_wilken_cut)
  have hseg : upsilonSeg (ω : O) = (0, 0) := by
    refine upsilonSeg_unique (Or.inl rfl) ?_ ?_
    · simp [upsilon_zero]
    · simp only [add_zero, Nat.cast_zero, zero_add]
      exact hω_lt_up1
  have hnot_upsilon : (ω : O) ∉ Set.range upsilon := by
    rintro ⟨i, hi⟩
    rcases eq_zero_or_pos i with rfl | hipos
    · rw [upsilon_zero] at hi
      exact omega0_ne_zero hi.symm
    · have h1i : (1 : O) ≤ i := Order.one_le_iff_pos.2 hipos
      have hle : upsilon 1 ≤ upsilon i := upsilon_strictMono.monotone h1i
      exact hω_lt_up1.not_ge (hi ▸ hle)
  have h1 : (globalFix ω hωc).1 = ω := by
    rw [globalFix_principal hωc hp, paperGlobalPrincipal, if_neg hnot_upsilon]
    simp only [hseg, ↓reduceIte, Wilken2021W26PrincipalComponents.kappaPrincipal, if_neg hnot_upsilon]
    have hω_lt_eps0 : (ω : O) < ε₀ := omega0_lt_epsilon 0
    have hωI : (ω : O) < infOp 1 := by rwa [← upsilon_one]
    have hf : tsBase 1 (ω : O) = [ω] :=
      tsBase_below_eps (.inl rfl) ω hp one_lt_omega0.le hωI fun e he _ =>
        hω_lt_eps0.trans_le (epsilon_zero_le_of_omega0_opow_le he.le)
    have htx : tsExt (ω : O) = [ω] := by
      simpa [segPrefix, upsilon_zero, hf] using tsExt_eq_base hseg (.inl rfl)
    change Wilken2021W25Evaluator.evalO (segPrefix 0 0 ++ [ω]) = ω
    simp only [segPrefix, List.nil_append]
    exact htx ▸ (Wilken2021W25Evaluator.repaired_thm336).2.2.1 ω hp
  have h2 : (globalFix ω hωc).2 = 1 := by
    let S := rootState ω hωc
    have hbase : S.stack.base = 1 := by
      simp [S, rootState, Stack.base, Block.floor, blockOf, hseg, upsilon_zero]
    have hup : S.stack.base < S.x := by
      change S.stack.base < ω
      rw [hbase]; exact one_lt_omega0
    have hno : ¬ IsEps S.x := by
      change ¬ ((ω : O) ^ ω = ω)
      intro h
      have hlt : (ω : O) < (ω : O) ^ ω := by
        simpa only [opow_one] using (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
      exact hlt.ne h.symm
    rw [globalFix_unfold hωc omega0_ne_zero, localCountableFix, fixed_log _ S hp hup hno]
    have hq : log ω (S.x / S.stack.base) = 1 := by
      change log ω (ω / S.stack.base) = 1
      rw [hbase, Ordinal.div_one]
      have hlog1 : log ω ((ω : O) ^ (1 : O)) = 1 := log_opow one_lt_omega0 1
      simpa only [opow_one] using hlog1
    have hle_x : log ω (S.x / S.stack.base) ≤ S.x := by
      change log ω (S.x / S.stack.base) ≤ ω
      rw [hq]; exact one_lt_omega0.le
    have hcut := fixed_nat (fun y hy => (globalFix y (hy.trans (blockOf ω hωc).small)).2) 1
      (S.cut (log ω (S.x / S.stack.base)) hle_x)
      (by change log ω (S.x / S.stack.base) = ((1 : ℕ) : O); simpa only [Nat.cast_one] using hq)
    rw [hcut]
    simp [Pair.total]
  rw [trackingPair, if_pos rfl, dif_pos hωc, Pair.total, h1, h2]

/-- Exact repaired-Wilken wall at every sibling root `ε_(ω^(k+1))` (`k : ℕ`). -/
theorem repaired_wall_eps_omega_pow (k : ℕ) :
    (trackingPair [] (ε_ (ω ^ ((k + 1 : ℕ) : O)))).total =
      ε_ (ω ^ ((k + 1 : ℕ) : O)) * (ω + 1) + ((k + 1 : ℕ) : O) := by
  rw [first_band_repaired_wall_reduction (omegaPowNat_lt_unit (k + 1)), mu_log_pow,
    trackingPair_nat_total]

/-- Exact repaired-Wilken wall at the sibling supremum `σ = ε_(ω^ω)`. -/
theorem repaired_wall_eps_omega_omega :
    (trackingPair [] (ε_ (ω ^ ω))).total =
      ε_ (ω ^ ω) * (ω + 1) + ω + 1 := by
  rw [first_band_repaired_wall_reduction omegaPowOmega_lt_unit, mu_log_pow,
    trackingPair_omega_total, add_assoc]

/-! ### 3. Exact native `lh2` across the first Veblen band and exact native walls at `ε_(ω^(k+1))`, `σ` -/

/-- Across the entire first Veblen band `η < φ(2, 0)`, the native row-2 wall at `ν_{a, μ_a}`
is strictly `a * (ω + 1)` (even when `lhVal a` has a nontrivial tail above `a * (ω + 1)`). -/
theorem first_band_native_lh2 {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (small : η < unit) :
    lh2 R (nuVal R (ε_ η) (muVal R (ε_ η))) = ε_ η * (ω + 1) := by
  let a : O := ε_ η
  have aU : a < unit := eps_lt_unit small
  have aA : a < A := aU.trans first_veblen_lt_answer
  have E : IsEps a := omega0_opow_epsilon η
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have ap : (0 : O) < a := zero_lt_one.trans a1
  have K : kappaVal R a = a := kappa_fixed_below_first_veblen hR aU.le E
  have hM : muVal R a = ω := native_mu_eq_omega_below_phi_two hR aU E
  have hnu : nuVal R a (muVal R a) = a * ω := by
    rw [hM, native_nu_omega_exact hR aA E hM, K]
  have hpair : R 2 (nuVal R a (muVal R a)) (a * (ω + 1)) := by
    rw [hnu]
    simpa only [K] using native_pair_at_mu_omega hR aA E hM
  have hlh2 := isLhK_two_lh2_of_mem_compI hR aA
    (nuVal_mem_nuSet hR a1 aA ai (ξ := muVal R a) le_rfl).1
  apply le_antisymm
  · have h2 : R 2 (nuVal R a (muVal R a)) (lh2 R (nuVal R a (muVal R a))) := hlh2.1
    rw [hM] at h2
    obtain ⟨hbar, hdvd⟩ := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hM.ge).1 h2
    rw [K] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hle_lh : lh2 R (nuVal R a ω) ≤ lhVal a := by
      unfold blockJBar at hbar
      rw [hM, if_neg (lt_irrefl _)] at hbar
      exact hbar.2
    have hlt2 : lh2 R (nuVal R a ω) < a * (ω + 2) := by
      have hb := (terminal_wall_omega_bounds hR aA E hM).2
      rw [K] at hb
      exact hle_lh.trans_lt hb
    rw [hq] at hlt2
    have hq_lt : q < ω + 2 := (mul_lt_mul_iff_right₀ ap).1 hlt2
    have hq_le : q ≤ ω + 1 := Order.lt_add_one_iff.1 (by
      rwa [show (ω : O) + 1 + 1 = ω + 2 by rw [add_assoc]; norm_num])
    rw [hM, hq]
    exact mul_le_mul_right hq_le a
  · exact hlh2.2 _ hpair

/-- Unconditional exact native wall at every sibling root `ε_(ω^(k+1))` (`k : ℕ`). -/
theorem native_wall_eps_omega_pow {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    lhVal (ε_ (ω ^ ((k + 1 : ℕ) : O))) =
      ε_ (ω ^ ((k + 1 : ℕ) : O)) * (ω + 1) + ((k + 1 : ℕ) : O) := by
  let a : O := ε_ (ω ^ ((k + 1 : ℕ) : O))
  have aU : a < unit := eps_lt_unit (omegaPowNat_lt_unit (k + 1))
  have aA : a < A := aU.trans first_veblen_lt_answer
  have K : kappaVal R a = a := kappa_fixed_below_first_veblen hR aU.le (omega0_opow_epsilon _)
  have hspec : IsLh (R 1) a (lhVal a) := by
    simpa only [K] using (kappaVal_spec hR aA).2.1
  have hBval := RnSigmaExactUnconditional.exact_B_value hR (k + 1) (Nat.succ_pos k)
  have hBidx := RnSigmaExactUnconditional.exact_B_index hR (k + 1) (Nat.succ_pos k)
  have hW : RnKappaIndex.Wall (R 1) (RnLimitRowCode.value (k + 1)) :=
    RnSigmaOmegaBound.sibling_hardWall hR (k + 1)
  have hB_lh : IsLh (R 1) (RnKappaIndex.root (R 1) (RnLimitRowCode.value (k + 1)))
      (RnLimitRowCode.value (k + 1)) := hW.isLh_root (laws hR)
  have hroot : RnKappaIndex.root (R 1) (RnLimitRowCode.value (k + 1)) = a := hBidx.2.1
  rw [hroot, hBval] at hB_lh
  exact hspec.unique hB_lh

/-- Unconditional exact native wall at the sibling supremum `σ = ε_(ω^ω)`. -/
theorem native_wall_eps_omega_omega {R : Rows} (hR : presents (· ≤ 2) false R) :
    lhVal (ε_ (ω ^ ω)) = ε_ (ω ^ ω) * (ω + 1) + ω + 1 := by
  let a : O := ε_ (ω ^ ω)
  have aU : a < unit := eps_lt_unit omegaPowOmega_lt_unit
  have aA : a < A := aU.trans first_veblen_lt_answer
  have K : kappaVal R a = a := kappa_fixed_below_first_veblen hR aU.le (omega0_opow_epsilon _)
  have hspec : IsLh (R 1) a (lhVal a) := by
    simpa only [K] using (kappaVal_spec hR aA).2.1
  obtain ⟨hS_lh, _, hS_val⟩ := RnNu.next hR
  have hS_eq : RnLimitIterationCode.iterationSup = a :=
    RnSigmaExactUnconditional.sigma_eq_eps_omega_omega hR
  rw [hS_eq] at hS_lh hS_val
  exact (hspec.unique hS_lh).trans hS_val

/-! ### 4. Full 4-way native / repaired-Wilken agreement at `ε_(ω^(k+1))` and `σ = ε_(ω^ω)` -/

/-- **Full 4-way native / repaired-Wilken agreement at every sibling root `a = ε_(ω^(k+1))`**
(`k : ℕ`): `κ`, `μ`, full `ν`, nontrivial-tail terminal wall `lhVal a = (trackingPair [] a).total = B(k+1)`,
and `lh2 R (nuVal R a (muVal R a)) = a * (ω + 1)`. -/
theorem sibling_root_full_repaired_comparison {R : Rows}
    (hR : presents (· ≤ 2) false R) (k : ℕ) :
    let a := ε_ (ω ^ ((k + 1 : ℕ) : O))
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a = (trackingPair [] a).total ∧
    lhVal a = RnLimitRowCode.value (k + 1) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω + 1) := by
  let a : O := ε_ (ω ^ ((k + 1 : ℕ) : O))
  have hlt : (ω : O) ^ ((k + 1 : ℕ) : O) < unit := omegaPowNat_lt_unit (k + 1)
  have aU : a < unit := eps_lt_unit hlt
  have aA : a < A := aU.trans first_veblen_lt_answer
  have E : IsEps a := omega0_opow_epsilon _
  have H : a ≤ towerID 1 := (aU.trans unit_lt_towerID_one).le
  have K : kappaVal R a = a := kappa_fixed_below_first_veblen hR aU.le E
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hM : muVal R a = muBase 1 a := pure_mu_bridge_below_phi_two hR aU E
  have hN : ∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    DotWilkenBridgeFullCommonNu.native_repaired_nu_entire_common_domain hR aA E H K ξ hξ
      (hξ.trans_eq hM)
  have hW : lhVal a = a * (ω + 1) + ((k + 1 : ℕ) : O) := native_wall_eps_omega_pow hR k
  have hB : RnLimitRowCode.value (k + 1) = a * (ω + 1) + ((k + 1 : ℕ) : O) :=
    RnSigmaExactUnconditional.exact_B_value hR (k + 1) (Nat.succ_pos k)
  refine ⟨K.trans KF.symm, hM, hN, hW.trans (repaired_wall_eps_omega_pow k).symm,
    hW.trans hB.symm, first_band_native_lh2 hR hlt⟩

/-- **Full 4-way native / repaired-Wilken agreement at the sibling supremum `σ = ε_(ω^ω)`**:
`κ`, `μ`, full `ν`, nontrivial-tail terminal wall `lhVal σ = (trackingPair [] σ).total = ν = V(S_ω)`,
and `lh2 R (nuVal R σ (muVal R σ)) = σ * (ω + 1)`. -/
theorem sigma_full_repaired_comparison {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    let a := ε_ (ω ^ ω)
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a = (trackingPair [] a).total ∧
    lhVal a = RnSigmaOmegaBound.sOmegaValue ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω + 1) := by
  let a : O := ε_ (ω ^ ω)
  have hlt : (ω : O) ^ ω < unit := omegaPowOmega_lt_unit
  have aU : a < unit := eps_lt_unit hlt
  have aA : a < A := aU.trans first_veblen_lt_answer
  have E : IsEps a := omega0_opow_epsilon _
  have H : a ≤ towerID 1 := (aU.trans unit_lt_towerID_one).le
  have K : kappaVal R a = a := kappa_fixed_below_first_veblen hR aU.le E
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hM : muVal R a = muBase 1 a := pure_mu_bridge_below_phi_two hR aU E
  have hN : ∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    DotWilkenBridgeFullCommonNu.native_repaired_nu_entire_common_domain hR aA E H K ξ hξ
      (hξ.trans_eq hM)
  have hW : lhVal a = a * (ω + 1) + ω + 1 := native_wall_eps_omega_omega hR
  have hNu : RnSigmaOmegaBound.sOmegaValue = a * (ω + 1) + ω + 1 :=
    RnSigmaExactUnconditional.nu_eq_eps_omega_omega
  refine ⟨K.trans KF.symm, hM, hN, hW.trans repaired_wall_eps_omega_omega.symm,
    hW.trans hNu.symm, first_band_native_lh2 hR hlt⟩

/-! ### 5. `R1Calculator` (`by decide`) numerical checks on tails below `ε₀` -/

section Numeric
open R1Calculator

private def nZero : NONote := ⟨.zero, by decide⟩
private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote :=
  ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaPlus2 : NONote :=
  ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 2 .zero), by decide⟩

theorem r1calc_endpoint_zero : endpoint nZero.val = nZero.val := by decide
theorem r1calc_endpoint_one : endpoint nOne.val = nOne.val := by decide
theorem r1calc_endpoint_two : endpoint nTwo.val = nTwo.val := by decide
theorem r1calc_endpoint_three : endpoint nThree.val = nThree.val := by decide
theorem r1calc_endpoint_omega : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_interval_omega_exact : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_interval_omega_above : intervalCheck nOmega nOmegaPlus2 = false := by decide

end Numeric

end

#print axioms first_band_arg_data
#print axioms first_band_zetaDeg
#print axioms first_band_lambdaOp
#print axioms first_band_repaired_lambda_total
#print axioms first_band_repaired_wall_reduction
#print axioms trackingPair_nat_total
#print axioms trackingPair_omega_total
#print axioms repaired_wall_eps_omega_pow
#print axioms repaired_wall_eps_omega_omega
#print axioms first_band_native_lh2
#print axioms native_wall_eps_omega_pow
#print axioms native_wall_eps_omega_omega
#print axioms sibling_root_full_repaired_comparison
#print axioms sigma_full_repaired_comparison
#print axioms r1calc_endpoint_zero
#print axioms r1calc_endpoint_one
#print axioms r1calc_endpoint_two
#print axioms r1calc_endpoint_three
#print axioms r1calc_endpoint_omega
#print axioms r1calc_interval_omega_exact
#print axioms r1calc_interval_omega_above

end LogicUnity.CrossRepo.WilkenBridgeFirstBandLimitWalls
