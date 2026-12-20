import LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower
import LogicUnity.CrossRepo.WilkenBridgeFullBelowBHO
import LogicUnity.CrossRepo.DotWilkenBridgeRelativeGridAgreement
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
import LogicUnity.CrossRepo.DotWilkenBridgePowerCapBaseChange
import LogicUnity.CrossRepo.DotWilkenBridgePaperEnumeration
import LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
import LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
import R1Calculator

/-!
# WILKEN-BRIDGE: Universal Repaired-Wilken vs. Native Wall Grid-Alignment and Dichotomy
for Every Epsilon Ordinal `a < BHO` (`a < towerID 1`)

Unifies all below-`BHO` bands (`< Γ₀`, `[Γ₀, SVO)`, `[SVO, LVO)`, `[LVO, BHO)`) in a single
unconditional theorem for **every** epsilon ordinal `a < towerID 1` (`BHO`) and every
`R : Rows` with `presents (· ≤ 2) false R`:

1. **Universal `μ`/`ρ`/`λ`/`ζ` normal form (`below_BHO_mu_rho_lambda_normal`):**
   Every epsilon `a < towerID 1` admits `x : O`, `k : ℕ` with `ω ∣ x`, `x + k ≠ 0`,
   `muBase 1 a = ω ^ (x + k + chi (baseΩ a) x) ∈ [ω, nextEps a)`,
   `rhoOp (baseΩ a) (muBase 1 a) = a * (x + k)`,
   `lambdaOp stdΩ (baseΩ a) a = a * (x + k) + zetaDeg stdΩ a < nextEps a`,
   and `zetaDeg stdΩ a ≤ argE stdΩ a < a`.
2. **Universal repaired-Wilken global wall split (`below_BHO_repaired_global_wall_split`):**
   `fixedOps.nu [a] (muBase 1 a) = a * muBase 1 a`,
   `(trackingPair [] a).total = a * muBase 1 a + (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total`,
   and `SameGrid a (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total
     (relativeWallIndex a (lambdaOp stdΩ (baseΩ a) a))`.
3. **Universal `a`-grid wall alignment & sharp `μ`-dichotomy (`all_eps_below_BHO_wall_grid_dichotomy`):**
   - `(trackingPair [] a).total / a ≤ lhVal a / a` unconditionally,
   - `muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a`,
   - `muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a`,
   - `muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a`
     (in particular `muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a`).
4. **Unconditional exact lower bound on all zero-`zetaDeg` successor-`μ` epsilons below `BHO`
   (`all_eps_below_BHO_succ_zero_zeta_wall_le`):**
   whenever `zetaDeg stdΩ a = 0` and `¬ IsSuccLimit (logend (muBase 1 a))`,
   `(trackingPair [] a).total % a = 0` and `(trackingPair [] a).total ≤ lhVal a` unconditionally.
5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion (kappaVal lhVal kappaVal_zero)
open RnCarlsonRow2Recurrence
  (muVal nuVal nuVal_le_nuVal_iff nuVal_mem_nuSet nuVal_zero lh2_nuVal_zero nuVal_add_succ)
open DotWilkenHeight
  (towerID towerID_lt_W nuWidth nuWidth_endpoint powerCap powerWidthIdx_mul
   successor_power_exact_width_nonterminal successor_power_terminal_residue
   terminalCap liftChart chart_adjunction)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open HeightRichWilkenMuTowerExact (muBase_one_lt_nextEps_of_lt_towerID_one)
open DotWilkenBridgeEpsilonGridIdentity (first_sector_epsilon_grid_identity eps_first_sector_bho_inf)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope singleton_scope_mu primary_floor)
open DotWilkenBridgeNextEpsilonCone (repaired_principal_nu_next_epsilon)
open DotWilkenBridgeRelativeGridAgreement (relativeWall_repaired_same_grid)
open DotWilkenBridgeGridCoordinates (SameGrid SuccGrid)
open DotWilkenBridgeRelativeWallAdd
  (relativeWallIndex relativeWall_lt_base relativeWall_add_base relativeWall_add_subbase)
open DotWilkenBridgeNativeRelativeChi (relativeWall_succGrid_iff_chi)
open DotWilkenBridgePowerCapBaseChange (nonterminal_limit_cap_exact terminal_limit_root_wall)
open DotWilkenBridgePaperEnumeration (lambda_lt_nextEps_of_mu_lt_nextEps)
open Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open WilkenBridgeFullBelowBHO (isTheta0_of_eps_lt_oneInf chi_mul_base_of_limit)
open WilkenBridgeBHODonorFanTower (below_BHO_epsilon_bridge)

noncomputable section
set_option maxHeartbeats 1600000

/-! ### Section 1: Universal `μ`, `ρ`, `λ`, `ζ` normal form and global wall split below `BHO` -/

private theorem lt_of_forall_summand_lt_local {y : O} (hP : IsPrincipal (· + ·) y) (hy0 : 0 < y) :
    ∀ u : O, (∀ e, Summand e u → (ω : O) ^ e < y) → u < y := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro hsub
    by_cases hu0 : u = 0
    · subst hu0; exact hy0
    have hs := lastSplit_spec hu0
    have hsp : (lastSplit u).1 + (lastSplit u).2 = u := hs.1.symm
    have h1 : (lastSplit u).1 < u := by
      conv_rhs => rw [← hsp]
      exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hs.2.2.1)
    have h2 : (lastSplit u).2 < y := by
      have heq : (ω : O) ^ logend u = (lastSplit u).2 := opow_logend hu0
      rw [← heq]
      refine hsub (logend u) ?_
      conv_rhs => rw [← hsp, ← heq]
      exact summand_add_opow (lastSplit u).1 (logend u)
    rw [← hsp]
    refine hP (ih _ h1 fun e he => hsub e ?_) h2
    rw [← hsp]
    exact summand_add_of_dvd hs.2.1 hs.2.2.1 hs.2.2.2 he

/-- For every `IsTheta0 stdΩ a`, `argE stdΩ a < a` and `zetaDeg stdΩ a ≤ argE stdΩ a < a`. -/
theorem zetaDeg_lt_self_of_isTheta0 {a : O} (hT : IsTheta0 stdΩ a) :
    zetaDeg stdΩ a ≤ argE stdΩ a ∧ argE stdΩ a < a ∧ zetaDeg stdΩ a < a := by
  have hζ_le : zetaDeg stdΩ a ≤ argE stdΩ a := by
    rw [zetaDeg_eq stdLadder hT]
    split_ifs
    · exact logend_le_self (argE stdΩ a)
    · exact zero_le
  have hE_lt : argE stdΩ a < a := by
    obtain ⟨hdom, _, hEq⟩ := hT.spec stdLadder
    rw [← argD_add_argE a] at hdom hEq
    conv_rhs => rw [← hEq]
    have hE1 : argE stdΩ a < stdΩ 1 := Ordinal.mod_lt _ (stdLadder.pos 1).ne'
    have hP := thetaLim_principal stdLadder 0 (argD stdΩ a + argE stdΩ a)
    have hst := starLim_lt_thetaLim stdLadder hdom
    have hT1 : TLim stdΩ 1 (argD stdΩ a + argE stdΩ a) :=
      ((lt_thetaLimSup_iff_TLim stdLadder).1 hdom).1
    refine lt_of_forall_summand_lt_local hP
      (thetaLim_pos stdLadder 0 (argD stdΩ a + argE stdΩ a)) (argE stdΩ a) fun e he => ?_
    have hse : Summand e (argD stdΩ a + argE stdΩ a) := summand_add_right he
    have hpow_le : (ω : O) ^ e ≤ argE stdΩ a := summand_le he
    have hpow_lt1 : (ω : O) ^ e < stdΩ 1 := hpow_le.trans_lt hE1
    have hpow_ge0 : stdΩ 0 ≤ (ω : O) ^ e := by
      rw [stdΩ_zero]; exact Order.one_le_iff_pos.2 (opow_pos e omega0_pos)
    have hsub : Wilken2021.Sub stdΩ 1 ((ω : O) ^ e) (argD stdΩ a + argE stdΩ a) := by
      have hle : (ω : O) ^ e ≤ argD stdΩ a + argE stdΩ a := hpow_le.trans le_add_self
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq]; exact Sub.refl
      · exact Sub.summand hse hlt Sub.refl
    have hmem : (ω : O) ^ e ∈ PSet stdΩ 1 0 (argD stdΩ a + argE stdΩ a) :=
      ⟨hsub, isPrincipal_add_omega0_opow e, hpow_ge0, hpow_lt1⟩
    exact (le_starLim stdLadder hT1 hmem).trans_lt hst
  exact ⟨hζ_le, hE_lt, hζ_le.trans_lt hE_lt⟩

/-- Universal `μ`, `ρ`, `λ`, and `ζ` normal form for every epsilon ordinal `a < towerID 1` (`BHO`). -/
theorem below_BHO_mu_rho_lambda_normal {a : O} (haB : a < towerID 1) (E : IsEps a) :
    ∃ x : O, ∃ k : ℕ,
      (ω : O) ∣ x ∧
      x + (k : O) ≠ 0 ∧
      muBase 1 a = (ω : O) ^ (x + ((k + chi (baseΩ a) x : ℕ) : O)) ∧
      (ω : O) ≤ muBase 1 a ∧
      muBase 1 a < nextEps a ∧
      rhoOp (baseΩ a) (muBase 1 a) = a * (x + (k : O)) ∧
      lambdaOp stdΩ (baseΩ a) a = a * (x + (k : O)) + zetaDeg stdΩ a ∧
      zetaDeg stdΩ a < a ∧
      lambdaOp stdΩ (baseΩ a) a < nextEps a := by
  have haW : a < oneInf stdΩ := haB.trans (towerID_lt_W 1)
  have hT : IsTheta0 stdΩ a := isTheta0_of_eps_lt_oneInf E haW
  have hMa := baseLadder (.inr E : IsE1 a)
  have hd : argD stdΩ a ≠ 0 := by
    have h := epsilon_delta_ne_zero (.inl rfl : IsE1 (1 : O)) E (one_lt_of_eps E)
      (by simpa only [baseΩ_one] using hT)
    simpa only [baseΩ_one] using h
  obtain ⟨x, k, hxdvd, hxk_ne, hι, hmu⟩ := mu_normal stdLadder hMa (baseΩ_zero a) hT hd
  obtain ⟨hρ, hlam⟩ := lemma_3_14a stdLadder hMa (baseΩ_zero a) hT hd
  have hμ_ge : (ω : O) ≤ muBase 1 a := by
    simpa only [muBase, baseΩ_one] using omega_le_muOp stdLadder hMa (baseΩ_zero a) hT hd
  have hμ_lt : muBase 1 a < nextEps a := muBase_one_lt_nextEps_of_lt_towerID_one E haB
  have hlam_lt : lambdaOp stdΩ (baseΩ a) a < nextEps a :=
    lambda_lt_nextEps_of_mu_lt_nextEps E haW hμ_lt
  have hζ_lt : zetaDeg stdΩ a < a := (zetaDeg_lt_self_of_isTheta0 hT).2.2
  have hmu' : muBase 1 a = (ω : O) ^ (x + ((k + chi (baseΩ a) x : ℕ) : O)) := by
    simpa only [muBase, baseΩ_one] using hmu
  have hρ' : rhoOp (baseΩ a) (muBase 1 a) = a * (x + (k : O)) := by
    have h1 : rhoOp (baseΩ a) (muOp stdΩ (baseΩ a) a) = a * (x + (k : O)) := hρ.symm.trans hι
    simpa only [muBase, baseΩ_one] using h1
  have hlam' : lambdaOp stdΩ (baseΩ a) a = a * (x + (k : O)) + zetaDeg stdΩ a := by
    rw [hlam, hρ.symm, hι]
  exact ⟨x, k, hxdvd, hxk_ne, hmu', hμ_ge, hμ_lt, hρ', hlam', hζ_lt, hlam_lt⟩

/-- Universal repaired-Wilken global wall decomposition and local `SameGrid` alignment for
every epsilon ordinal `a < towerID 1` (`BHO`). -/
theorem below_BHO_repaired_global_wall_split {a : O} (haB : a < towerID 1) (E : IsEps a) :
    fixedOps.nu [a] (muBase 1 a) = a * muBase 1 a ∧
    (trackingPair [] a).total =
      a * muBase 1 a + (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total ∧
    SameGrid a (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total
      (relativeWallIndex a (lambdaOp stdΩ (baseΩ a) a)) := by
  obtain ⟨_, _, _, _, _, hμ_ge, hμ_lt, _, _, _, hlam_lt⟩ := below_BHO_mu_rho_lambda_normal haB E
  have hM1 : 1 < muBase 1 a := one_lt_omega0.trans_le hμ_ge
  have ai : a < infOp 1 := eps_first_sector_bho_inf haB.le
  let T := singletonScope a E ai
  have hnu : fixedOps.nu [a] (muBase 1 a) = a * muBase 1 a :=
    repaired_principal_nu_next_epsilon E haB.le (muBase_principal 1 a) hM1 le_rfl
      hμ_lt.le T (singleton_scope_mu E ai)
  have hkap : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E haB.le
  have hwall : (trackingPair [] a).total =
      a * muBase 1 a + (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total := by
    rw [global_epsilon_wall_formula E ai hM1, hkap, hnu, ← add_assoc]
    have ha_add : a + a * muBase 1 a = a * muBase 1 a := by
      have h1m : (1 : O) + muBase 1 a = muBase 1 a :=
        isPrincipal_add_iff_add_left_eq_self.1 (muBase_principal 1 a).1 1 hM1
      calc a + a * muBase 1 a = a * (1 + muBase 1 a) := by rw [mul_add, mul_one]
        _ = a * muBase 1 a := by rw [h1m]
    rw [ha_add]
  have hSG : SameGrid a (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total
      (relativeWallIndex a (lambdaOp stdΩ (baseΩ a) a)) := by
    have hTcap : T.stack.cap = lambdaOp stdΩ (baseΩ a) a := by
      change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = _
      rw [primary_floor, baseΩ_one]
    have hins : lambdaOp stdΩ (baseΩ a) a < infOp a := by
      simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
    let s : State primaryBlock := ⟨T.stack, lambdaOp stdΩ (baseΩ a) a, T.legal, hTcap.ge, hins⟩
    have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
    change trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = localCountableFix s at F
    rw [F]
    exact relativeWall_repaired_same_grid rfl rfl E haB.le s rfl hlam_lt
  exact ⟨hnu, hwall, hSG⟩

/-! ### Section 2: Native `nuWidth` / `relativeWallIndex` grid alignment across all cases -/

private theorem add_base_eq_mul_div_succ {a w : O} (E : IsEps a) :
    w + a = a * (w / a + 1) := by
  have ap : 0 < a := (one_lt_of_eps E).pos
  have hsplit : a * (w / a) + w % a = w := Ordinal.div_add_mod w a
  have hmod_lt : w % a < a := Ordinal.mod_lt w ap.ne'
  have hma : w % a + a = a := by
    rcases eq_zero_or_pos (w % a) with h0 | hpos
    · rw [h0, zero_add]
    · exact isPrincipal_add_iff_add_left_eq_self.1 (principal_of_eps E) (w % a) hmod_lt
  calc w + a = (a * (w / a) + w % a) + a := by rw [hsplit]
    _ = a * (w / a) + (w % a + a) := by rw [add_assoc]
    _ = a * (w / a) + a := by rw [hma]
    _ = a * (w / a + 1) := by rw [mul_add_one]

private theorem add_lt_base_div_eq {a w r : O} (E : IsEps a) (hr : r < a) :
    (w + r) / a = w / a ∧
    ((w + r) % a = 0 ↔ w % a = 0 ∧ r = 0) := by
  have ap : 0 < a := (one_lt_of_eps E).pos
  have hsplit : a * (w / a) + w % a = w := Ordinal.div_add_mod w a
  have hmod_lt : w % a < a := Ordinal.mod_lt w ap.ne'
  have hsum_lt : w % a + r < a := principal_of_eps E hmod_lt hr
  have hrew : w + r = a * (w / a) + (w % a + r) := by rw [← add_assoc, hsplit]
  refine ⟨?_, ?_⟩
  · rw [hrew, Ordinal.mul_add_div _ ap.ne', Ordinal.div_eq_zero_of_lt hsum_lt, add_zero]
  · rw [hrew, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hsum_lt]
    exact Ordinal.add_eq_zero_iff

private theorem relativeWallIndex_add_mul_nat {a y : O} (E : IsEps a)
    (hy : y < nextEps a) (m : ℕ) :
    relativeWallIndex a (y + a * (m : O)) = relativeWallIndex a y + a * (m : O) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : y + a * (m : O) < nextEps a := by
      have hm_lt : a * (m : O) < nextEps a :=
        (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a)
          ((Ordinal.natCast_lt_omega0 m).trans ((omega0_le_of_opow_self E).trans_lt (lt_nextEps a)))
      exact principal_of_eps (nextEps_isEps a) hy hm_lt
    rw [Nat.cast_succ, mul_add_one, ← add_assoc, relativeWall_add_base E hlt, ih, add_assoc]

private theorem relativeWallIndex_mul_nat {a : O} (E : IsEps a) (m : ℕ) :
    relativeWallIndex a (a * (m : O)) = a * (m : O) := by
  have h := relativeWallIndex_add_mul_nat E (zero_lt_one.trans (one_lt_of_eps (nextEps_isEps a))) m
  rw [zero_add, relativeWall_lt_base E (one_lt_of_eps E).pos, zero_add] at h
  exact h

private theorem nuWidth_one_eq_base {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (haB : a < towerID 1) (E : IsEps a) :
    nuWidth R a 1 = a := by
  obtain ⟨_, haA, hK, _, hMuLe, _, _, _⟩ := below_BHO_epsilon_bridge hR haB E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  obtain ⟨_, _, _, _, _, hμ_ge, _, _, _, _, _⟩ := below_BHO_mu_rho_lambda_normal haB E
  have h0lt : (0 : O) < muVal R a := omega0_pos.trans_le (hμ_ge.trans hMuLe)
  have h1le : (1 : O) ≤ muVal R a := one_lt_omega0.le.trans (hμ_ge.trans hMuLe)
  have hnu0 : nuVal R a 0 = a := (nuVal_zero hR a1 haA ai).trans hK
  have hlh0 : RnCarlsonRow2Recurrence.lh2 R (nuVal R a 0) = a :=
    (lh2_nuVal_zero hR a1 haA ai).trans hK
  have hnu1 : nuVal R a 1 = a + a := by
    have h := nuVal_add_succ hR a1 haA ai h0lt zero_le
    rw [zero_add, add_zero, hlh0, hnu0] at h
    exact h
  have hnu2 : nuVal R a 2 = (a + a) + a := by
    have h := nuVal_add_succ hR a1 haA ai h0lt h1le
    rw [zero_add, one_add_one_eq_two, hlh0, hnu1] at h
    exact h.trans (add_assoc a a a).symm
  unfold nuWidth
  rw [one_add_one_eq_two, hnu2, hnu1, Ordinal.add_sub_cancel]

private theorem nuWidth_add_nat_step {R : Rows} (hR : presents (· ≤ 2) false R)
    {a u : O} (haB : a < towerID 1) (E : IsEps a) (m : ℕ)
    (hlt : (ω : O) ^ (u + (m : O)) < muVal R a) :
    nuWidth R a ((ω : O) ^ (u + (m : O))) = nuWidth R a ((ω : O) ^ u) + a * (m : O) := by
  obtain ⟨_, haA, hK, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR haB E
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt_prev : (ω : O) ^ (u + (m : O)) < muVal R a :=
      ((Ordinal.isNormal_opow one_lt_omega0).strictMono
        (by rw [Nat.cast_succ, ← add_assoc]; exact lt_add_one (u + (m : O)))).trans hlt
    have hstep := successor_power_exact_width_nonterminal hR haA E
      (by rwa [Nat.cast_succ, ← add_assoc] at hlt)
    rw [Nat.cast_succ, ← add_assoc, hstep, ih hlt_prev, hK, mul_add_one, add_assoc]

private theorem liftChart_mul_base {R : Rows} (hR : presents (· ≤ 2) false R)
    {a v M : O} (haB : a < towerID 1) (E : IsEps a) :
    liftChart R a v (a * M) = v + a * M := by
  obtain ⟨_, _, hK, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR haB E
  have ap : 0 < a := (one_lt_of_eps E).pos
  unfold liftChart
  rw [Ordinal.mul_div_cancel _ ap.ne', Ordinal.mod_eq_zero_of_dvd (dvd_mul_right a M),
    kappaVal_zero hR, hK, add_zero]

private theorem succ_power_bounds_of_width {R : Rows} (hR : presents (· ≤ 2) false R)
    {a e' M : O} (haB : a < towerID 1) (E : IsEps a)
    (hMu : muBase 1 a = (ω : O) ^ (e' + 1))
    (hWidth : nuWidth R a ((ω : O) ^ e') = a * M) :
    let v := nuVal R a (muBase 1 a)
    (muBase 1 a < muVal R a → v + a * (M + 1) ≤ lhVal a) ∧
    (muVal R a = muBase 1 a → v + a * M ≤ lhVal a ∧ lhVal a < v + a * (M + 1)) := by
  intro v
  obtain ⟨_, haA, hK, _, _, _, _, _⟩ := below_BHO_epsilon_bridge hR haB E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  constructor
  · intro hLt
    have hLt' : (ω : O) ^ (e' + 1) < muVal R a := hMu ▸ hLt
    have hW := successor_power_exact_width_nonterminal hR haA E hLt'
    rw [hWidth, hK, ← mul_add_one] at hW
    have hEnd := nuWidth_endpoint hR haA E hLt'
    rw [hW, ← hMu] at hEnd
    have hMono : nuVal R a (muBase 1 a + 1) ≤ nuVal R a (muVal R a) :=
      (nuVal_le_nuVal_iff hR a1 haA ai (Order.add_one_le_of_lt hLt) le_rfl).2
        (Order.add_one_le_of_lt hLt)
    have hLeLh : nuVal R a (muVal R a) ≤ lhVal a :=
      (nuVal_mem_nuSet hR a1 haA ai le_rfl).1.2
    exact hEnd.le.trans (hMono.trans hLeLh)
  · intro hEq
    have hEq' : (ω : O) ^ (e' + 1) = muVal R a := hMu.symm.trans hEq.symm
    obtain ⟨r, hr, hLh⟩ := successor_power_terminal_residue hR haA E hEq'
    rw [hK] at hr
    rw [hWidth, ← hMu] at hLh
    refine ⟨by rw [hLh]; exact le_self_add, ?_⟩
    rw [hLh, mul_add_one, ← add_assoc]
    exact (add_lt_add_iff_left _).2 hr

/-- Core universal cell-alignment theorem for every epsilon ordinal `a < towerID 1` (`BHO`):
both `(trackingPair [] a).total` and (when `muVal R a = muBase 1 a`) `lhVal a` lie in the
exact same width-`a` cell `[v + a * M, v + a * (M + 1))`, while `muBase 1 a < muVal R a`
forces `v + a * (M + 1) ≤ lhVal a`. -/
theorem below_BHO_wall_cell_alignment {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (haB : a < towerID 1) (E : IsEps a) :
    let v := nuVal R a (muBase 1 a)
    let M := relativeWallIndex a (lambdaOp stdΩ (baseΩ a) a) / a
    v = a * muBase 1 a ∧
    v + a * M ≤ (trackingPair [] a).total ∧
    (trackingPair [] a).total < v + a * (M + 1) ∧
    (muBase 1 a < muVal R a → v + a * (M + 1) ≤ lhVal a) ∧
    (muVal R a = muBase 1 a → v + a * M ≤ lhVal a ∧ lhVal a < v + a * (M + 1)) := by
  intro v M
  obtain ⟨_, haA, hK, _, hMuLe, _, hNu, _⟩ := below_BHO_epsilon_bridge hR haB E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have ap : 0 < a := a1.pos
  obtain ⟨x, k, hxdvd, hxk_ne, hMuEq, _, hμ_lt, _, hlamEq, hζ_lt, hlam_lt⟩ :=
    below_BHO_mu_rho_lambda_normal haB E
  obtain ⟨hNuW, hWallSplit, hSG⟩ := below_BHO_repaired_global_wall_split haB E
  have hv_eq : v = a * muBase 1 a := (hNu (muBase 1 a) le_rfl).trans hNuW
  -- Repaired-Wilken wall sits in `[v + a * M, v + a * (M + 1))`.
  have hRepLo : v + a * M ≤ (trackingPair [] a).total := by
    rw [hWallSplit, ← hv_eq]
    have hdiv : (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total / a = M := hSG.1
    rw [← hdiv]
    exact add_le_add_right (Ordinal.mul_div_le _ a) v
  have hRepHi : (trackingPair [] a).total < v + a * (M + 1) := by
    rw [hWallSplit, ← hv_eq]
    have hdiv : (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total / a = M := hSG.1
    have hlt : (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total < a * (M + 1) := by
      have hsp := Ordinal.div_add_mod (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total a
      have hmod := Ordinal.mod_lt (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total ap.ne'
      rw [hdiv] at hsp
      rw [← hsp, mul_add_one]
      exact (add_lt_add_iff_left _).2 hmod
    exact (add_lt_add_iff_left v).2 hlt
  -- Relate `M` to `relativeWallIndex a (a * (x + k))`.
  have haxk_lt : a * (x + (k : O)) < nextEps a :=
    (le_self_add.trans_eq hlamEq.symm).trans_lt hlam_lt
  have hax_lt : a * x < nextEps a :=
    (mul_le_mul_right le_self_add a).trans_lt haxk_lt
  have hx_lt : x < nextEps a :=
    (Ordinal.le_mul_right x ap).trans_lt hax_lt
  have hRW_lam : relativeWallIndex a (lambdaOp stdΩ (baseΩ a) a) =
      relativeWallIndex a (a * x) + a * (k : O) + zetaDeg stdΩ a := by
    rw [hlamEq, relativeWall_add_subbase E haxk_lt hζ_lt, mul_add,
      relativeWallIndex_add_mul_nat E hax_lt k]
  have hM_eq : M = (relativeWallIndex a (a * x) + a * (k : O)) / a := by
    change relativeWallIndex a (lambdaOp stdΩ (baseΩ a) a) / a = _
    rw [hRW_lam]
    exact (add_lt_base_div_eq E hζ_lt).1
  -- Now prove the native wall bounds across all cases of `(x, k, chi (baseΩ a) x)`.
  suffices hNative :
      (muBase 1 a < muVal R a → v + a * (M + 1) ≤ lhVal a) ∧
      (muVal R a = muBase 1 a → v + a * M ≤ lhVal a ∧ lhVal a < v + a * (M + 1)) by
    exact ⟨hv_eq, hRepLo, hRepHi, hNative.1, hNative.2⟩
  rcases eq_zero_or_pos x with rfl | hx_pos
  · -- Case 1: `x = 0`, hence `k = m + 1 ≥ 1` and `chi (baseΩ a) 0 = 0`.
    have hchi0 : chi (baseΩ a) 0 = 0 := chi_of_lt (by rw [baseΩ_zero]; exact ap)
    cases k with
    | zero => exact False.elim (hxk_ne (by simp))
    | succ m =>
      have hMuSucc : muBase 1 a = (ω : O) ^ ((m : O) + 1) := by
        rw [hMuEq, hchi0, add_zero, zero_add, Nat.cast_succ]
      have hM_val : M = (m : O) + 1 := by
        rw [hM_eq, mul_zero, relativeWall_lt_base E ap, zero_add,
          Ordinal.mul_div_cancel _ ap.ne', Nat.cast_succ]
      have hlt_m : (ω : O) ^ (0 + (m : O)) < muVal R a := by
        rw [zero_add]
        exact ((Ordinal.isNormal_opow one_lt_omega0).strictMono (lt_add_one (m : O))).trans_le
          (hMuSucc.symm.trans_le hMuLe)
      have hWidth : nuWidth R a ((ω : O) ^ (m : O)) = a * M := by
        have hstep := nuWidth_add_nat_step hR haB E m hlt_m
        rw [zero_add, Ordinal.opow_zero, nuWidth_one_eq_base hR haB E] at hstep
        rw [hstep, hM_val]
        calc a + a * (m : O) = a * (1 + (m : O)) := by rw [mul_add, mul_one]
          _ = a * ((m : O) + 1) := by
              have h1m : (1 : O) + (m : O) = (m : O) + 1 := by exact_mod_cast Nat.add_comm 1 m
              rw [h1m]
      exact succ_power_bounds_of_width hR haB E hMuSucc hWidth
  · -- Case 2: `x > 0`, so `IsSuccLimit x`.
    have hxLim : IsSuccLimit x :=
      ⟨isMin_iff_eq_bot.not.mpr hx_pos.ne', Ordinal.isSuccPrelimit_iff_omega0_dvd.2 hxdvd⟩
    have hchi_mul : chi (baseΩ a) (a * x) = chi (baseΩ a) x :=
      chi_mul_base_of_limit E hx_pos hx_lt hxLim
    have hsg_iff : SuccGrid a (relativeWallIndex a (a * x)) ↔ chi (baseΩ a) x = 1 := by
      rw [← hchi_mul]
      exact relativeWall_succGrid_iff_chi E (eps_first_sector_bho_inf haB.le) hax_lt
    set wx := relativeWallIndex a (a * x)
    set M0 := wx / a
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (chi_le_one (Ω := baseΩ a) x) with hchi | hchi
    · -- Subcase 2a: `chi (baseΩ a) x = 0`, so `¬ SuccGrid a wx`.
      have hNotSG : ¬ ∃ j, wx = a * (j + 1) := fun h => by
        have h1 := hsg_iff.1 h
        omega
      cases k with
      | zero =>
        -- Subcase 2a-i: `k = 0`, limit power `muBase 1 a = ω ^ x`.
        have hMuLim : muBase 1 a = (ω : O) ^ x := by
          rw [hMuEq, hchi, add_zero, Nat.cast_zero, add_zero]
        have hM_val : M = M0 := by
          rw [hM_eq, Nat.cast_zero, mul_zero, add_zero]
        constructor
        · intro hLt
          have hLt' : (ω : O) ^ x < muVal R a := hMuLim ▸ hLt
          have hPc := (nonterminal_limit_cap_exact hR haA E hxLim hLt').2 hNotSG
          have hPW := powerWidthIdx_mul hR haA E hLt'
          rw [hK, ← powerCap, hPc, add_base_eq_mul_div_succ E] at hPW
          change a * (M0 + 1) = nuWidth R a ((ω : O) ^ x) at hPW
          have hEnd := nuWidth_endpoint hR haA E hLt'
          rw [← hPW, ← hMuLim, ← hM_val] at hEnd
          have hMono : nuVal R a (muBase 1 a + 1) ≤ nuVal R a (muVal R a) :=
            (nuVal_le_nuVal_iff hR a1 haA ai (Order.add_one_le_of_lt hLt) le_rfl).2
              (Order.add_one_le_of_lt hLt)
          have hLeLh : nuVal R a (muVal R a) ≤ lhVal a :=
            (nuVal_mem_nuSet hR a1 haA ai le_rfl).1.2
          exact hEnd.le.trans (hMono.trans hLeLh)
        · intro hEq
          have hEq' : (ω : O) ^ x = muVal R a := hMuLim.symm.trans hEq.symm
          obtain ⟨w0, hw0, hlo, hhi⟩ := terminal_limit_root_wall hR haA E hxLim hEq'
          have hw0_eq : w0 = wx := hw0
          rw [hw0_eq] at hlo hhi
          have hvle : nuVal R a ((ω : O) ^ x) ≤ lhVal a :=
            (nuVal_mem_nuSet hR a1 haA ai hEq'.le).1.2
          have hlo' : a * M ≤ terminalCap R a x := by
            rw [hM_val]; exact (Ordinal.mul_div_le wx a).trans hlo
          have hhi' : terminalCap R a x < a * (M + 1) := by
            rw [hM_val, ← add_base_eq_mul_div_succ E]; exact hhi
          have hL1 : v + a * M ≤ lhVal a := by
            have h := (chart_adjunction hR haA E hvle).2 hlo'
            rw [liftChart_mul_base hR haB E, ← hMuLim] at h
            exact h
          have hL2 : lhVal a < v + a * (M + 1) := by
            by_contra hnot
            rw [not_lt] at hnot
            have hnot' : liftChart R a (nuVal R a ((ω : O) ^ x)) (a * (M + 1)) ≤ lhVal a := by
              rw [liftChart_mul_base hR haB E, ← hMuLim]; exact hnot
            exact hhi'.not_ge ((chart_adjunction hR haA E hvle).1 hnot')
          exact ⟨hL1, hL2⟩
      | succ m =>
        -- Subcase 2a-ii: `k = m + 1`, successor power `muBase 1 a = ω ^ ((x + m) + 1)`.
        have hMuSucc : muBase 1 a = (ω : O) ^ ((x + (m : O)) + 1) := by
          rw [hMuEq, hchi, add_zero, Nat.cast_succ, add_assoc]
        have hM_val : M = M0 + 1 + (m : O) := by
          rw [hM_eq, Nat.cast_succ]
          have hrew : wx + a * ((m : O) + 1) = a * (M0 + 1 + (m : O)) := by
            have h1m : (1 : O) + (m : O) = (m : O) + 1 := by exact_mod_cast Nat.add_comm 1 m
            calc wx + a * ((m : O) + 1) = wx + a * (1 + (m : O)) := by rw [h1m]
              _ = (wx + a) + a * (m : O) := by rw [mul_add, mul_one, add_assoc]
              _ = a * (M0 + 1) + a * (m : O) := by rw [add_base_eq_mul_div_succ E]
              _ = a * (M0 + 1 + (m : O)) := by rw [← mul_add]
          rw [hrew, Ordinal.mul_div_cancel _ ap.ne']
        have hlt_x : (ω : O) ^ x < muVal R a := by
          have hx_lt_e : x < (x + (m : O)) + 1 :=
            le_self_add.trans_lt (lt_add_one (x + (m : O)))
          exact ((Ordinal.isNormal_opow one_lt_omega0).strictMono hx_lt_e).trans_le
            (hMuSucc.symm.trans_le hMuLe)
        have hlt_xm : (ω : O) ^ (x + (m : O)) < muVal R a :=
          ((Ordinal.isNormal_opow one_lt_omega0).strictMono (lt_add_one (x + (m : O)))).trans_le
            (hMuSucc.symm.trans_le hMuLe)
        have hPc := (nonterminal_limit_cap_exact hR haA E hxLim hlt_x).2 hNotSG
        have hPW := powerWidthIdx_mul hR haA E hlt_x
        rw [hK, ← powerCap, hPc, add_base_eq_mul_div_succ E] at hPW
        have hWidth : nuWidth R a ((ω : O) ^ (x + (m : O))) = a * M := by
          rw [nuWidth_add_nat_step hR haB E m hlt_xm, ← hPW, ← mul_add, ← hM_val]
        exact succ_power_bounds_of_width hR haB E hMuSucc hWidth
    · -- Subcase 2b: `chi (baseΩ a) x = 1`, so `SuccGrid a wx`, hence `wx = a * M0`.
      have hSG_wx : SuccGrid a wx := hsg_iff.2 hchi
      have hwx_eq : wx = a * M0 := by
        obtain ⟨j, hj⟩ := hSG_wx
        change wx = a * (wx / a)
        rw [hj, Ordinal.mul_div_cancel _ ap.ne']
      have hMuSucc : muBase 1 a = (ω : O) ^ ((x + (k : O)) + 1) := by
        rw [hMuEq, hchi, Nat.cast_add, Nat.cast_one, add_assoc]
      have hM_val : M = M0 + (k : O) := by
        rw [hM_eq, hwx_eq, ← mul_add, Ordinal.mul_div_cancel _ ap.ne']
      have hlt_x : (ω : O) ^ x < muVal R a := by
        have hx_lt_e : x < (x + (k : O)) + 1 :=
          le_self_add.trans_lt (lt_add_one (x + (k : O)))
        exact ((Ordinal.isNormal_opow one_lt_omega0).strictMono hx_lt_e).trans_le
          (hMuSucc.symm.trans_le hMuLe)
      have hlt_xk : (ω : O) ^ (x + (k : O)) < muVal R a :=
        ((Ordinal.isNormal_opow one_lt_omega0).strictMono (lt_add_one (x + (k : O)))).trans_le
          (hMuSucc.symm.trans_le hMuLe)
      have hPc := (nonterminal_limit_cap_exact hR haA E hxLim hlt_x).1 hSG_wx
      have hPW := powerWidthIdx_mul hR haA E hlt_x
      rw [hK, ← powerCap, hPc] at hPW
      change wx = nuWidth R a ((ω : O) ^ x) at hPW
      rw [hwx_eq] at hPW
      have hWidth : nuWidth R a ((ω : O) ^ (x + (k : O))) = a * M := by
        rw [nuWidth_add_nat_step hR haB E k hlt_xk, ← hPW, ← mul_add, ← hM_val]
      exact succ_power_bounds_of_width hR haB E hMuSucc hWidth

/-! ### Section 3: Main Universal Theorems for Every Epsilon `a < BHO` (`a < towerID 1`) -/

private theorem div_eq_of_cell {a q x : O} (ap : 0 < a)
    (hlo : a * q ≤ x) (hhi : x < a * (q + 1)) : x / a = q := by
  have h1 : q ≤ x / a := (Ordinal.mul_le_iff_le_div ap.ne').1 hlo
  have h2 : x / a < q + 1 := (Ordinal.lt_mul_iff_div_lt ap.ne').1 hhi
  exact le_antisymm (Order.lt_add_one_iff.1 h2) h1

/-- **Universal Below-`BHO` Repaired-Wilken vs. Native Wall Grid-Alignment and Dichotomy:**
for **every** epsilon ordinal `a < towerID 1` (`BHO`) and every `R : Rows` presenting `(· ≤ 2)`:
- full `κ` and common-domain `ν` agreement and `muBase 1 a ≤ muVal R a < nextEps a`,
- unconditional `a`-grid lower bound `(trackingPair [] a).total / a ≤ lhVal a / a`,
- exact `μ`-equality equivalences:
  `muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a`,
  `muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a`,
- exact strict-`μ` equivalence:
  `muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a`
  (in particular `muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a`). -/
theorem all_eps_below_BHO_wall_grid_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (haB : a < towerID 1) (E : IsEps a) :
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ ξ ≤ muBase 1 a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    (trackingPair [] a).total / a ≤ lhVal a / a ∧
    (muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a) ∧
    (muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a) ∧
    (muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a) ∧
    (muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a) := by
  obtain ⟨_, _, hK, hKW, hMuLe, hMuLt, hNu, _⟩ := below_BHO_epsilon_bridge hR haB E
  have ap : 0 < a := (one_lt_of_eps E).pos
  obtain ⟨hv_eq, hRepLo, hRepHi, hStrict, hTerm⟩ := below_BHO_wall_cell_alignment hR haB E
  set M := relativeWallIndex a (lambdaOp stdΩ (baseΩ a) a) / a
  set Q := muBase 1 a + M
  have hvM : nuVal R a (muBase 1 a) + a * M = a * Q := by
    rw [hv_eq, ← mul_add]
  have hvM1 : nuVal R a (muBase 1 a) + a * (M + 1) = a * (Q + 1) := by
    rw [hv_eq, ← mul_add, add_assoc]
  rw [hvM] at hRepLo
  rw [hvM1] at hRepHi
  have hRepDiv : (trackingPair [] a).total / a = Q := div_eq_of_cell ap hRepLo hRepHi
  have hRepAddA : (trackingPair [] a).total + a = a * (Q + 1) := by
    rw [add_base_eq_mul_div_succ E, hRepDiv]
  have hDivLe : (trackingPair [] a).total / a ≤ lhVal a / a := by
    rw [hRepDiv]
    rcases hMuLe.lt_or_eq with hLt | hEq
    · have hge := hStrict hLt
      rw [hvM1] at hge
      exact (le_of_lt (lt_add_one Q)).trans ((Ordinal.mul_le_iff_le_div ap.ne').1 hge)
    · have hge := (hTerm hEq.symm).1
      rw [hvM] at hge
      exact (Ordinal.mul_le_iff_le_div ap.ne').1 hge
  have hIffAdd : muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a := by
    rw [hRepAddA]
    constructor
    · intro hEq
      have h := (hTerm hEq).2
      rwa [hvM1] at h
    · intro hLt
      rcases hMuLe.lt_or_eq with hStrictMu | hEqMu
      · have hge := hStrict hStrictMu
        rw [hvM1] at hge
        exact False.elim (hLt.not_ge hge)
      · exact hEqMu.symm
  have hIffDiv : muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a := by
    rw [hRepDiv]
    constructor
    · intro hEq
      obtain ⟨hlo, hhi⟩ := hTerm hEq
      rw [hvM] at hlo
      rw [hvM1] at hhi
      exact div_eq_of_cell ap hlo hhi
    · intro hDivEq
      apply hIffAdd.2
      rw [hRepAddA]
      exact (Ordinal.lt_mul_iff_div_lt ap.ne').2 (hDivEq.symm ▸ lt_add_one Q)
  have hIffStrict : muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a := by
    constructor
    · intro hLt
      rw [hRepAddA, ← hvM1]
      exact hStrict hLt
    · intro hGe
      rcases hMuLe.lt_or_eq with hLt | hEq
      · exact hLt
      · exact False.elim ((hIffAdd.1 hEq.symm).not_ge hGe)
  have hStrictLt : muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a := fun hLt =>
    (lt_add_of_pos_right _ ap).trans_le (hIffStrict.1 hLt)
  exact ⟨hK.trans hKW.symm, hKW, hMuLe, hMuLt, hNu, hDivLe, hIffDiv, hIffAdd, hIffStrict, hStrictLt⟩

/-- Standalone equivalence: for every epsilon `a < BHO`, `muVal R a = muBase 1 a` holds
if and only if the native wall `lhVal a` and the repaired-Wilken wall `(trackingPair [] a).total`
have the same `a`-grid quotient. -/
theorem all_eps_below_BHO_div_eq_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (haB : a < towerID 1) (E : IsEps a) :
    muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a :=
  (all_eps_below_BHO_wall_grid_dichotomy hR haB E).2.2.2.2.2.2.1

/-- **Unconditional Exact Wall Lower Bound on All Zero-`zetaDeg` Successor-`μ` Epsilons Below `BHO`:**
whenever `a < towerID 1` is an epsilon ordinal with `zetaDeg stdΩ a = 0` and
`¬ IsSuccLimit (logend (muBase 1 a))` (covering `Γ₀`, every `svoStep (k + 1)`, every successor-shifted
epsilon, and every `chi = 1` limit anchor with `zetaDeg = 0`), we have
`(trackingPair [] a).total % a = 0` and `(trackingPair [] a).total ≤ lhVal a` unconditionally. -/
theorem all_eps_below_BHO_succ_zero_zeta_wall_le {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (haB : a < towerID 1) (E : IsEps a)
    (hζ : zetaDeg stdΩ a = 0) (hNotLim : ¬ IsSuccLimit (logend (muBase 1 a))) :
    (trackingPair [] a).total % a = 0 ∧ (trackingPair [] a).total ≤ lhVal a := by
  have ap : 0 < a := (one_lt_of_eps E).pos
  obtain ⟨x, k, hxdvd, hxk_ne, hMuEq, _, _, _, hlamEq, _, hlam_lt⟩ :=
    below_BHO_mu_rho_lambda_normal haB E
  obtain ⟨_, hWallSplit, hSG⟩ := below_BHO_repaired_global_wall_split haB E
  have hDivLe := (all_eps_below_BHO_wall_grid_dichotomy hR haB E).2.2.2.2.2.1
  -- Show `relativeWallIndex a (lambdaOp stdΩ (baseΩ a) a) % a = 0`.
  have haxk_lt : a * (x + (k : O)) < nextEps a :=
    (le_self_add.trans_eq hlamEq.symm).trans_lt hlam_lt
  have hax_lt : a * x < nextEps a :=
    (mul_le_mul_right le_self_add a).trans_lt haxk_lt
  have hx_lt : x < nextEps a :=
    (Ordinal.le_mul_right x ap).trans_lt hax_lt
  have hRW_mod : relativeWallIndex a (lambdaOp stdΩ (baseΩ a) a) % a = 0 := by
    rw [hlamEq, hζ, add_zero, mul_add, relativeWallIndex_add_mul_nat E hax_lt k]
    rcases eq_zero_or_pos x with rfl | hx_pos
    · rw [mul_zero, relativeWall_lt_base E ap, zero_add]
      exact Ordinal.mod_eq_zero_of_dvd (dvd_mul_right a (k : O))
    · have hxLim : IsSuccLimit x :=
        ⟨isMin_iff_eq_bot.not.mpr hx_pos.ne', Ordinal.isSuccPrelimit_iff_omega0_dvd.2 hxdvd⟩
      cases k with
      | zero =>
        rw [Nat.cast_zero, mul_zero, add_zero]
        have hchi1 : chi (baseΩ a) x = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (chi_le_one (Ω := baseΩ a) x) with h0 | h1
          · exfalso
            apply hNotLim
            rw [hMuEq, h0, add_zero, Nat.cast_zero, add_zero, mu_log_pow]
            exact hxLim
          · exact h1
        have hsg : SuccGrid a (relativeWallIndex a (a * x)) :=
          (relativeWall_succGrid_iff_chi E (eps_first_sector_bho_inf haB.le) hax_lt).2
            ((chi_mul_base_of_limit E hx_pos hx_lt hxLim).trans hchi1)
        obtain ⟨j, hj⟩ := hsg
        rw [hj]
        exact Ordinal.mod_eq_zero_of_dvd (dvd_mul_right a (j + 1))
      | succ m =>
        have h1m : (1 : O) + (m : O) = (m : O) + 1 := by exact_mod_cast Nat.add_comm 1 m
        have hrew : relativeWallIndex a (a * x) + a * ((m + 1 : ℕ) : O) =
            a * (relativeWallIndex a (a * x) / a + 1 + (m : O)) := by
          rw [Nat.cast_succ, ← h1m, mul_add, mul_one, ← add_assoc,
            add_base_eq_mul_div_succ E, ← mul_add]
        rw [hrew]
        exact Ordinal.mod_eq_zero_of_dvd (dvd_mul_right a _)
  have hLocMod : (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total % a = 0 :=
    hSG.2.2 hRW_mod
  have hTotMod : (trackingPair [] a).total % a = 0 := by
    rw [hWallSplit, Ordinal.mul_add_mod_self, hLocMod]
  have hTotLe : (trackingPair [] a).total ≤ lhVal a := by
    have hsp := Ordinal.div_add_mod (trackingPair [] a).total a
    rw [hTotMod, add_zero] at hsp
    rw [← hsp]
    exact (mul_le_mul_right hDivLe a).trans (Ordinal.mul_div_le (lhVal a) a)
  exact ⟨hTotMod, hTotLe⟩

/-! ### Section 4: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaPlus1 : ONote := ONote.oadd nOne 1 nOne
private def nOmegaSq : ONote := ONote.oadd nTwo 1 ONote.zero
private def nOmegaSqEnd : ONote := ONote.oadd nTwo 1 nTwo
private def nPowOmega : ONote := ONote.oadd nOmega 1 ONote.zero
private def nPowOmegaEnd : ONote := ONote.oadd nOmega 1 nOmegaPlus1
private def nPowOmegaPlus1 : ONote := ONote.oadd nOmegaPlus1 1 ONote.zero
private def nPowOmegaPlus1End : ONote := ONote.oadd nOmegaPlus1 1 (ONote.oadd nOne 1 nTwo)

/-- `< ε₀` kernel check: `endpoint ω = ω + 1`. -/
theorem r1_below_bho_omega :
    endpoint nOmega = nOmegaPlus1 ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus1, by decide⟩ = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ 2) = ω ^ 2 + 2`. -/
theorem r1_below_bho_omega_sq :
    endpoint nOmegaSq = nOmegaSqEnd ∧
      intervalCheck ⟨nOmegaSq, by decide⟩ ⟨nOmegaSqEnd, by decide⟩ = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ ω) = ω ^ ω + ω + 1`. -/
theorem r1_below_bho_pow_omega :
    endpoint nPowOmega = nPowOmegaEnd ∧
      intervalCheck ⟨nPowOmega, by decide⟩ ⟨nPowOmegaEnd, by decide⟩ = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ (ω + 1)) = ω ^ (ω + 1) + ω + 2`. -/
theorem r1_below_bho_pow_omega_succ :
    endpoint nPowOmegaPlus1 = nPowOmegaPlus1End ∧
      intervalCheck ⟨nPowOmegaPlus1, by decide⟩ ⟨nPowOmegaPlus1End, by decide⟩ = true := by decide

end R1CalculatorChecks

end
end LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls

#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.zetaDeg_lt_self_of_isTheta0
#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.below_BHO_mu_rho_lambda_normal
#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.below_BHO_repaired_global_wall_split
#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.below_BHO_wall_cell_alignment
#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.all_eps_below_BHO_wall_grid_dichotomy
#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.all_eps_below_BHO_div_eq_iff
#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.all_eps_below_BHO_succ_zero_zeta_wall_le
#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.r1_below_bho_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.r1_below_bho_omega_sq
#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.r1_below_bho_pow_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls.r1_below_bho_pow_omega_succ
