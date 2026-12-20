import LogicUnity.CrossRepo.WilkenLocationAgreement
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls
import LogicUnity.CrossRepo.WilkenBridgeGlobalSuccAndPostBHOBand
import LogicUnity.CrossRepo.WilkenBridgeFirstBandLimitWalls
import LogicUnity.CrossRepo.HeightStopsBandPowerLaw
import LogicUnity.CrossRepo.RnNodeFaithfulUnitFree
import R1Calculator

/-!
# WILKEN-BRIDGE: Non-Epsilon Principal Band Law, Below-`BHO` Reduction of `ExactWall`
and `κ`-Agreement to Limit Epsilons, Sharpening of A-R2114, and Unconditional
All-Ordinals Wall & `κ` Agreement Below `ε_(ω * 2)`

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`), directly sharpening A-R2114
(`WilkenLocationAgreement.through_second_iff_nonweak`), unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeNonEpsilonReduction

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion (lhVal kappaVal lhVal_add kappaVal_add lhVal_zero kappaVal_zero
  lhVal_eps0 kappaVal_eps0)
open RnCarlsonRow2Recurrence (muVal nuVal)
open DotWilkenHeight (towerID towerID_lt_W nativeChainIndex)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightRichWilkenMuTowerExact (muBase_one_lt_nextEps_of_lt_towerID_one)
open HeightStopsBandPowerLaw (kappaVal_opow_eq_lhVal_mul_opow_sub
  lhVal_opow_eq_lhVal_mul_opow_sub_add)
open RnNodeFaithfulUnitFree (lhVal_omega_opow kappaVal_omega_opow)
open Wilken2021W25Evaluator (repaired_thm336)
open Wilken2021W26PrincipalComponents (eval nu_assignment)
open Wilken2021W31GreedyResolution (floorBase_cover)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W84CorrectedGlobalKappaDepth (rootState blockOf paperGlobalPrincipal)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W99UniformFiniteKappaTail (fixed_nat)
open Wilken2021W102IntrinsicCountableAdditiveCut (intrinsic_additive_cut)
open DotWilkenBridgeEpsilonGridIdentity (first_sector_epsilon_own_index
  first_sector_epsilon_grid_identity eps_first_sector_bho_inf)
open DotWilkenBridgePrincipalGridBound (first_sector_fixed_kappa_eval)
open DotWilkenBridgeNextEpsilonCone (repaired_principal_eval_next_epsilon)
open DotWilkenBridgePaperEnumeration (all_earlier_arith_caps_lt_epsilon_below_BHO)
open DotWilkenBridgeRelativeWallAdd (relativeWallIndex relativeWall_lt_base
  relativeWall_add relativeWall_principal_grid)
open DotWilkenBridgeWeakCycleOrder (WeakCycle)
open WilkenLocation (ExactWall zero_wall second second_eps second_svo through_second_iff_nonweak)
open WilkenBridgeAllEpsBelowBHOWalls (all_eps_below_BHO_wall_grid_dichotomy
  below_BHO_mu_rho_lambda_normal below_BHO_repaired_global_wall_split)
open WilkenBridgeGlobalSuccAndPostBHOBand (global_nextEps_four_way_equivalence)
open WilkenBridgeFirstBandLimitWalls (first_band_repaired_wall_reduction
  sibling_root_full_repaired_comparison)
open HeightChainUpper (host)

noncomputable section
set_option maxHeartbeats 3000000

/-! ### Section 1: Global additive and non-epsilon log recursion for `trackingPair []` on `[0, infOp 1)` -/

private theorem infOp_one_lt_omega1 : infOp (1 : O) < ω₁ :=
  infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0)

private theorem upsilonSeg_eq_zero_of_lt_infOp_one {x : O} (hx : x < infOp 1) :
    upsilonSeg x = (0, 0) :=
  upsilonSeg_eq_zero_iff.2 (hx.trans_eq upsilon_one.symm)

private theorem blockOf_eq_of_lt_infOp_one {x y : O} (hx : x < infOp 1) (hy : y < infOp 1) :
    blockOf x (hx.trans infOp_one_lt_omega1) = blockOf y (hy.trans infOp_one_lt_omega1) := by
  have hx0 := upsilonSeg_eq_zero_of_lt_infOp_one hx
  have hy0 := upsilonSeg_eq_zero_of_lt_infOp_one hy
  have ext : ∀ C D : Block, C.limit = D.limit → C.width = D.width → C = D := by
    rintro ⟨p, q, L, b⟩ ⟨r, s, R, B⟩ h1 h2
    change p = r at h1; change q = s at h2; subst r; subst s; rfl
  exact ext _ _ (by simp [blockOf, hx0, hy0]) (by simp [blockOf, hx0, hy0])

private theorem same_unit_value {C D : Block} (e : C = D) (x y : O) (H : x = y)
    (a : x < infOp C.floor) (b : y < infOp D.floor) :
    localCountableFix (⟨.unit, x, trivial, a.le, a⟩ : State C) =
      localCountableFix (⟨.unit, y, trivial, b.le, b⟩ : State D) := by
  subst y; subst D; rfl

private theorem rootState_cut_eq_globalFix {x y : O} (hx : x < infOp 1) (hyx : y ≤ x) (hy0 : y ≠ 0) :
    localCountableFix ((rootState x (hx.trans infOp_one_lt_omega1)).cut y hyx) =
      globalFix y ((hyx.trans_lt hx).trans infOp_one_lt_omega1) := by
  have hy : y < infOp 1 := hyx.trans_lt hx
  have hxc : x < ω₁ := hx.trans infOp_one_lt_omega1
  have hyc : y < ω₁ := hy.trans infOp_one_lt_omega1
  have hs : y < infOp (blockOf x hxc).floor := hyx.trans_lt (rootState x hxc).inside
  rw [globalFix_unfold hyc hy0]
  exact same_unit_value (blockOf_eq_of_lt_infOp_one hx hy) y y rfl hs (floorBase_cover y)

theorem trackingPair_eq_globalFix {x : O} (hx : x < infOp 1) :
    trackingPair [] x = globalFix x (hx.trans infOp_one_lt_omega1) := by
  simp [trackingPair, hx.trans infOp_one_lt_omega1]

theorem trackingPair_zero : trackingPair [] 0 = (0, 0) := by
  have h0 : (0 : O) < infOp 1 := (one_lt_of_eps (opow_infOp (.inl rfl))).pos
  rw [trackingPair_eq_globalFix h0, globalFix.eq_def, dif_pos rfl]

theorem fixedOps_kappa_zero : fixedOps.kappa [] 0 = 0 := by
  change (trackingPair [] 0).1 = 0
  rw [trackingPair_zero]

theorem trackingPair_one : trackingPair [] 1 = (1, 0) := by
  have h1 : (1 : O) < infOp 1 := one_lt_of_eps (opow_infOp (.inl rfl))
  rw [trackingPair_eq_globalFix h1, globalFix_unfold _ one_ne_zero, localCountableFix]
  simpa using fixed_nat _ 1 (rootState 1 (h1.trans infOp_one_lt_omega1)) (by simp [rootState])

theorem fixedOps_kappa_one : fixedOps.kappa [] 1 = 1 := by
  change (trackingPair [] 1).1 = 1
  rw [trackingPair_one]

theorem exactWall_one : ExactWall 1 := by
  unfold ExactWall
  have h1 : lhVal 1 = 1 := by
    have := lhVal_omega_opow (by simp [epsilon_pos 0] : (0 : O) < ε₀)
    simpa [opow_zero, lhVal_zero] using this
  rw [h1, trackingPair_one]; simp [Pair.total]

/-- Global additive split for `trackingPair []` on all nonzero non-principal ordinals `< infOp 1`. -/
theorem trackingPair_add_split {x : O} (hx : x < infOp 1) (hz : x ≠ 0) (hnp : ¬ IsAddPrincipal x) :
    let g := (ω : O) ^ log ω x
    let d := x - g
    g < x ∧ d < x ∧ g + d = x ∧
    fixedOps.kappa [] x = (trackingPair [] g).total + fixedOps.kappa [] d ∧
    (trackingPair [] x).total = (trackingPair [] g).total + (trackingPair [] d).total := by
  intro g d
  have hxc : x < ω₁ := hx.trans infOp_one_lt_omega1
  let s := rootState x hxc
  let K := chosenCut s hz hnp
  obtain ⟨hg, hd⟩ := intrinsic_additive_cut s hz hnp
  have hg_eq : K.g = g := hg
  have hd_eq : K.d = d := hd
  have hsum : g + d = x := by rw [← hg_eq, ← hd_eq]; exact K.sum_eq
  have hg_ne : g ≠ 0 := (opow_pos _ omega0_pos).ne'
  have hg_lt : g < x := lt_of_le_of_ne (hg_eq ▸ K.gle) fun h =>
    hnp ⟨h ▸ isPrincipal_add_omega0_opow (log ω x), hz⟩
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hsum
    exact hg_lt.ne hsum
  have hd_lt : d < x := by
    refine lt_of_le_of_ne (hd_eq ▸ K.dle) fun h => ?_
    have h1 : g + x = x := by simpa [h] using hsum
    have hx_lt : x < (ω : O) ^ (log ω x + 1) := lt_opow_succ_log_self one_lt_omega0 x
    have hgn : ∀ n : ℕ, g * (n : O) ≤ x := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Nat.cast_succ, mul_add_one]
        have : g * (n : O) + g ≤ x + g := add_le_add_left ihn g
        -- Better: `g + g * n = g * (1 + n)`!
        have hstep : g + g * (n : O) ≤ g + x := add_le_add_right ihn g
        rw [h1] at hstep
        have h1n : (1 : O) + (n : O) = (n : O) + 1 := by exact_mod_cast Nat.add_comm 1 n
        calc g * (n : O) + g = g * ((n : O) + 1) := (mul_add_one g _).symm
          _ = g * ((1 : O) + (n : O)) := by rw [h1n]
          _ = g + g * (n : O) := by rw [mul_add, mul_one]
          _ ≤ x := hstep
    have hgw : g * ω ≤ x := by
      rw [← Ordinal.iSup_natCast, Ordinal.mul_iSup]
      exact ciSup_le hgn
    have hgw_eq : g * ω = (ω : O) ^ (log ω x + 1) := by rw [opow_add, opow_one]
    exact hx_lt.not_ge (hgw_eq ▸ hgw)
  have hG : localCountableFix (s.cut K.g K.gle) = trackingPair [] g := by
    rw [trackingPair_eq_globalFix (hg_lt.trans hx)]
    have := rootState_cut_eq_globalFix hx K.gle (hg_eq ▸ hg_ne)
    simpa [s, hg_eq] using this
  have hD : localCountableFix (s.cut K.d K.dle) = trackingPair [] d := by
    rw [trackingPair_eq_globalFix (hd_lt.trans hx)]
    have := rootState_cut_eq_globalFix hx K.dle (hd_eq ▸ hd_ne)
    simpa [s, hd_eq] using this
  have hpair : trackingPair [] x =
      ((trackingPair [] g).total + (trackingPair [] d).1, (trackingPair [] d).2) := by
    rw [trackingPair_eq_globalFix hx, globalFix_unfold hxc hz, localCountableFix,
      fixed_sum _ s hz hnp]
    change ((localCountableFix (s.cut K.g K.gle)).total + (localCountableFix (s.cut K.d K.dle)).1,
      (localCountableFix (s.cut K.d K.dle)).2) = _
    rw [hG, hD]
  refine ⟨hg_lt, hd_lt, hsum, ?_, ?_⟩
  · change (trackingPair [] x).1 = (trackingPair [] g).total + (trackingPair [] d).1
    rw [hpair]
  · rw [hpair, Pair.total, Pair.total, add_assoc]

/-- Global log split for `trackingPair []` on all non-epsilon additively principal ordinals
`1 < x < infOp 1`. -/
theorem trackingPair_non_eps_principal_split {x : O} (hx : x < infOp 1)
    (hp : IsAddPrincipal x) (hx1 : 1 < x) (hne : ¬ IsEps x) :
    (trackingPair [] x).total = fixedOps.kappa [] x + (trackingPair [] (log ω x)).total := by
  have hxc : x < ω₁ := hx.trans infOp_one_lt_omega1
  let s := rootState x hxc
  have hseg : upsilonSeg x = (0, 0) := upsilonSeg_eq_zero_of_lt_infOp_one hx
  have hbase : s.stack.base = 1 := by
    simp [s, rootState, Stack.base, Block.floor, blockOf, hseg, upsilon_zero]
  have hup : s.stack.base < s.x := by change s.stack.base < x; rw [hbase]; exact hx1
  have hlog_eq : log ω (s.x / s.stack.base) = log ω x := by
    change log ω (x / s.stack.base) = log ω x
    rw [hbase, Ordinal.div_one]
  have hlog_lt : log ω x < x := by
    obtain ⟨γ, rfl⟩ := principal_eq_opow hp.1 hp.2
    rw [log_opow one_lt_omega0]
    exact lt_of_le_of_ne (Ordinal.right_le_opow γ one_lt_omega0) fun h => hne (by
      change (ω : O) ^ ((ω : O) ^ γ) = (ω : O) ^ γ
      rw [← h]; exact h.symm)
  have hlog_ne : log ω x ≠ 0 := by
    intro h0
    obtain ⟨γ, rfl⟩ := principal_eq_opow hp.1 hp.2
    rw [log_opow one_lt_omega0] at h0
    subst h0
    rw [opow_zero] at hx1
    exact lt_irrefl 1 hx1
  have hpair : trackingPair [] x =
      (fixedOps.kappa [] x, (trackingPair [] (log ω x)).total) := by
    rw [trackingPair_eq_globalFix hx, globalFix_unfold hxc hp.2, localCountableFix,
      fixed_log _ s hp hup hne]
    have h1 : first s (principalκ s) = fixedOps.kappa [] x := by
      rw [first, if_pos ⟨by simp [s, rootState, Stack.fullRefs, Stack.refs, blockOf, hseg, segPrefix], hp⟩,
        fixed_kappa_global x hxc hp]
      rfl
    have hcut : localCountableFix (s.cut (log ω (s.x / s.stack.base))
        (by rw [hlog_eq]; exact hlog_lt.le)) = trackingPair [] (log ω x) := by
      rw [trackingPair_eq_globalFix (hlog_lt.trans hx)]
      have := rootState_cut_eq_globalFix hx (hlog_eq ▸ hlog_lt.le) (hlog_eq ▸ hlog_ne)
      simpa [s, hlog_eq] using this
    exact Prod.ext h1 (congrArg Pair.total hcut)
  rw [hpair, Pair.total]

/-! ### Section 2: Unconditional `ExactWall` and `κ`-agreement on all ordinals `≤ ε₀` -/

private theorem towerID_one_isEps : IsEps (towerID 1) := by
  rw [DotWilkenHeight.towerID_eq_thetaSup]
  exact HeightTowerLocChains.isEps_thetaSup 1

private theorem towerID_one_lt_A : towerID 1 < A :=
  (towerID_lt_W 1).trans_eq HeightChainUpper.answer.symm

private theorem eps0_lt_towerID_one : (ε₀ : O) < towerID 1 := by
  have h0u : (0 : O) < RnQ2DirectUpper.unit :=
    (epsilon_pos 0).trans_le (((veblen_right_strictMono 1).monotone zero_le).trans_eq
      RnQ2DirectUpper.unit_epsilon_fixed)
  have h1 : (ε₀ : O) < RnQ2DirectUpper.unit :=
    ((veblen_right_strictMono 1) h0u).trans_eq RnQ2DirectUpper.unit_epsilon_fixed
  have h2 : RnQ2DirectUpper.unit < Γ₀ :=
    DotWilkenBridgeFirstBandTails.first_veblen_lt_gamma
  have h3 : (Γ₀ : O) < towerID 1 :=
    DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸
      DotWilkenBridgeBHOArithmeticDonors.donor_lt_BHO 2
  exact h1.trans (h2.trans h3)

private theorem eps0_lt_infOp_one : (ε₀ : O) < infOp 1 :=
  eps0_lt_towerID_one.trans (eps_first_sector_bho_inf le_rfl)

private theorem lt_A_of_le_BHO {x : O} (hx : x ≤ towerID 1) : x < A :=
  hx.trans_lt towerID_one_lt_A

private theorem lt_infOp_one_of_le_BHO {x : O} (hx : x ≤ towerID 1) : x < infOp 1 :=
  hx.trans_lt (eps_first_sector_bho_inf le_rfl)

theorem fixedOps_kappa_below_eps0 {x : O} (hp : IsAddPrincipal x) (hx : x < ε₀) :
    fixedOps.kappa [] x = x := by
  have hxI : x < infOp 1 := hx.trans eps0_lt_infOp_one
  rw [first_sector_fixed_kappa_eval hp hxI]
  rcases eq_or_lt_of_le (Order.one_le_iff_pos.2 hp.2.bot_lt) with rfl | hx1
  · have h1 := fixedOps_kappa_one
    rw [first_sector_fixed_kappa_eval hp hxI] at h1
    exact h1
  · have hf : tsBase 1 x = [x] :=
      tsBase_below_eps (.inl rfl) x hp hx1.le hxI fun e he _ =>
        hx.trans_le (epsilon_zero_le_of_omega0_opow_le he.le)
    have hseg := upsilonSeg_eq_zero_of_lt_infOp_one hxI
    have htx : tsExt x = [x] := by
      simpa [segPrefix, upsilon_zero, hf] using tsExt_eq_base hseg (.inl rfl)
    exact htx ▸ repaired_thm336.2.2.1 x hp

theorem kappaVal_one_eq_one {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R 1 = 1 := by
  have h1A : (1 : O) < A :=
    (one_lt_of_eps (omega0_opow_epsilon 0)).trans (lt_A_of_le_BHO eps0_lt_towerID_one.le)
  have hle := RnKappaRecursion.kappaVal_le_lhVal hR h1A
  have hge := RnKappaRecursion.le_kappaVal hR h1A
  have hlh1 : lhVal 1 = 1 := by
    simpa [opow_zero, lhVal_zero] using lhVal_omega_opow (epsilon_pos 0)
  exact le_antisymm (hle.trans_eq hlh1) hge

theorem kappaVal_principal_below_eps0 {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (hp : IsAddPrincipal x) (hx : x < ε₀) :
    kappaVal R x = x := by
  obtain ⟨γ, rfl⟩ := principal_eq_opow hp.1 hp.2
  rcases eq_zero_or_pos γ with rfl | hγ0
  · rw [opow_zero]; exact kappaVal_one_eq_one hR
  · have hγ : γ < ε₀ := lt_of_le_of_lt (Ordinal.right_le_opow γ one_lt_omega0) hx
    exact kappaVal_omega_opow hR hγ0 hγ

/-- Every ordinal strictly below `ε₀` satisfies both `ExactWall` and exact `κ`-agreement. -/
theorem exactWall_and_kappa_below_eps0 {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ x < (ε₀ : O), ExactWall x ∧ kappaVal R x = fixedOps.kappa [] x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx
    rcases eq_zero_or_pos x with rfl | hxpos
    · exact ⟨zero_wall, by rw [kappaVal_zero hR, fixedOps_kappa_zero]⟩
    have hxI : x < infOp 1 := hx.trans eps0_lt_infOp_one
    have hxA : x < A := lt_A_of_le_BHO (hx.trans eps0_lt_towerID_one).le
    by_cases hp : IsAddPrincipal x
    · have hk : kappaVal R x = fixedOps.kappa [] x := by
        rw [kappaVal_principal_below_eps0 hR hp hx, fixedOps_kappa_below_eps0 hp hx]
      rcases eq_or_lt_of_le (Order.one_le_iff_pos.2 hxpos) with rfl | hx1
      · exact ⟨exactWall_one, hk⟩
      · have hne : ¬ IsEps x := fun he => hx.not_ge (epsilon_zero_le_of_omega0_opow_le he.le)
        obtain ⟨γ, rfl⟩ := principal_eq_opow hp.1 hp.2
        have hγ_lt : γ < (ω : O) ^ γ :=
          lt_of_le_of_ne (Ordinal.right_le_opow γ one_lt_omega0) fun h => hne (by
            change (ω : O) ^ ((ω : O) ^ γ) = (ω : O) ^ γ
            rw [← h]; exact h.symm)
        have hγ_eps : γ < ε₀ := hγ_lt.trans hx
        have hih := (ih γ hγ_lt hγ_eps).1
        refine ⟨?_, hk⟩
        unfold ExactWall
        rw [lhVal_omega_opow hγ_eps, trackingPair_non_eps_principal_split hxI hp hx1 hne,
          log_opow one_lt_omega0, fixedOps_kappa_below_eps0 hp hx, hih]
    · obtain ⟨hg_lt, hd_lt, hsum, hkap, htot⟩ := trackingPair_add_split hxI hxpos.ne' hp
      set g := (ω : O) ^ log ω x
      set d := x - g
      have hihg := ih g hg_lt (hg_lt.trans hx)
      have hihd := ih d hd_lt (hd_lt.trans hx)
      have hgA : g < A := hg_lt.trans hxA
      have hdA : d < A := hd_lt.trans hxA
      have hdpos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := le_antisymm (not_lt.1 h0) zero_le
        rw [hd0, add_zero] at hsum
        exact hg_lt.ne hsum
      refine ⟨?_, ?_⟩
      · unfold ExactWall
        rw [← hsum, lhVal_add hgA hdA, hsum, htot, hihg.1, hihd.1]
      · rw [← hsum, kappaVal_add hR hgA hdA hdpos, hsum, hkap, hihg.1, hihd.2]

theorem exactWall_and_kappa_eps0 {R : Rows} (hR : presents (· ≤ 2) false R) :
    ExactWall ε₀ ∧ kappaVal R ε₀ = fixedOps.kappa [] ε₀ := by
  have he0 : IsEps (ε₀ : O) := omega0_opow_epsilon 0
  have hk : fixedOps.kappa [] ε₀ = ε₀ :=
    first_sector_epsilon_grid_identity he0 eps0_lt_towerID_one.le
  have hred := first_band_repaired_wall_reduction (η := 0) (by
    exact (epsilon_pos 0).trans_le
      (((veblen_right_strictMono 1).monotone zero_le).trans_eq
        RnQ2DirectUpper.unit_epsilon_fixed))
  have hlog0 : logend (0 : O) = 0 := by simp [logend]
  have ht0 : (trackingPair [] 0).total = 0 := by rw [trackingPair_zero]; simp [Pair.total]
  rw [hlog0, ht0, add_zero] at hred
  refine ⟨?_, ?_⟩
  · unfold ExactWall
    rw [lhVal_eps0, hred]
  · rw [kappaVal_eps0 hR, hk]

/-! ### Section 3: Wilken non-epsilon principal band power law below `BHO` -/

private theorem singleton_ts_root_local {a : O} (A : IsEps a) (H : a ≤ towerID 1) :
    tsBase 1 a = [a] := by
  have I := eps_first_sector_bho_inf H
  have E := first_sector_epsilon_own_index A H
  have Z := upsilonSeg_eq_zero_of_lt_infOp_one I
  simpa [tsExt, Z, upsilon_zero, tsBase] using E

private theorem singleton_mult_ts_base_above_eps {a b : O} (A : IsEps a)
    (P : IsAddPrincipal b) (M : IsMultPrincipal b) (L : a < b)
    (I : b < infOp a) (B : b ≤ nextEps a) : tsBase a b = [b] := by
  have st := lemma_3_21_mult (.inr A) P M L I
  have f : ∀ (s : List O) (x : O), MultPath a s x → x = b → s = [b] := by
    intro s x H
    cases H with
    | first _ _ _ => rintro rfl; rfl
    | step prev e lt _ _ _ =>
      rintro rfl
      have root : ∀ s x, MultPath a s x → a < x := by
        intro s x h
        induction h with
        | first lt => exact lt
        | step _ _ lt _ _ _ ih => exact ih.trans lt
      exact ((nextEps_le_of_lt_eps (root _ _ prev) e).trans_lt lt).not_ge B |>.elim
  exact f _ _ st rfl

private theorem nextEps_lt_infOp_one_of_lt_BHO {a : O} (haB : a < towerID 1) :
    nextEps a < infOp 1 := by
  have hle : nextEps a ≤ towerID 1 := nextEps_le_of_lt_eps haB towerID_one_isEps
  exact hle.trans_lt (eps_first_sector_bho_inf le_rfl)

private theorem tsBase_one_pair_eq {a b : O} (A : IsEps a) (haB : a < towerID 1)
    (P : IsAddPrincipal b) (b1 : 1 < b) (M : b ≤ muBase 1 a) :
    tsBase 1 (a * b) = [a, b] := by
  have hμlt : muBase 1 a < nextEps a := muBase_one_lt_nextEps_of_lt_towerID_one A haB
  have hblt : b < nextEps a := M.trans_lt hμlt
  have hev : eval [a, b] = a * b :=
    repaired_principal_eval_next_epsilon A haB.le P b1 M hblt.le
  have hai : a < infOp 1 := eps_first_sector_bho_inf haB.le
  have hbi : b < infOp 1 := hblt.trans (nextEps_lt_infOp_one_of_lt_BHO haB)
  have habi : a * b < infOp 1 := (epsMult₁₉ (opow_infOp (.inl rfl))).1 hai hbi
  have hR : IsLamRS 0 [a] := by
    refine ⟨.inl rfl, 0, [a], rfl, .inr ⟨a, ?_⟩⟩
    simpa [upsilon_zero] using (RefEnd.first (one_lt_of_eps A) A hai)
  have hC : b ≤ segmentMu a := (segmentMu_one_of (one_lt_of_eps A) hai).symm ▸ M
  have hTS : IsLamTS 0 ([a] ++ [b]) := ⟨.inl rfl, b, P, .inr ⟨[], a, rfl, hR, b1, hC⟩⟩
  have hExt : tsExt (a * b) = [a, b] := by
    rw [← hev]
    exact nu_assignment hTS
  have hZ := upsilonSeg_eq_zero_of_lt_infOp_one habi
  simpa [tsExt, hZ, upsilon_zero, tsBase] using hExt

private theorem opow_lt_nextEps_local {a γ : O} (hγ : γ < nextEps a) :
    (ω : O) ^ γ < nextEps a :=
  ((isNormal_opow one_lt_omega0).strictMono hγ).trans_eq (nextEps_isEps a)

private theorem dvd_add_of_dvd_right {q u v : O} (pq : IsPrincipal (· + ·) q)
    (q0 : q ≠ 0) (v0 : v ≠ 0) (dv : q ∣ v) : q ∣ u + v := by
  obtain ⟨r, hr⟩ := dv
  have hr0 : r ≠ 0 := fun h => v0 (by rw [hr, h, mul_zero])
  have h1 : q * (u / q) + u % q = u := Ordinal.div_add_mod u q
  have hmod : u % q < q := Ordinal.mod_lt u q0
  have hqr : q ≤ q * r := by
    simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_ne_zero.2 hr0) q
  have habs : u % q + q * r = q * r := by
    have hq_abs : u % q + q = q := by
      rcases eq_zero_or_pos (u % q) with h0 | _
      · rw [h0, zero_add]
      · exact isPrincipal_add_iff_add_left_eq_self.1 pq (u % q) hmod
    have hr1 : 1 + (r - 1) = r := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.2 hr0)
    calc u % q + q * r = u % q + q * (1 + (r - 1)) := by rw [hr1]
      _ = (u % q + q) + q * (r - 1) := by rw [mul_add, mul_one, add_assoc]
      _ = q + q * (r - 1) := by rw [hq_abs]
      _ = q * (1 + (r - 1)) := by rw [mul_add, mul_one]
      _ = q * r := by rw [hr1]
  refine ⟨u / q + r, ?_⟩
  calc u + v = (q * (u / q) + u % q) + q * r := by rw [h1, hr]
    _ = q * (u / q) + (u % q + q * r) := by rw [add_assoc]
    _ = q * (u / q) + q * r := by rw [habs]
    _ = q * (u / q + r) := by rw [← mul_add]

private theorem add_principal_cut {q x : O} (q0 : q ≠ 0) :
    ∃ u v : O, u + v = x ∧ q ∣ u ∧ v < q :=
  ⟨q * (x / q), x % q, Ordinal.div_add_mod x q, dvd_mul_right q (x / q), Ordinal.mod_lt x q0⟩

/-- **Wilken Non-Epsilon Principal Tracking-Sequence Law Below `BHO`:**
for every epsilon ordinal `a < towerID 1` (`BHO`) and every `0 < δ < nextEps a`,
`tsBase 1 (a * muBase 1 a * ω ^ δ) = [a * ω ^ δ]`. -/
theorem tsBase_one_eps_mul_mu_opow {a : O} (A : IsEps a) (haB : a < towerID 1) :
    ∀ δ : O, 0 < δ → δ < nextEps a →
      tsBase 1 (a * muBase 1 a * (ω : O) ^ δ) = [a * (ω : O) ^ δ] := by
  set μ := muBase 1 a
  have hμP : IsAddPrincipal μ := muBase_principal 1 a
  obtain ⟨m, hm⟩ := principal_eq_opow hμP.1 hμP.2
  have hμ_lt : μ < nextEps a := muBase_one_lt_nextEps_of_lt_towerID_one A haB
  have hneI : nextEps a < infOp 1 := nextEps_lt_infOp_one_of_lt_BHO haB
  have hneM : IsMultPrincipal (nextEps a) := epsMult₁₉ (nextEps_isEps a)
  have ha_lt_ne : a < nextEps a := lt_nextEps a
  have ha1 : (1 : O) < a := one_lt_of_eps A
  have ha0 : (0 : O) < a := zero_lt_one.trans ha1
  have ham_lt : a * μ < nextEps a := hneM.1 ha_lt_ne hμ_lt
  have ham_eq : a * μ = (ω : O) ^ (a + m) := by rw [← hm, opow_add, A]
  intro δ
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro hδ0 hδlt
    have hc_lt : (ω : O) ^ δ < nextEps a := opow_lt_nextEps_local hδlt
    have hy_lt : a * μ * (ω : O) ^ δ < nextEps a := hneM.1 ham_lt hc_lt
    have hyI : a * μ * (ω : O) ^ δ < infOp 1 := hy_lt.trans hneI
    have hx_lt : a * (ω : O) ^ δ < nextEps a := hneM.1 ha_lt_ne hc_lt
    -- Split `δ` into `lastSplit δ = (δ₁, δ₂)`
    have hs := lastSplit_spec hδ0.ne'
    set δ₁ := (lastSplit δ).1
    set δ₂ := (lastSplit δ).2
    have hsplit : δ₁ + δ₂ = δ := hs.1.symm
    have hδ₂P : IsPrincipal (· + ·) δ₂ := hs.2.1
    have hδ₂0 : δ₂ ≠ 0 := hs.2.2.1
    have hδ₂_dvd : δ₂ ∣ δ₁ := hs.2.2.2
    rcases eq_zero_or_pos δ₁ with hδ₁0 | hδ₁pos
    · -- Case 1: `δ₁ = 0`, so `δ` is additively principal and `c := ω ^ δ` is multiplicatively principal.
      have hδP : IsPrincipal (· + ·) δ := by
        have hEq : δ₂ = δ := by rw [← hsplit, hδ₁0, zero_add]
        exact hEq ▸ hδ₂P
      set c := (ω : O) ^ δ
      have hcP : IsAddPrincipal c := ⟨isPrincipal_add_omega0_opow δ, (opow_pos δ omega0_pos).ne'⟩
      have hc1 : (1 : O) < c := by
        rw [← opow_zero (ω : O)]; exact (isNormal_opow one_lt_omega0).strictMono hδ0
      have hcM : IsMultPrincipal c := ⟨by
        have := Ordinal.isPrincipal_mul_omega0_opow_opow (log ω δ)
        have hlogδ : (ω : O) ^ log ω δ = δ := by
          obtain ⟨e, he⟩ := principal_eq_opow hδP hδ0.ne'
          rw [← he, log_opow one_lt_omega0]
        rwa [hlogδ] at this, hc1⟩
      by_cases hbig : a * μ < c
      · -- Subcase 1a: `a * μ < c`, so `a * μ * c = c = a * c` is multiplicatively principal!
        have ham_pos : 0 < a * μ := mul_pos ha0 hμP.2.bot_lt
        have hy_eq_c : a * μ * c = c := mul_absorb hcM ham_pos hbig
        have ha_lt_c : a < c :=
          (le_mul_of_one_le_right zero_le (Order.one_le_iff_pos.2 hμP.2.bot_lt)).trans_lt hbig
        have hx_eq_c : a * c = c := mul_absorb hcM ha0 ha_lt_c
        rw [hy_eq_c, hx_eq_c]
        have hμ_lt_c : μ < c :=
          (le_mul_of_one_le_left zero_le ha1.le).trans_lt hbig
        have M := lemma_3_21_mult (.inl rfl : IsE1 (1 : O)) hcP hcM hc1 (hc_lt.trans hneI)
        have res : ∀ s : List O, MultPath 1 s c → tsBase 1 c = [c] := fun s hp =>
          match hp with
          | MultPath.first _ E _ => E
          | @MultPath.step _ _ b_prev _ _ ep bc cover _ _ => by
            rcases lt_trichotomy b_prev a with hlt | hEq | hgt
            · exact (((all_earlier_arith_caps_lt_epsilon_below_BHO ep A hlt haB.le).1.trans
                ha_lt_c).not_ge cover).elim
            · rw [hEq] at cover; exact (hμ_lt_c.not_ge cover).elim
            · exact (hc_lt.not_ge (nextEps_le_of_lt_eps hgt ep |>.trans bc.le)).elim
        exact res _ M
      · -- Subcase 1b: `c ≤ a * μ`. Cut `a + m = u + v` with `δ ∣ u` and `v < δ`.
        push Not at hbig
        obtain ⟨u, v, huv, hdu, hvlt⟩ := add_principal_cut hδ0.ne' (x := a + m)
        have hlog_eq : (a + m) + δ = u + δ := by
          rw [← huv, add_assoc]
          congr 1
          rcases eq_zero_or_pos v with rfl | _
          · rw [zero_add]
          · exact isPrincipal_add_iff_add_left_eq_self.1 hδP v hvlt
        have hy_rew : a * μ * c = (ω : O) ^ u * c := by
          rw [ham_eq, ← opow_add, hlog_eq, opow_add]
        have hu_pos : 0 < u := by
          by_contra h0
          have hu0 : u = 0 := le_antisymm (not_lt.1 h0) zero_le
          rw [hu0, zero_add] at huv
          have hlt : a * μ < c := by
            rw [ham_eq, ← huv]
            exact (isNormal_opow one_lt_omega0).strictMono hvlt
          exact hlt.not_ge hbig
        have ha_le_u : a ≤ u := by
          by_contra hlt
          push Not at hlt
          -- Since `a` is an epsilon, `a ≤ a + m = u + v`. If `u < a` then `a ≤ v < δ`,
          -- so `a < δ`, and `a` is additively principal, wait: `u < a` and `δ ∣ u` with `0 < u`
          -- implies `δ ≤ u < a`, so `v < δ < a`, hence `u + v < a ≤ a + m`, contradiction!
          have hδ_le_u : δ ≤ u := Ordinal.le_of_dvd hu_pos.ne' hdu
          have hv_lt_a : v < a := hvlt.trans (hδ_le_u.trans_lt hlt)
          have huv_lt_a : u + v < a := principal_of_eps A hlt hv_lt_a
          rw [huv] at huv_lt_a
          exact huv_lt_a.not_ge le_self_add
        have hwuP : IsAddPrincipal ((ω : O) ^ u) :=
          ⟨isPrincipal_add_omega0_opow u, (opow_pos u omega0_pos).ne'⟩
        have hwu1 : (1 : O) < (ω : O) ^ u :=
          ha1.trans_le (A ▸ (isNormal_opow one_lt_omega0).monotone ha_le_u)
        have hfac : tsBase 1 ((ω : O) ^ u * c) = tsJoin 1 c (tsBase 1 ((ω : O) ^ u)) := by
          have hdlog : δ ∣ log ω ((ω : O) ^ u) := by rwa [log_opow one_lt_omega0]
          exact tsBase_mul_factor (.inl rfl : IsE1 (1 : O)) hwuP hwu1 hδP hδ0.ne' hdlog
            (hy_rew ▸ hyI)
        rw [hy_rew, hfac]
        -- Helper: `tsCandidate a c = [a * c]`
        have hcand_ac : tsCandidate a c = [a * c] := by
          unfold tsCandidate
          split
          · rename_i hac
            have hcI_a : c < infOp a := by
              have hai := eps_first_sector_bho_inf haB.le
              rw [infOp_eq_of_mem_Ico (.inl rfl) (.inr A) ha1.le hai]
              exact hc_lt.trans hneI
            rw [← tsBase_mult (.inr A) hcM hac hcI_a,
              singleton_mult_ts_base_above_eps A hcP hcM hac hcI_a hc_lt.le,
              mul_absorb hcM ha0 hac]
          · rfl
        rcases ha_le_u.eq_or_lt with rfl | ha_lt_u
        · -- `u = a`, so `a + m = a + v` with `v < δ`, hence `m ≤ v < δ`, hence `μ < c`!
          rw [A, singleton_ts_root_local A haB.le]
          have hm_lt_δ : m < δ := by
            have hmv : m ≤ v := by
              have := congrArg (fun z => z - a) huv
              simp only [Ordinal.add_sub_cancel] at this
              exact this.symm.le
            exact hmv.trans_lt hvlt
          have hμ_lt_c : μ < c := by
            rw [← hm]; exact (isNormal_opow one_lt_omega0).strictMono hm_lt_δ
          rw [tsJoin_neg (y := a) (r := []) rfl (fun h => hμ_lt_c.not_ge h.2.2),
            tsInsertRev.eq_2, hcand_ac]
        · -- `a < u`, so `u = a + u'` with `0 < u' ≤ m`, `b := ω ^ u'`, `1 < b ≤ μ`
          set u' := u - a
          have hu_eq : a + u' = u := Ordinal.add_sub_cancel_of_le ha_lt_u.le
          have hu'0 : 0 < u' := by
            by_contra h0
            have hz : u' = 0 := le_antisymm (not_lt.1 h0) zero_le
            rw [hz, add_zero] at hu_eq
            exact ha_lt_u.ne hu_eq
          have hu'_le_m : u' ≤ m := by
            have hle : a + u' ≤ a + m := by rw [hu_eq, ← huv]; exact le_self_add
            exact (add_le_add_iff_left a).1 hle
          set b := (ω : O) ^ u'
          have hbP : IsAddPrincipal b :=
            ⟨isPrincipal_add_omega0_opow u', (opow_pos u' omega0_pos).ne'⟩
          have hb1 : (1 : O) < b := by
            rw [← opow_zero (ω : O)]; exact (isNormal_opow one_lt_omega0).strictMono hu'0
          have hb_le_μ : b ≤ μ := by
            rw [← hm]; exact (isNormal_opow one_lt_omega0).monotone hu'_le_m
          have hwu_eq : (ω : O) ^ u = a * b := by
            rw [← hu_eq, opow_add, A]
          rw [hwu_eq, tsBase_one_pair_eq A haB hbP hb1 hb_le_μ]
          -- Show `¬ (IsEps b ∧ a < b ∧ c ≤ muBase 1 b)`
          have hnot_join : ¬ (IsEps b ∧ [a].headD 1 < b ∧ c ≤ muBase 1 b) := by
            intro h
            have hlt_ne : b < nextEps a := hb_le_μ.trans_lt hμ_lt
            have ha_lt_b : a < b := h.2.1
            exact hlt_ne.not_ge (nextEps_le_of_lt_eps ha_lt_b h.1)
          rw [tsJoin_neg (y := b) (r := [a]) rfl hnot_join, tsInsertRev.eq_3]
          -- Show `δ ≤ u'`, hence `c ≤ b`, so `tsCandidate b c = [b * c]`
          have hδ_le_u' : δ ≤ u' := by
            -- `δ ∣ u` and `u = a + u'`; if `u' < δ`, then `u = a + u'` with `u' < δ`
            -- Wait: if `u' < δ`:
            -- If `δ ≤ a`: then `δ ∣ a` (since `a` is an epsilon!), so `u % δ = (a + u') % δ = u' ≠ 0`,
            -- contradicting `δ ∣ u`!
            -- If `a < δ`: then `a + u' < δ` (since `δ` is additively principal!), contradicting `δ ≤ u`!
            by_contra hlt
            push Not at hlt
            rcases le_or_gt δ a with hδa | haδ
            · have hd_a : δ ∣ a := by
                obtain ⟨e, he⟩ := principal_eq_opow hδP hδ0.ne'
                have hea : e ≤ a := by
                  rw [← A] at hδa; exact (opow_le_opow_iff_right one_lt_omega0).1 (he.symm ▸ hδa)
                refine ⟨(ω : O) ^ (a - e), ?_⟩
                rw [← he, ← opow_add, Ordinal.add_sub_cancel_of_le hea, A]
              obtain ⟨k, hk⟩ := hd_a
              have hmod : (a + u') % δ = u' := by
                rw [hk, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hlt]
              rw [hu_eq, Ordinal.mod_eq_zero_of_dvd hdu] at hmod
              exact hu'0.ne' hmod.symm
            · have hu_lt_δ : u < δ := by
                rw [← hu_eq]; exact hδP haδ hlt
              exact hu_lt_δ.not_ge (Ordinal.le_of_dvd hu_pos.ne' hdu)
          have hc_le_b : c ≤ b := (isNormal_opow one_lt_omega0).monotone hδ_le_u'
          have hcand_bc : tsCandidate b c = [b * c] := by
            rw [tsCandidate, if_neg hc_le_b.not_gt]
          have hμ_lt_bc : μ < b * c := by
            have hm_lt_u'δ : m < u' + δ := by
              have h1 : a + m < a + (u' + δ) := by
                rw [← huv, ← add_assoc, hu_eq]
                exact (add_lt_add_iff_left u).2 hvlt
              exact (add_lt_add_iff_left a).1 h1
            rw [← hm]
            calc (ω : O) ^ m < (ω : O) ^ (u' + δ) := (isNormal_opow one_lt_omega0).strictMono hm_lt_u'δ
              _ = b * c := opow_add ω u' δ
          rw [hcand_bc]
          simp only [List.headD_cons, tsInsertRev.eq_2, hcand_ac]
          exact if_neg hμ_lt_bc.not_ge
    · -- Case 2: `0 < δ₁`, so `δ₁ < δ` and `y = y₁ * ω ^ δ₂` with `δ₂ ∣ log ω y₁`!
      have hδ₁_lt : δ₁ < δ := by
        rw [← hsplit]; exact lt_add_of_pos_right δ₁ (pos_iff_ne_zero.2 hδ₂0)
      have hih1 := ih δ₁ hδ₁_lt hδ₁pos (hδ₁_lt.trans hδlt)
      set y₁ := a * μ * (ω : O) ^ δ₁
      set x₁ := a * (ω : O) ^ δ₁
      have hy₁_eq : y₁ = (ω : O) ^ (a + m + δ₁) := by
        rw [show y₁ = a * μ * (ω : O) ^ δ₁ from rfl, ham_eq, ← opow_add]
      have hy₁P : IsAddPrincipal y₁ := by
        rw [hy₁_eq]; exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
      have hy₁1 : (1 : O) < y₁ :=
        ha1.trans_le (le_mul_of_one_le_right zero_le
          (Order.one_le_iff_pos.2 (mul_pos hμP.2.bot_lt (opow_pos δ₁ omega0_pos))) |>.trans_eq
          (mul_assoc a μ _).symm)
      have hmul_eq : a * μ * (ω : O) ^ δ = y₁ * (ω : O) ^ δ₂ := by
        rw [← hsplit, opow_add, show y₁ = a * μ * (ω : O) ^ δ₁ from rfl, ← mul_assoc]
      have hdlog : δ₂ ∣ log ω y₁ := by
        rw [hy₁_eq, log_opow one_lt_omega0]
        exact dvd_add_of_dvd_right hδ₂P hδ₂0 hδ₁pos.ne' hδ₂_dvd
      rw [hmul_eq, tsBase_mul_factor (.inl rfl : IsE1 (1 : O)) hy₁P hy₁1 hδ₂P hδ₂0 hdlog
        (hmul_eq ▸ hyI), hih1]
      have hx₁_gt : a < x₁ := by
        have h1lt : (1 : O) < (ω : O) ^ δ₁ := by
          rw [← opow_zero (ω : O)]; exact (isNormal_opow one_lt_omega0).strictMono hδ₁pos
        simpa only [mul_one] using mul_lt_mul_of_pos_left h1lt ha0
      have hx₁_lt : x₁ < nextEps a := hneM.1 ha_lt_ne (opow_lt_nextEps_local (hδ₁_lt.trans hδlt))
      have hx₁_ne : ¬ IsEps x₁ := fun he => hx₁_lt.not_ge (nextEps_le_of_lt_eps hx₁_gt he)
      rw [tsJoin_neg (y := x₁) (r := []) rfl (fun h => hx₁_ne h.1), tsInsertRev.eq_2]
      have hδ₂_le_x₁ : (ω : O) ^ δ₂ ≤ x₁ := by
        have hle : δ₂ ≤ a + δ₁ := (Ordinal.le_of_dvd hδ₁pos.ne' hδ₂_dvd).trans le_add_self
        calc (ω : O) ^ δ₂ ≤ (ω : O) ^ (a + δ₁) := (isNormal_opow one_lt_omega0).monotone hle
          _ = x₁ := by rw [opow_add, A]
      rw [tsCandidate, if_neg hδ₂_le_x₁.not_gt, show x₁ * (ω : O) ^ δ₂ = a * (ω : O) ^ δ by
        rw [show x₁ = a * (ω : O) ^ δ₁ from rfl, mul_assoc, ← opow_add, hsplit]]

/-- **Wilken Non-Epsilon Principal `κ` Band Law Below `BHO`:**
for every epsilon ordinal `a < towerID 1` and every `0 < δ < nextEps a`,
`fixedOps.kappa [] (a * ω ^ δ) = a * muBase 1 a * ω ^ δ`. -/
theorem fixedOps_kappa_eps_mul_opow {a δ : O} (A : IsEps a) (haB : a < towerID 1)
    (hδ0 : 0 < δ) (hδlt : δ < nextEps a) :
    fixedOps.kappa [] (a * (ω : O) ^ δ) = a * muBase 1 a * (ω : O) ^ δ := by
  have hneI : nextEps a < infOp 1 := nextEps_lt_infOp_one_of_lt_BHO haB
  have hneM : IsMultPrincipal (nextEps a) := epsMult₁₉ (nextEps_isEps a)
  have hx_lt : a * (ω : O) ^ δ < nextEps a :=
    hneM.1 (lt_nextEps a) (opow_lt_nextEps_local hδlt)
  have hxP : IsAddPrincipal (a * (ω : O) ^ δ) :=
    eval_mul_principal (epsP₁₉ A) ⟨isPrincipal_add_omega0_opow δ, (opow_pos δ omega0_pos).ne'⟩
  have hy_lt : a * muBase 1 a * (ω : O) ^ δ < nextEps a :=
    hneM.1 (hneM.1 (lt_nextEps a) (muBase_one_lt_nextEps_of_lt_towerID_one A haB))
      (opow_lt_nextEps_local hδlt)
  have hyP : IsAddPrincipal (a * muBase 1 a * (ω : O) ^ δ) :=
    eval_mul_principal (eval_mul_principal (epsP₁₉ A) (muBase_principal 1 a))
      ⟨isPrincipal_add_omega0_opow δ, (opow_pos δ omega0_pos).ne'⟩
  have hts : tsBase 1 (a * muBase 1 a * (ω : O) ^ δ) = [a * (ω : O) ^ δ] :=
    tsBase_one_eps_mul_mu_opow A haB δ hδ0 hδlt
  have hZ := upsilonSeg_eq_zero_of_lt_infOp_one (hy_lt.trans hneI)
  have hExt : tsExt (a * muBase 1 a * (ω : O) ^ δ) = [a * (ω : O) ^ δ] := by
    simpa [tsExt, hZ, upsilon_zero, tsBase] using hts
  rw [first_sector_fixed_kappa_eval hxP (hx_lt.trans hneI), ← hExt]
  exact repaired_thm336.2.2.1 _ hyP

/-! ### Section 4: Upper bound `(trackingPair [] a).total < (a * muBase 1 a) * ω` and wall band law -/

private theorem relativeWallIndex_lt_opow_succ_log {a : O} (A : IsEps a) :
    ∀ z < nextEps a, relativeWallIndex a z < (ω : O) ^ (log ω z + 1) := by
  have ha1 : (1 : O) < a := one_lt_of_eps A
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro hzlt
    rcases lt_or_ge z a with hza | haz
    · rw [relativeWall_lt_base A hza]
      exact lt_opow_succ_log_self one_lt_omega0 z
    · have hzpos : 0 < z := ha1.pos.trans_le haz
      by_cases hp : IsAddPrincipal z
      · obtain ⟨γ, rfl⟩ := principal_eq_opow hp.1 hp.2
        rw [log_opow one_lt_omega0]
        have ha_le_γ : a ≤ γ := (opow_le_opow_iff_right one_lt_omega0).1 (A.symm ▸ haz)
        rcases ha_le_γ.eq_or_lt with rfl | ha_lt_γ
        · have hwa : relativeWallIndex a a = a := by
            have := relativeWall_principal_grid A (b := 0) (by simpa [opow_zero, mul_one] using lt_nextEps a)
            simpa [opow_zero, mul_one, relativeWall_lt_base A ha1.pos, add_zero] using this
          rw [A, hwa]
          calc a = (ω : O) ^ a := A.symm
            _ < (ω : O) ^ (a + 1) := (isNormal_opow one_lt_omega0).strictMono (lt_add_one a)
        · set d := γ - a
          have hγ_eq : a + d = γ := Ordinal.add_sub_cancel_of_le ha_lt_γ.le
          have hd_eq : a * (ω : O) ^ d = (ω : O) ^ γ := by rw [← hγ_eq, opow_add, A]
          have hγ_lt_pow : γ < (ω : O) ^ γ := by
            refine lt_of_le_of_ne (Ordinal.right_le_opow γ one_lt_omega0) fun h => ?_
            have hγE : IsEps γ := h.symm
            exact hzlt.not_ge (nextEps_le_of_lt_eps ha_lt_γ hγE |>.trans h.le)
          have hd_le_γ : d ≤ γ := Ordinal.sub_le_self γ a
          have hd_lt_pow : d < (ω : O) ^ γ := hd_le_γ.trans_lt hγ_lt_pow
          have hihd := ih d hd_lt_pow (hd_lt_pow.trans hzlt)
          have hlog_le_γ : log ω d ≤ γ := (Ordinal.log_le_self ω d).trans hd_le_γ
          rw [← hd_eq, relativeWall_principal_grid A (hd_eq.symm ▸ hzlt), hd_eq]
          have h1 : (ω : O) ^ γ < (ω : O) ^ (γ + 1) :=
            (isNormal_opow one_lt_omega0).strictMono (lt_add_one γ)
          have h2 : relativeWallIndex a d < (ω : O) ^ (γ + 1) :=
            hihd.trans_le ((isNormal_opow one_lt_omega0).monotone (add_le_add_left hlog_le_γ 1))
          exact isPrincipal_add_omega0_opow (γ + 1) h1 h2
      · -- Non-principal `z = g + d`
        set g := (ω : O) ^ log ω z
        set d := z - g
        have hsum : g + d = z := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω hzpos.ne')
        have hg_lt : g < z := lt_of_le_of_ne (opow_log_le_self ω hzpos.ne') fun h =>
          hp ⟨h ▸ isPrincipal_add_omega0_opow (log ω z), hzpos.ne'⟩
        have hd_lt : d < z := by
          refine lt_of_le_of_ne (Ordinal.sub_le_self z g) fun h => ?_
          have h1 : g + z = z := by simpa [h] using hsum
          have hgn : ∀ n : ℕ, g * (n : O) ≤ z := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn =>
              have hstep : g + g * (n : O) ≤ g + z := add_le_add_right ihn g
              rw [h1] at hstep
              have h1n : (1 : O) + (n : O) = (n : O) + 1 := by exact_mod_cast Nat.add_comm 1 n
              calc g * ((n + 1 : ℕ) : O) = g * ((n : O) + 1) := by rw [Nat.cast_succ]
                _ = g * ((1 : O) + (n : O)) := by rw [h1n]
                _ = g + g * (n : O) := by rw [mul_add, mul_one]
                _ ≤ z := hstep
          have hgw : g * ω ≤ z := by
            rw [← Ordinal.iSup_natCast, Ordinal.mul_iSup]
            exact ciSup_le hgn
          have hgw_eq : g * ω = (ω : O) ^ (log ω z + 1) := by rw [opow_add, opow_one]
          exact (lt_opow_succ_log_self one_lt_omega0 z).not_ge (hgw_eq ▸ hgw)
        have hihg := ih g hg_lt (hg_lt.trans hzlt)
        have hihd := ih d hd_lt (hd_lt.trans hzlt)
        have hlogg : log ω g = log ω z := log_opow one_lt_omega0 _
        have hlogd : log ω d ≤ log ω z := log_mono_right ω hd_lt.le
        rw [← hsum, relativeWall_add A (hsum.symm ▸ hzlt), hsum]
        exact isPrincipal_add_omega0_opow (log ω z + 1)
          (hlogg ▸ hihg)
          (hihd.trans_le ((isNormal_opow one_lt_omega0).monotone (add_le_add_left hlogd 1)))

/-- For every epsilon ordinal `a < towerID 1` (`BHO`), the repaired-Wilken wall satisfies
`a * muBase 1 a ≤ (trackingPair [] a).total < (a * muBase 1 a) * ω`. -/
theorem trackingPair_eps_total_bounds {a : O} (A : IsEps a) (haB : a < towerID 1) :
    a * muBase 1 a ≤ (trackingPair [] a).total ∧
    (trackingPair [] a).total < (a * muBase 1 a) * ω := by
  obtain ⟨x, k, _, _, hMuEq, hμ_ge, _, _, hLamEq, hζ_le, hlam_lt⟩ :=
    below_BHO_mu_rho_lambda_normal haB A
  obtain ⟨_, hwall, hSG⟩ := below_BHO_repaired_global_wall_split haB A
  have ha1 : (1 : O) < a := one_lt_of_eps A
  have ha0 : (0 : O) < a := ha1.pos
  have hμP : IsAddPrincipal (muBase 1 a) := muBase_principal 1 a
  obtain ⟨m, hm⟩ := principal_eq_opow hμP.1 hμP.2
  have ham_eq : a * muBase 1 a = (ω : O) ^ (a + m) := by rw [← hm, opow_add, A]
  have ham_mul_ω : (a * muBase 1 a) * ω = (ω : O) ^ (a + m + 1) := by
    rw [opow_add, opow_one, ham_eq]
  refine ⟨by rw [hwall]; exact le_self_add, ?_⟩
  rw [hwall, ham_mul_ω]
  have h1 : a * muBase 1 a < (ω : O) ^ (a + m + 1) := by
    rw [ham_eq]; exact (isNormal_opow one_lt_omega0).strictMono (lt_add_one (a + m))
  set z := lambdaOp stdΩ (baseΩ a) a
  have hz_lt : z < (ω : O) ^ (a + m + 1) := by
    have hxk_le : x + (k : O) ≤ muBase 1 a := by
      rw [hMuEq, Nat.cast_add, ← add_assoc]
      calc x + (k : O) ≤ (ω : O) ^ (x + (k : O)) := Ordinal.right_le_opow _ one_lt_omega0
        _ ≤ (ω : O) ^ (x + (k : O) + (chi (baseΩ a) x : O)) :=
          (isNormal_opow one_lt_omega0).monotone le_self_add
    have hζ_lt_a : zetaDeg stdΩ a < a := hζ_le
    have hz_le : z < a * (muBase 1 a + 1) := by
      rw [show z = a * (x + (k : O)) + zetaDeg stdΩ a from hLamEq]
      calc a * (x + (k : O)) + zetaDeg stdΩ a
          < a * (x + (k : O)) + a := (add_lt_add_iff_left _).2 hζ_lt_a
        _ = a * (x + (k : O) + 1) := (mul_add_one a _).symm
        _ ≤ a * (muBase 1 a + 1) :=
          (isNormal_mul_right ha0).monotone (add_le_add_left hxk_le 1)
    have ham1_lt : a * (muBase 1 a + 1) < (a * muBase 1 a) * ω := by
      rw [mul_add_one]
      have ha_lt_am : a < a * muBase 1 a := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (one_lt_omega0.trans_le hμ_ge) ha0
      have h2_lt_ω : (2 : O) < ω := Ordinal.lt_omega0.2 ⟨2, by norm_num⟩
      calc a * muBase 1 a + a < a * muBase 1 a + a * muBase 1 a := (add_lt_add_iff_left _).2 ha_lt_am
        _ = (a * muBase 1 a) * (2 : O) := by rw [show (2 : O) = 1 + 1 from by norm_num, mul_add_one, mul_one]
        _ < (a * muBase 1 a) * ω := mul_lt_mul_of_pos_left h2_lt_ω (mul_pos ha0 hμP.2.bot_lt)
    exact hz_le.trans (ham_mul_ω ▸ ham1_lt)
  have hlogz : log ω z ≤ a + m := by
    by_contra hgt
    push Not at hgt
    have hge : (ω : O) ^ (a + m + 1) ≤ z :=
      ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hgt)).trans
        (opow_log_le_self ω (by
          intro hz0
          rw [hz0, log_zero_right] at hgt
          exact (zero_le : (0 : O) ≤ a + m).not_gt hgt))
    exact hz_lt.not_ge hge
  have hrw_lt : relativeWallIndex a z < (ω : O) ^ (a + m + 1) :=
    (relativeWallIndex_lt_opow_succ_log A z hlam_lt).trans_le
      ((isNormal_opow one_lt_omega0).monotone (add_le_add_left hlogz 1))
  have htr_lt : (trackingPair [a] z).total < (ω : O) ^ (a + m + 1) := by
    have hlt_add : (trackingPair [a] z).total < relativeWallIndex a z + a := by
      have hdiv : (trackingPair [a] z).total / a = relativeWallIndex a z / a := hSG.1
      have h1 : (trackingPair [a] z).total < a * ((trackingPair [a] z).total / a + 1) :=
        (Ordinal.lt_mul_iff_div_lt ha0.ne').2 (lt_add_one _)
      have h2 : a * (relativeWallIndex a z / a + 1) ≤ relativeWallIndex a z + a := by
        rw [mul_add_one]
        exact add_le_add_left (Ordinal.mul_div_le _ a) a
      exact h1.trans_le (hdiv ▸ h2)
    have ha_lt_top : a < (ω : O) ^ (a + m + 1) := by
      calc a = (ω : O) ^ a := A.symm
        _ < (ω : O) ^ (a + m + 1) :=
          (isNormal_opow one_lt_omega0).strictMono (le_self_add.trans_lt (lt_add_one _))
    exact hlt_add.trans (isPrincipal_add_omega0_opow (a + m + 1) hrw_lt ha_lt_top)
  exact isPrincipal_add_omega0_opow (a + m + 1) h1 htr_lt

private theorem mul_opow_eq_of_between_mul_omega {P X δ : O}
    (hP : IsAddPrincipal P) (hδ0 : 0 < δ)
    (hlo : P ≤ X) (hhi : X < P * ω) :
    X * (ω : O) ^ δ = P * (ω : O) ^ δ := by
  have hP0 : 0 < P := hP.2.bot_lt
  have h1 : P * (ω : O) ^ δ ≤ X * (ω : O) ^ δ := mul_le_mul_left hlo _
  have h2 : X * (ω : O) ^ δ ≤ P * (ω : O) ^ δ := by
    have hlt_n : ∃ n : ℕ, X < P * (n : O) := by
      rw [← Ordinal.iSup_natCast, Ordinal.mul_iSup] at hhi
      exact (lt_ciSup_iff bddAbove_of_small).1 hhi
    obtain ⟨n, hn⟩ := hlt_n
    have hn_mul : (n : O) * (ω : O) ^ δ ≤ (ω : O) ^ δ := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have h1d : (1 : O) + (δ - 1) = δ := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 hδ0)
        have hnω : (n : O) * ω = ω := Ordinal.natCast_mul_omega0 hn0
        have hsplitω : ω * (ω : O) ^ (δ - 1) = (ω : O) ^ δ := by
          calc ω * (ω : O) ^ (δ - 1) = (ω : O) ^ (1 : O) * (ω : O) ^ (δ - 1) := by rw [opow_one]
            _ = (ω : O) ^ ((1 : O) + (δ - 1)) := (opow_add ω 1 (δ - 1)).symm
            _ = (ω : O) ^ δ := by rw [h1d]
        calc (n : O) * (ω : O) ^ δ = (n : O) * (ω * (ω : O) ^ (δ - 1)) := by rw [hsplitω]
          _ = ((n : O) * ω) * (ω : O) ^ (δ - 1) := (mul_assoc _ _ _).symm
          _ = ω * (ω : O) ^ (δ - 1) := by rw [hnω]
          _ = (ω : O) ^ δ := hsplitω
          _ ≤ (ω : O) ^ δ := le_rfl
    calc X * (ω : O) ^ δ ≤ (P * (n : O)) * (ω : O) ^ δ := mul_le_mul_left hn.le _
      _ = P * ((n : O) * (ω : O) ^ δ) := mul_assoc _ _ _
      _ ≤ P * (ω : O) ^ δ := (isNormal_mul_right hP0).monotone hn_mul
  exact le_antisymm h2 h1

/-- **Wilken Band Power Law for `fixedOps.kappa []` and `(trackingPair [] ·).total` Below `BHO`:**
for every epsilon `a < towerID 1` and every `β` with `a < β < nextEps a`,
- `fixedOps.kappa [] (ω ^ β) = (trackingPair [] a).total * ω ^ (β - a)`,
- `(trackingPair [] (ω ^ β)).total = (trackingPair [] a).total * ω ^ (β - a) + (trackingPair [] β).total`. -/
theorem wilken_band_power_law {a β : O} (hA : IsEps a) (haB : a < towerID 1)
    (haβ : a < β) (hβlt : β < nextEps a) :
    fixedOps.kappa [] ((ω : O) ^ β) = (trackingPair [] a).total * (ω : O) ^ (β - a) ∧
    (trackingPair [] ((ω : O) ^ β)).total =
      (trackingPair [] a).total * (ω : O) ^ (β - a) + (trackingPair [] β).total := by
  have hδ0 : 0 < β - a := pos_iff_ne_zero.2 fun h => haβ.not_ge (Ordinal.sub_eq_zero_iff_le.1 h)
  have hδlt : β - a < nextEps a := (Ordinal.sub_le_self β a).trans_lt hβlt
  have hpow_eq : a * (ω : O) ^ (β - a) = (ω : O) ^ β := by
    calc a * (ω : O) ^ (β - a) = (ω : O) ^ a * (ω : O) ^ (β - a) := by rw [hA]
      _ = (ω : O) ^ (a + (β - a)) := (opow_add ω a (β - a)).symm
      _ = (ω : O) ^ β := by rw [Ordinal.add_sub_cancel_of_le haβ.le]
  have hamP : IsAddPrincipal (a * muBase 1 a) :=
    eval_mul_principal (epsP₁₉ hA) (muBase_principal 1 a)
  obtain ⟨hlo, hhi⟩ := trackingPair_eps_total_bounds hA haB
  have hmul : (trackingPair [] a).total * (ω : O) ^ (β - a) =
      a * muBase 1 a * (ω : O) ^ (β - a) :=
    mul_opow_eq_of_between_mul_omega hamP hδ0 hlo hhi
  have hkap : fixedOps.kappa [] ((ω : O) ^ β) = (trackingPair [] a).total * (ω : O) ^ (β - a) := by
    rw [← hpow_eq, fixedOps_kappa_eps_mul_opow hA haB hδ0 hδlt, hmul]
  refine ⟨hkap, ?_⟩
  have hpow_lt : (ω : O) ^ β < nextEps a := opow_lt_nextEps_local hβlt
  have hpowI : (ω : O) ^ β < infOp 1 := hpow_lt.trans (nextEps_lt_infOp_one_of_lt_BHO haB)
  have hpowP : IsAddPrincipal ((ω : O) ^ β) :=
    ⟨isPrincipal_add_omega0_opow β, (opow_pos β omega0_pos).ne'⟩
  have hpow1 : (1 : O) < (ω : O) ^ β :=
    (one_lt_of_eps hA).trans (hA ▸ (isNormal_opow one_lt_omega0).strictMono haβ)
  have hpow_ne : ¬ IsEps ((ω : O) ^ β) := fun he =>
    hpow_lt.not_ge (nextEps_le_of_lt_eps (hA ▸ (isNormal_opow one_lt_omega0).strictMono haβ) he)
  rw [trackingPair_non_eps_principal_split hpowI hpowP hpow1 hpow_ne,
    log_opow one_lt_omega0, hkap]

/-- **Non-Epsilon Principal Band Transfer (`κ` and `ExactWall`):**
for every epsilon `a < towerID 1` and every `a < β < nextEps a`:
1. `muVal R a = muBase 1 a → kappaVal R (ω ^ β) = fixedOps.kappa [] (ω ^ β)`,
2. `ExactWall a → kappaVal R (ω ^ β) = fixedOps.kappa [] (ω ^ β)`,
3. `ExactWall a → ExactWall β → ExactWall (ω ^ β)`. -/
theorem non_eps_principal_band_transfer {R : Rows} (hR : presents (· ≤ 2) false R)
    {a β : O} (hA : IsEps a) (haB : a < towerID 1)
    (haβ : a < β) (hβlt : β < nextEps a) :
    (muVal R a = muBase 1 a → kappaVal R ((ω : O) ^ β) = fixedOps.kappa [] ((ω : O) ^ β)) ∧
    (ExactWall a → kappaVal R ((ω : O) ^ β) = fixedOps.kappa [] ((ω : O) ^ β)) ∧
    (ExactWall a → ExactWall β → ExactWall ((ω : O) ^ β)) := by
  have haA : a < A := lt_A_of_le_BHO haB.le
  obtain ⟨hkw, htw⟩ := wilken_band_power_law hA haB haβ hβlt
  have hkn := kappaVal_opow_eq_lhVal_mul_opow_sub hR haA hA haβ hβlt
  have htn := lhVal_opow_eq_lhVal_mul_opow_sub_add hR haA hA haβ hβlt
  refine ⟨?_, ?_, ?_⟩
  · intro hmu
    obtain ⟨_, _, _, _, _, _, _, hIffAdd, _, _⟩ := all_eps_below_BHO_wall_grid_dichotomy hR haB hA
    have hlh_lt_add : lhVal a < (trackingPair [] a).total + a := hIffAdd.1 hmu
    obtain ⟨hlo, hhi⟩ := trackingPair_eps_total_bounds hA haB
    have hα_lt_top : a < (a * muBase 1 a) * ω := by
      obtain ⟨_, _, _, _, _, hμ_ge, _⟩ := below_BHO_mu_rho_lambda_normal haB hA
      have h1 : a < a * muBase 1 a := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (one_lt_omega0.trans_le hμ_ge) (one_lt_of_eps hA).pos
      exact h1.trans (by
        simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0
          (mul_pos (one_lt_of_eps hA).pos (muBase_principal 1 a).2.bot_lt))
    have hamP : IsAddPrincipal (a * muBase 1 a) :=
      eval_mul_principal (epsP₁₉ hA) (muBase_principal 1 a)
    have htopP : IsPrincipal (· + ·) ((a * muBase 1 a) * ω) := by
      obtain ⟨m, hm⟩ := principal_eq_opow (muBase_principal 1 a).1 (muBase_principal 1 a).2
      rw [show (a * muBase 1 a) * ω = (ω : O) ^ (a + m + 1) by rw [opow_add, opow_add, opow_one, hm, hA]]
      exact isPrincipal_add_omega0_opow _
    have hlh_hi : lhVal a < (a * muBase 1 a) * ω := hlh_lt_add.trans (htopP hhi hα_lt_top)
    have hlh_lo : a * muBase 1 a ≤ lhVal a := by
      obtain ⟨_, _, _, _, hNu, _, _, _, _, _⟩ := all_eps_below_BHO_wall_grid_dichotomy hR haB hA
      have hnu_eq : nuVal R a (muBase 1 a) = a * muBase 1 a := by
        rw [hNu (muBase 1 a) le_rfl, (below_BHO_repaired_global_wall_split haB hA).1]
      have hAI : RnCarlsonRecurrence.AddIndecomp a :=
        ⟨(one_lt_of_eps hA).pos, fun γ hγ => isPrincipal_add_iff_add_left_eq_self.1 (principal_of_eps hA) γ hγ⟩
      have hle := (RnCarlsonRow2Recurrence.nuVal_mem_nuSet hR (one_lt_of_eps hA) haA
        hAI (le_of_eq hmu.symm)).1.2
      rwa [hnu_eq] at hle
    have hδ0 : 0 < β - a := pos_iff_ne_zero.2 fun h => haβ.not_ge (Ordinal.sub_eq_zero_iff_le.1 h)
    rw [hkn, hkw, mul_opow_eq_of_between_mul_omega hamP hδ0 hlh_lo hlh_hi,
      mul_opow_eq_of_between_mul_omega hamP hδ0 hlo hhi]
  · intro hEa
    rw [hkn, hkw, hEa]
  · intro hEa hEβ
    unfold ExactWall
    rw [htn, htw, hEa, hEβ]

/-! ### Section 5: Universal below-`BHO` reduction to limit epsilons `> ε₀` and sharpening of A-R2114 -/

/-- Every successor epsilon `nextEps x < towerID 1` (equivalently `x < towerID 1`)
satisfies `ExactWall (nextEps x)` and `kappaVal R (nextEps x) = fixedOps.kappa [] (nextEps x)`
unconditionally. -/
theorem exactWall_and_kappa_succEps_below_BHO {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (hxB : nextEps x < towerID 1) :
    ExactWall (nextEps x) ∧ kappaVal R (nextEps x) = fixedOps.kappa [] (nextEps x) := by
  have hxW : x < oneInf stdΩ :=
    (lt_nextEps x).trans (hxB.trans (towerID_lt_W 1))
  have hkap := (all_eps_below_BHO_wall_grid_dichotomy hR hxB (nextEps_isEps x)).1
  have heq := (global_nextEps_four_way_equivalence hR hxW).2.2.2.2.2.2.1
  exact ⟨heq.1 hkap, hkap⟩

private theorem exists_greatest_eps_lt {x : O} (h0 : ε₀ < x) (hne : ¬ IsEps x) :
    ∃ a : O, IsEps a ∧ a < x ∧ x < nextEps a := by
  let S : Set O := {e : O | IsEps e ∧ e < x}
  have hneS : S.Nonempty := ⟨ε₀, omega0_opow_epsilon 0, h0⟩
  have hbdd : BddAbove S := ⟨x, fun _ he => he.2.le⟩
  let a := sSup S
  have ha_le : a ≤ x := csSup_le hneS fun _ he => he.2.le
  have ha_eps : IsEps a := by
    have hnorm := isNormal_opow one_lt_omega0
    have hge : a ≤ (ω : O) ^ a := Ordinal.right_le_opow a one_lt_omega0
    have hle : (ω : O) ^ a ≤ a := by
      rcases eq_zero_or_pos a with ha0 | hapos
      · exact False.elim (((epsilon_pos 0).trans_le (le_csSup hbdd ⟨omega0_opow_epsilon 0, h0⟩)).ne' ha0)
      · by_cases hmem : a ∈ S
        · exact hmem.1.le
        · have hlim : IsSuccLimit a := by
            refine ⟨isMin_iff_eq_bot.not.mpr hapos.ne', ?_⟩
            intro b hba
            obtain ⟨e, heS, hbe⟩ := (lt_csSup_iff hbdd hneS).1 hba.lt
            have hb1 : b + 1 < e :=
              (NativeMuFirstLevel.eps_limit heS.1 (one_lt_of_eps heS.1).pos).add_one_lt hbe
            exact hba.2 (lt_add_one b) (hb1.trans_le (le_csSup hbdd heS))
          rw [hnorm.apply_of_isSuccLimit hlim]
          haveI : Nonempty (Set.Iio a) := ⟨⟨0, hapos⟩⟩
          refine ciSup_le fun y => ?_
          obtain ⟨e, heS, hye⟩ := (lt_csSup_iff hbdd hneS).1 y.2
          exact (((hnorm.strictMono hye).trans_eq heS.1).le).trans (le_csSup hbdd heS)
    exact le_antisymm hle hge
  have ha_lt : a < x := lt_of_le_of_ne ha_le fun h => hne (h ▸ ha_eps)
  have hx_lt : x < nextEps a := by
    by_contra hge
    push Not at hge
    have hne_lt : nextEps a < x := lt_of_le_of_ne hge fun h => hne (h ▸ nextEps_isEps a)
    have hle_a : nextEps a ≤ a := le_csSup hbdd ⟨nextEps_isEps a, hne_lt⟩
    exact (lt_nextEps a).not_ge hle_a
  exact ⟨a, ha_eps, ha_lt, hx_lt⟩

/-- **Universal Below-`BHO` Reduction of `ExactWall` to Epsilon Numbers:**
for every `b ≤ towerID 1` (`BHO`), `ExactWall` holds for all ordinals `< b`
if and only if it holds for all epsilon ordinals `< b`. -/
theorem below_BHO_exactWall_iff_eps {R : Rows} (hR : presents (· ≤ 2) false R)
    {b : O} (hb : b ≤ towerID 1) :
    (∀ a < b, ExactWall a) ↔ (∀ e < b, IsEps e → ExactWall e) := by
  refine ⟨fun H e he _ => H e he, fun He a => ?_⟩
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro hab
    rcases lt_trichotomy a ε₀ with hlt | rfl | hgt
    · exact (exactWall_and_kappa_below_eps0 hR a hlt).1
    · exact (exactWall_and_kappa_eps0 hR).1
    · by_cases hE : IsEps a
      · exact He a hab hE
      have haI : a < infOp 1 := lt_infOp_one_of_le_BHO (hab.le.trans hb)
      have haA : a < A := lt_A_of_le_BHO (hab.le.trans hb)
      have hapos : 0 < a := (epsilon_pos 0).trans hgt
      by_cases hp : IsAddPrincipal a
      · obtain ⟨α, hαE, hαa, ha_lt_ne⟩ := exists_greatest_eps_lt hgt hE
        obtain ⟨β, rfl⟩ := principal_eq_opow hp.1 hp.2
        have hαB : α < towerID 1 := hαa.trans (hab.trans_le hb)
        have hαβ : α < β := by
          have := (opow_lt_opow_iff_right one_lt_omega0).1 (hαE.symm ▸ hαa)
          exact this
        have hβ_lt_pow : β < (ω : O) ^ β :=
          lt_of_le_of_ne (Ordinal.right_le_opow β one_lt_omega0) fun h => hE (by
            change (ω : O) ^ ((ω : O) ^ β) = (ω : O) ^ β; rw [← h]; exact h.symm)
        have hβ_lt_ne : β < nextEps α := hβ_lt_pow.trans ha_lt_ne
        exact (non_eps_principal_band_transfer hR hαE hαB hαβ hβ_lt_ne).2.2
          (ih α hαa (hαa.trans hab)) (ih β hβ_lt_pow (hβ_lt_pow.trans hab))
      · obtain ⟨hg_lt, hd_lt, hsum, _, htot⟩ := trackingPair_add_split haI hapos.ne' hp
        set g := (ω : O) ^ log ω a
        set d := a - g
        unfold ExactWall
        rw [← hsum, lhVal_add (hg_lt.trans haA) (hd_lt.trans haA), hsum, htot,
          ih g hg_lt (hg_lt.trans hab), ih d hd_lt (hd_lt.trans hab)]

/-- **Universal Below-`BHO` Reduction of `ExactWall` to Limit Epsilons Strictly Above `ε₀`:**
for every `b ≤ towerID 1` (`BHO`), `ExactWall` holds for all ordinals `< b`
if and only if it holds for every limit epsilon `e < b` with `e ≠ ε₀`. -/
theorem below_BHO_exactWall_iff_limit_eps {R : Rows} (hR : presents (· ≤ 2) false R)
    {b : O} (hb : b ≤ towerID 1) :
    (∀ a < b, ExactWall a) ↔
      (∀ e < b, IsEps e → e ≠ ε₀ → (∀ x < e, nextEps x ≠ e) → ExactWall e) := by
  rw [below_BHO_exactWall_iff_eps hR hb]
  refine ⟨fun H e he hE _ _ => H e he hE, fun H e he hE => ?_⟩
  by_cases h0 : e = ε₀
  · subst h0; exact (exactWall_and_kappa_eps0 hR).1
  by_cases hsucc : ∃ x < e, nextEps x = e
  · obtain ⟨x, _, rfl⟩ := hsucc
    exact (exactWall_and_kappa_succEps_below_BHO hR (he.trans_le hb)).1
  · push Not at hsucc
    exact H e he hE h0 hsucc

/-- **Global `κ`-Agreement Propagation Below `BHO`:**
for every `b ≤ towerID 1`, if `ExactWall` holds on all ordinals `< b` (equivalently on all
limit epsilons `< b` above `ε₀`), then `kappaVal R a = fixedOps.kappa [] a` holds for **every**
ordinal `a < b`. -/
theorem below_BHO_kappa_eq_of_exactWall {R : Rows} (hR : presents (· ≤ 2) false R)
    {b : O} (hb : b ≤ towerID 1) (H : ∀ a < b, ExactWall a) :
    ∀ a < b, kappaVal R a = fixedOps.kappa [] a := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro hab
    rcases lt_trichotomy a ε₀ with hlt | rfl | hgt
    · exact (exactWall_and_kappa_below_eps0 hR a hlt).2
    · exact (exactWall_and_kappa_eps0 hR).2
    · by_cases hE : IsEps a
      · exact (all_eps_below_BHO_wall_grid_dichotomy hR (hab.trans_le hb) hE).1
      have haI : a < infOp 1 := lt_infOp_one_of_le_BHO (hab.le.trans hb)
      have haA : a < A := lt_A_of_le_BHO (hab.le.trans hb)
      have hapos : 0 < a := (epsilon_pos 0).trans hgt
      by_cases hp : IsAddPrincipal a
      · obtain ⟨α, hαE, hαa, ha_lt_ne⟩ := exists_greatest_eps_lt hgt hE
        obtain ⟨β, rfl⟩ := principal_eq_opow hp.1 hp.2
        have hαB : α < towerID 1 := hαa.trans (hab.trans_le hb)
        have hαβ : α < β := (opow_lt_opow_iff_right one_lt_omega0).1 (hαE.symm ▸ hαa)
        have hβ_lt_pow : β < (ω : O) ^ β :=
          lt_of_le_of_ne (Ordinal.right_le_opow β one_lt_omega0) fun h => hE (by
            change (ω : O) ^ ((ω : O) ^ β) = (ω : O) ^ β; rw [← h]; exact h.symm)
        exact (non_eps_principal_band_transfer hR hαE hαB hαβ (hβ_lt_pow.trans ha_lt_ne)).2.1
          (H α (hαa.trans hab))
      · obtain ⟨hg_lt, hd_lt, hsum, hkap, _⟩ := trackingPair_add_split haI hapos.ne' hp
        set g := (ω : O) ^ log ω a
        set d := a - g
        have hdpos : 0 < d := by
          by_contra h0
          have hd0 : d = 0 := le_antisymm (not_lt.1 h0) zero_le
          rw [hd0, add_zero] at hsum
          exact hg_lt.ne hsum
        rw [← hsum, kappaVal_add hR (hg_lt.trans haA) (hd_lt.trans haA) hdpos, hsum, hkap,
          H g (hg_lt.trans hab), ih d hd_lt (hd_lt.trans hab)]

/-- **Direct Sharpening of A-R2114 (`WilkenLocationAgreement.through_second_iff_nonweak`):**
`ExactWall` holds for **every** ordinal `a ≤ second = φ(ω+2, 0, 0)` if and only if it holds for
every **non-weak limit epsilon** `e < second` strictly above `ε₀`. -/
theorem through_second_iff_nonweak_limit_eps {R : Rows} (hR : presents (· ≤ 2) false R) :
    (∀ a ≤ second, ExactWall a) ↔
      (∀ e < second, IsEps e → ¬ WeakCycle R e → e ≠ ε₀ → (∀ x < e, nextEps x ≠ e) → ExactWall e) := by
  have hsecB : second ≤ towerID 1 :=
    (WilkenLocation.second_bound.trans_eq HeightChainUpper.host).le
  rw [through_second_iff_nonweak hR]
  constructor
  · intro H e he _ hnw _ _
    exact H e he hnw
  · intro H a ha hnw
    -- Induct on `a < second` using `below_BHO_exactWall_iff_limit_eps`? Better: direct WF induction!
    revert hnw ha
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha hnw
      rcases lt_trichotomy a ε₀ with hlt | rfl | hgt
      · exact (exactWall_and_kappa_below_eps0 hR a hlt).1
      · exact (exactWall_and_kappa_eps0 hR).1
      · by_cases hE : IsEps a
        · by_cases hsucc : ∃ x < a, nextEps x = a
          · obtain ⟨x, _, rfl⟩ := hsucc
            exact (exactWall_and_kappa_succEps_below_BHO hR (ha.trans_le hsecB)).1
          · push Not at hsucc
            exact H a ha hE hnw hgt.ne' hsucc
        · have haI : a < infOp 1 := lt_infOp_one_of_le_BHO (ha.le.trans hsecB)
          have haA : a < A := lt_A_of_le_BHO (ha.le.trans hsecB)
          have hapos : 0 < a := (epsilon_pos 0).trans hgt
          -- Note: for any `b < a`, `ExactWall b` holds by `WilkenLocation.all_walls_iff_nonweak`
          have hEarlier : ∀ b < a, ExactWall b :=
            (WilkenLocation.all_walls_iff_nonweak hR (ha.le)).2 fun b hba hbnw =>
              ih b hba (hba.trans ha) hbnw
          by_cases hp : IsAddPrincipal a
          · obtain ⟨α, hαE, hαa, ha_lt_ne⟩ := exists_greatest_eps_lt hgt hE
            obtain ⟨β, rfl⟩ := principal_eq_opow hp.1 hp.2
            have hαB : α < towerID 1 := hαa.trans (ha.trans_le hsecB)
            have hαβ : α < β := (opow_lt_opow_iff_right one_lt_omega0).1 (hαE.symm ▸ hαa)
            have hβ_lt_pow : β < (ω : O) ^ β :=
              lt_of_le_of_ne (Ordinal.right_le_opow β one_lt_omega0) fun h => hE (by
                change (ω : O) ^ ((ω : O) ^ β) = (ω : O) ^ β; rw [← h]; exact h.symm)
            exact (non_eps_principal_band_transfer hR hαE hαB hαβ (hβ_lt_pow.trans ha_lt_ne)).2.2
              (hEarlier α hαa) (hEarlier β hβ_lt_pow)
          · obtain ⟨hg_lt, hd_lt, hsum, _, htot⟩ := trackingPair_add_split haI hapos.ne' hp
            set g := (ω : O) ^ log ω a
            set d := a - g
            unfold ExactWall
            rw [← hsum, lhVal_add (hg_lt.trans haA) (hd_lt.trans haA), hsum, htot,
              hEarlier g hg_lt, hEarlier d hd_lt]

/-! ### Section 6: Unconditional all-ordinals `ExactWall` and `κ`-agreement below `ε_(ω * 2)` -/

private theorem eps_index_local {x : O} (e : IsEps x) : ∃ η : O, x = ε_ η := by
  have H : x ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    have e0 := Order.lt_one_iff.1 hb
    subst b
    simpa only [veblen_zero_apply] using (show (ω : O) ^ x = x from e)
  obtain ⟨η, eq⟩ := H
  exact ⟨η, eq.symm⟩

private theorem eps_omega_mul_two_lt_BHO : ε_ (ω * 2) < towerID 1 := by
  have hlt_unit : ε_ (ω * 2) < RnQ2DirectUpper.unit := by
    have hω2 : (ω : O) * 2 < RnQ2DirectUpper.unit := by
      have hω : (ω : O) < ε₀ := omega0_lt_epsilon 0
      have h2 : (2 : O) < ε₀ := (Ordinal.lt_omega0.2 ⟨2, by norm_num⟩).trans hω
      have hmul : (ω : O) * 2 < ε₀ := (epsMult₁₉ (omega0_opow_epsilon 0)).1 hω h2
      have h0u : (0 : O) < RnQ2DirectUpper.unit :=
        (epsilon_pos 0).trans_le (((veblen_right_strictMono 1).monotone zero_le).trans_eq
          RnQ2DirectUpper.unit_epsilon_fixed)
      exact hmul.trans (((veblen_right_strictMono 1) h0u).trans_eq
        RnQ2DirectUpper.unit_epsilon_fixed)
    exact ((veblen_right_strictMono 1) hω2).trans_eq RnQ2DirectUpper.unit_epsilon_fixed
  have h2 : RnQ2DirectUpper.unit < Γ₀ := DotWilkenBridgeFirstBandTails.first_veblen_lt_gamma
  have h3 : (Γ₀ : O) < towerID 1 :=
    DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸
      DotWilkenBridgeBHOArithmeticDonors.donor_lt_BHO 2
  exact hlt_unit.trans (h2.trans h3)

private theorem nextEps_eq_eps_succ (η : O) : nextEps (ε_ η) = ε_ (η + 1) := by
  have h1 : ε_ η < ε_ (η + 1) := veblen_right_strictMono 1 (lt_add_one η)
  have hle : nextEps (ε_ η) ≤ ε_ (η + 1) := nextEps_le_of_lt_eps h1 (omega0_opow_epsilon (η + 1))
  have hge : ε_ (η + 1) ≤ nextEps (ε_ η) := by
    obtain ⟨ξ, hξ⟩ := eps_index_local (nextEps_isEps (ε_ η))
    have hη_lt_ξ : η < ξ := by
      by_contra hle'
      push Not at hle'
      have := (veblen_right_strictMono 1).monotone hle'
      change ε_ ξ ≤ ε_ η at this
      rw [← hξ] at this
      exact (lt_nextEps (ε_ η)).not_ge this
    rw [hξ]
    exact (veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt hη_lt_ξ)
  exact le_antisymm hle hge

/-- **Unconditional All-Ordinals Wall & `κ` Agreement Below `ε_(ω * 2)` (including all `a ≤ ε_ω`):**
for **every** ordinal `a < ε_(ω * 2)` (covering every ordinal `< ε₀`, `ε₀`, every non-epsilon ordinal
between `ε_k` and `ε_(k+1)`, `ε_ω`, and every ordinal up to `ε_(ω + n)` for all `n : ℕ`),
both `ExactWall a` (`lhVal a = (trackingPair [] a).total`) and `kappaVal R a = fixedOps.kappa [] a`
hold unconditionally in pure `R₂`. -/
theorem exactWall_and_kappa_below_eps_omega_mul_two {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ a < ε_ (ω * 2), ExactWall a ∧ kappaVal R a = fixedOps.kappa [] a := by
  have hW : ∀ a < ε_ (ω * 2), ExactWall a := by
    rw [below_BHO_exactWall_iff_limit_eps hR eps_omega_mul_two_lt_BHO.le]
    intro e he hE hne0 hnolim
    obtain ⟨η, rfl⟩ := eps_index_local hE
    have hη_lt : η < ω * 2 := (veblen_right_strictMono 1).lt_iff_lt.1 he
    have hη_ne0 : η ≠ 0 := fun h => hne0 (by simp [h])
    have hη_not_succ : ∀ ξ, ξ + 1 ≠ η := fun ξ h => by
      have hξ_lt : ε_ ξ < ε_ η := veblen_right_strictMono 1 (h ▸ lt_add_one ξ)
      exact hnolim (ε_ ξ) hξ_lt (by rw [nextEps_eq_eps_succ, h])
    -- The only limit ordinal `0 < η < ω * 2` is `η = ω`!
    have hη_eq_ω : η = ω := by
      rcases lt_trichotomy η ω with hlt | hEq | hgt
      · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
        cases n with
        | zero => exact (hη_ne0 (by simp)).elim
        | succ m => exact (hη_not_succ m (by simp [Nat.cast_succ])).elim
      · exact hEq
      · have hdiff : η - ω < ω := by
          have hsum : ω + (η - ω) = η := Ordinal.add_sub_cancel_of_le hgt.le
          have hlt2 : ω + (η - ω) < ω + ω := by
            rw [hsum]; simpa only [show (2 : O) = 1 + 1 from by norm_num, mul_add_one, mul_one] using hη_lt
          exact (add_lt_add_iff_left ω).1 hlt2
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiff
        have hsum : ω + (n : O) = η := by rw [← hn, Ordinal.add_sub_cancel_of_le hgt.le]
        cases n with
        | zero => exact (hgt.ne (by simpa using hsum)).elim
        | succ m => exact (hη_not_succ (ω + (m : O)) (by simpa [Nat.cast_succ, add_assoc] using hsum)).elim
    subst hη_eq_ω
    have hcomp := sibling_root_full_repaired_comparison hR 0
    simpa [opow_one, ExactWall] using hcomp.2.2.2.1
  have hK := below_BHO_kappa_eq_of_exactWall hR eps_omega_mul_two_lt_BHO.le hW
  exact fun a ha => ⟨hW a ha, hK a ha⟩

/-- Corollary: `ExactWall a` and `kappaVal R a = fixedOps.kappa [] a` hold unconditionally for
every ordinal `a ≤ ε_ω`. -/
theorem exactWall_and_kappa_le_eps_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ha : a ≤ ε_ ω) :
    ExactWall a ∧ kappaVal R a = fixedOps.kappa [] a := by
  have hlt : ε_ ω < ε_ (ω * 2) := by
    refine veblen_right_strictMono 1 ?_
    simpa only [mul_one] using mul_lt_mul_of_pos_left (by norm_num : (1 : O) < 2) omega0_pos
  exact exactWall_and_kappa_below_eps_omega_mul_two hR a (ha.trans_lt hlt)

/-! ### Section 7: `R1Calculator` `< ε₀` kernel checks (`by decide`) and axiom audit -/

section R1CalculatorChecks
open R1Calculator

private def n0 : NONote := NONote.ofNat 0
private def n1 : NONote := NONote.ofNat 1
private def n2 : NONote := NONote.ofNat 2
private def nW : NONote := NONote.oadd n1 1 0 ONote.NFBelow.zero
private def nW1 : NONote := nW + n1
private def nW2 : NONote := NONote.oadd n2 1 0 ONote.NFBelow.zero
private def nW2p2 : NONote := nW2 + n2
private def nWW : NONote := NONote.oadd nW 1 0 ONote.NFBelow.zero
private def nWWpWp1 : NONote := nWW + nW1

theorem r1calc_endpoint_zero : endpoint n0.val = n0.val := by decide
theorem r1calc_endpoint_one : endpoint n1.val = n1.val := by decide
theorem r1calc_endpoint_omega : endpoint nW.val = nW1.val := by decide
theorem r1calc_endpoint_omega_sq : endpoint nW2.val = nW2p2.val := by decide
theorem r1calc_endpoint_omega_pow_omega : endpoint nWW.val = nWWpWp1.val := by decide
theorem r1calc_interval_omega_sq : intervalCheck nW2 nW2p2 = true := by decide
theorem r1calc_interval_omega_pow_omega : intervalCheck nWW nWWpWp1 = true := by decide

end R1CalculatorChecks

#print axioms trackingPair_add_split
#print axioms trackingPair_non_eps_principal_split
#print axioms exactWall_and_kappa_below_eps0
#print axioms exactWall_and_kappa_eps0
#print axioms tsBase_one_eps_mul_mu_opow
#print axioms fixedOps_kappa_eps_mul_opow
#print axioms trackingPair_eps_total_bounds
#print axioms wilken_band_power_law
#print axioms non_eps_principal_band_transfer
#print axioms exactWall_and_kappa_succEps_below_BHO
#print axioms below_BHO_exactWall_iff_eps
#print axioms below_BHO_exactWall_iff_limit_eps
#print axioms below_BHO_kappa_eq_of_exactWall
#print axioms through_second_iff_nonweak_limit_eps
#print axioms exactWall_and_kappa_below_eps_omega_mul_two
#print axioms exactWall_and_kappa_le_eps_omega
#print axioms r1calc_endpoint_omega_pow_omega

end
end LogicUnity.CrossRepo.WilkenBridgeNonEpsilonReduction

