import LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands
import LogicUnity.CrossRepo.WilkenBridgeTransfiniteVeblenZeroWalls
import R1Calculator

/-!
# WILKEN-BRIDGE: Exact Repaired-Wilken Global Wall Formula and Universal
Native/Repaired Bridge for Every Epsilon Ordinal `a < Γ₀`

Extends `WilkenBridgeFiniteVeblenBands` (principal finite bands `[φ(n+2, 0), φ(n+3, 0))`)
and `WilkenBridgeTransfiniteVeblenZeroWalls` (zero-anchors `φ(γ, 0)`, `0 < γ < Γ₀`) to **every**
epsilon ordinal `a < Γ₀` (equivalently every shifted binary Veblen ordinal
`a = veblen γ (veblenShift γ t) < Γ₀` with `0 < γ < Γ₀`, covering all zero, successor, and
limit indices `t`).

## Main Results (all Lean-checked, zero `sorry`, standard axioms only)
1. **`shifted_veblen_repaired_scaled_pair` & `shifted_veblen_repaired_scaled_add_pair`**:
   For every `0 < γ < Γ₀`, `t : O` with `a := veblen γ (veblenShift γ t) < Γ₀`:
   - for all `0 < δ ≤ γ`:
     `trackingPair [a] (a * δ) = (a * δ, (trackingPair [] (lastExp δ)).total)`,
   - for all `0 < δ ≤ γ` and `0 < z < a` with `a * δ + z ≤ lambdaOp stdΩ (baseΩ a) a`:
     `trackingPair [a] (a * δ + z) = (a * δ + (trackingPair [] (lastExp δ)).total + (trackingPair [] z).1, (trackingPair [] z).2)`.
2. **`shifted_veblen_repaired_global_wall_exact` & `all_eps_below_gamma0_repaired_global_wall`**:
   For EVERY shifted binary Veblen ordinal `a = veblen γ (veblenShift γ t) < Γ₀` (`0 < γ < Γ₀`)
   — and hence for EVERY epsilon ordinal `a < Γ₀` — the exact closed-form repaired-Wilken global wall is:
   `(trackingPair [] a).total = a * ω^γ + a * γ + (trackingPair [] (lastExp γ)).total + (trackingPair [] (zetaDeg stdΩ a)).total`,
   strictly inside `[a * ω^γ + a * γ, a * ω^γ + a * (γ + 1))`.
3. **Concrete specializations**:
   - `shifted_veblen_repaired_wall_succ`: for successor-shifted `a = φ(γ, veblenShift γ (s + 1)) < Γ₀`,
     `zetaDeg = 0` and `(trackingPair [] a).total = a * ω^γ + a * γ + (trackingPair [] (lastExp γ)).total`.
   - `shifted_veblen_repaired_wall_omega`: for `ω`-shifted `a = φ(γ, ω)` (`0 < γ < Γ₀`),
     `zetaDeg = 1` and `(trackingPair [] a).total = a * ω^γ + a * γ + (trackingPair [] (lastExp γ)).total + 1`.
   - `phi_omega_omega_repaired_wall_exact`: at `a = φ(ω, ω)`,
     `lambdaOp = a * ω + 1` while `(trackingPair [] a).total = a * ω^ω + a * ω + 2` —
     the first explicit non-zero-anchor transfinite interaction where BOTH `lastExp γ = 1` and
     `zetaDeg = 1` contribute without ordinal absorption.
4. **`shifted_veblen_all_gamma_bridge`, `shifted_veblen_wall_dichotomy`, & `all_eps_below_gamma0_bridge`**:
   Universal unconditional native / repaired-Wilken bridge for EVERY epsilon `a < Γ₀`:
   - exact `κ`-agreement `kappaVal R a = fixedOps.kappa [] a = a`,
   - `muBase 1 a = ω^γ ≤ muVal R a < a`,
   - full Wilken-domain `ν`-agreement `∀ ξ ≤ ω^γ, nuVal R a ξ = fixedOps.nu [a] ξ`
     with `nuVal R a (ω^γ) = fixedOps.nu [a] (ω^γ) = a * ω^γ`,
   - unconditional native lower bound `a * ω^γ + a * γ ≤ lhVal a`,
   - sharp dichotomy: if `muVal R a = ω^γ`, both `lhVal a` and `(trackingPair [] a).total` lie in
     `[a * ω^γ + a * γ, a * ω^γ + a * (γ + 1))`; if `ω^γ < muVal R a`, then `(trackingPair [] a).total < lhVal a`.
5. **`R1Calculator` `< ε₀` kernel checks (`by decide`)**.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowGamma0Walls

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open HeightThetaGammaZero (veblenShift le_veblenShift lt_veblen_veblenShift veblenShift_zero
  veblen_lt_gamma0_of_lt isSuccLimit_gamma0_local bigTheta_std_two_two_zero_eq_gamma0
  lt_veblen_zero_of_lt_gamma0 omega0_lt_gamma0_local)
open DotWilkenBridgeBelowGamma (wilken_mu_at_shifted_veblen last_veblen_level_of_eps_below_gamma)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgePowerTerminal (powerTail terminal_wall_power_bounds)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf first_sector_epsilon_grid_identity)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula)
open DotWilkenBridgeFullCommonNu (native_repaired_nu_entire_common_domain)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope singleton_scope_mu primary_floor)
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base)
open DotWilkenBridgeNextEpsilonCone (epsilon_scope_local_principal_before_next
  repaired_principal_nu_next_epsilon)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open WilkenBridgeFiniteVeblenBands (wilken_lambda_at_shifted_veblen
  wilken_lambda_at_succ_shifted_veblen wilken_lambda_at_omega_shifted_veblen)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_zero lastExp_add_one lastExp_opow
  lastExp_of_isEps lastExp_le_self global_trackingPair_total_lt_eps)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W84CorrectedGlobalKappaDepth (rootState)
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W99UniformFiniteKappaTail (global_nat)
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)
open Wilken2021W211KappaPrincipalRays (public_same_principal_band_sum)

noncomputable section
set_option maxHeartbeats 1600000

/-! ### Section 1: Helpers on `Γ₀`, `lastExp`, `zetaDeg`, and Singleton-Scope Erasure -/

private theorem gamma0_le_towerID_one : (Γ₀ : O) ≤ towerID 1 := by
  rw [← bigTheta_std_two_two_zero_eq_gamma0, DotWilkenHeight.towerID_eq_thetaSup]
  exact (lt_thetaSup (n := 2) (j := 0) stdLadder (by decide) 2).le

private theorem veblen_isEps_of_pos {γ t : O} (gp : 0 < γ) : IsEps (veblen γ t) :=
  (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp t)

private theorem lastExp_principal_band_add {β r : O} (hr : 0 < r) (hbound : r < (ω : O) ^ β * ω) :
    lastExp ((ω : O) ^ β + r) = lastExp r := by
  unfold lastExp
  obtain ⟨r', p, hsp⟩ : ∃ r' p, IsLastSplit r' p r := ⟨_, _, lastSplit_spec hr.ne'⟩
  have hp_le_r : p ≤ r := hsp.1 ▸ le_add_self
  obtain ⟨α, hα⟩ := principal_eq_opow hsp.2.1 hsp.2.2.1
  have hα_le_β : α ≤ β := by
    have hlt : (ω : O) ^ α < (ω : O) ^ (β + 1) := by
      rw [hα, opow_add_one]
      exact hp_le_r.trans_lt hbound
    exact Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 hlt)
  have hp_dvd_pow : p ∣ (ω : O) ^ β := by
    rw [← hα]
    exact ⟨(ω : O) ^ (β - α), by rw [← opow_add, Ordinal.add_sub_cancel_of_le hα_le_β]⟩
  have hs : IsLastSplit ((ω : O) ^ β + r') p ((ω : O) ^ β + r) := by
    refine ⟨?_, hsp.2.1, hsp.2.2.1, dvd_add hp_dvd_pow hsp.2.2.2⟩
    rw [add_assoc, ← hsp.1]
  rw [lastSplit_eq hs, lastSplit_eq hsp]

private theorem globalFix_eq_primaryBlock_unit {β : O} (βp : 0 < β) (βI : β < infOp 1) :
    let u : State primaryBlock := ⟨.unit, β, trivial,
      by change β ≤ infOp primaryBlock.floor; rw [primary_floor]; exact βI.le,
      by change β < infOp primaryBlock.floor; rw [primary_floor]; exact βI⟩
    localCountableFix u = trackingPair [] β := by
  intro u
  have βCt : β < ω₁ := βI.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  have hseg : upsilonSeg β = (0, 0) := upsilonSeg_eq_zero_iff.2 (by rwa [upsilon_one])
  rw [trackingPair, if_pos rfl, dif_pos βCt, globalFix_unfold βCt βp.ne']
  have hB : Wilken2021W84CorrectedGlobalKappaDepth.blockOf β βCt = primaryBlock := by
    unfold Wilken2021W84CorrectedGlobalKappaDepth.blockOf primaryBlock
    simp [hseg]
  have hcongr : ∀ (B : Block) (h : B = primaryBlock) (s1 : State B) (s2 : State primaryBlock),
      s1.stack = .unit → s2.stack = .unit → s1.x = s2.x →
      localCountableFix s1 = localCountableFix s2 := by
    rintro _ rfl ⟨st1, x1, l1, c1, i1⟩ ⟨st2, x2, l2, c2, i2⟩ h1 h2 hx
    dsimp only at h1 h2 hx
    subst h1 h2 hx
    rfl
  exact (hcongr _ hB (rootState β βCt) u rfl rfl rfl).symm

private theorem trackingPair_empty_nat_total (k : ℕ) :
    (trackingPair [] (k : O)).total = (k : O) := by
  have kCt : (k : O) < ω₁ :=
    (natCast_lt_omega0 k).trans ((omega0_le_of_opow_self (opow_infOp (.inl rfl))).trans_lt
      (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0)))
  have hk : globalFix (k : O) kCt = ((k : O), 0) := global_nat k kCt
  rw [trackingPair, if_pos rfl, dif_pos kCt, hk]
  simp [Pair.total]

private theorem trackingPair_empty_zero_total : (trackingPair [] (0 : O)).total = 0 := by
  simpa only [Nat.cast_zero] using trackingPair_empty_nat_total 0

private theorem trackingPair_empty_one_total : (trackingPair [] (1 : O)).total = 1 := by
  simpa only [Nat.cast_one] using trackingPair_empty_nat_total 1

/-- For every epsilon `a ≤ towerID 1` and every `0 < z < a`, evaluating `trackingPair [a] z`
erases the outer singleton scope `[a]` and coincides with `trackingPair [] z`. -/
theorem singleton_scope_erase_lt {a z : O} (E : IsEps a) (H : a ≤ towerID 1)
    (zp : 0 < z) (hza : z < a) :
    trackingPair [a] z = trackingPair [] z := by
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  let T := singletonScope a E ai
  have hle_cap : z ≤ T.stack.cap := hza.le.trans (Wilken2021W129AllSegmentWideInitial.stack_base_cap T.legal)
  have hins : z < infOp a := hza.trans (lt_infOp (.inr E))
  let s : State primaryBlock := ⟨T.stack, z, T.legal, hle_cap, hins⟩
  have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
  change trackingPair [a] z = localCountableFix s at F
  have zI : z < infOp 1 := hza.trans ai
  let U : State primaryBlock := ⟨.unit, z, trivial,
    by change z ≤ infOp primaryBlock.floor; rw [primary_floor]; exact zI.le,
    by change z < infOp primaryBlock.floor; rw [primary_floor]; exact zI⟩
  have herase : localCountableFix s = localCountableFix U :=
    repaired_erase_above z s U a rfl rfl rfl hza
  exact F.trans (herase.trans (globalFix_eq_primaryBlock_unit zp zI))

/-- For every shifted binary Veblen ordinal `a = veblen γ (veblenShift γ t) < Γ₀` (`0 < γ < Γ₀`),
`zetaDeg stdΩ a ≤ t < a`. -/
theorem zetaDeg_lt_shifted_veblen {γ t : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ t) < Γ₀) :
    let a := veblen γ (veblenShift γ t)
    zetaDeg stdΩ a ≤ t ∧ zetaDeg stdΩ a < a := by
  intro a
  obtain ⟨hT0, _, _, hE, _⟩ := wilken_lambda_at_shifted_veblen gp gΓ eg
  have hta : t < a := lt_veblen_veblenShift γ t
  have hz_le : zetaDeg stdΩ a ≤ t := by
    rw [zetaDeg_eq stdLadder hT0, hE]
    split_ifs
    · exact Wilken2021.logend_le_self t
    · exact zero_le
  exact ⟨hz_le, hz_le.trans_lt hta⟩

/-! ### Section 2: Exact Repaired-Wilken Tracking Pairs on `a * δ` and `a * δ + z` -/

/-- Exact repaired-Wilken tracking pair on `a * δ` for every shifted binary Veblen ordinal
`a = veblen γ (veblenShift γ t) < Γ₀` (`0 < γ < Γ₀`) and every `0 < δ ≤ γ`:
`trackingPair [a] (a * δ) = (a * δ, (trackingPair [] (lastExp δ)).total)`. -/
theorem shifted_veblen_repaired_scaled_pair {γ t : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ t) < Γ₀) :
    let a := veblen γ (veblenShift γ t)
    ∀ δ : O, 0 < δ → δ ≤ γ →
      trackingPair [a] (a * δ) = (a * δ, (trackingPair [] (lastExp δ)).total) := by
  dsimp only
  let a := veblen γ (veblenShift γ t)
  have E : IsEps a := veblen_isEps_of_pos gp
  have H : a ≤ towerID 1 := eg.le.trans gamma0_le_towerID_one
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have ap : 0 < a := (one_lt_of_eps E).pos
  have γa : γ < a := (lt_veblen_zero_of_lt_gamma0 gΓ).trans_le (veblen_le_veblen_iff_right.2 zero_le)
  obtain ⟨_, _, _, _, hlam⟩ := wilken_lambda_at_shifted_veblen gp gΓ eg
  let T := singletonScope a E ai
  have hcap : T.stack.cap = a * γ + zetaDeg stdΩ a := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = _
    rw [primary_floor, baseΩ_one, hlam]
  have hlam_ins : a * γ + zetaDeg stdΩ a < infOp a := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ ih =>
    intro δp δγ
    have hle_cap : a * δ ≤ T.stack.cap :=
      hcap.symm ▸ (mul_le_mul_right δγ a).trans le_self_add
    have hins : a * δ < infOp a :=
      ((mul_le_mul_right δγ a).trans le_self_add).trans_lt hlam_ins
    by_cases hP : IsAddPrincipal δ
    · obtain ⟨β, hβ⟩ := principal_eq_opow hP.1 hP.2
      have hlast : lastExp δ = β := by rw [← hβ, lastExp_opow]
      rcases eq_zero_or_pos β with rfl | βp
      · have hδ1 : δ = 1 := by rw [← hβ, opow_zero]
        subst hδ1
        rw [mul_one, hlast, trackingPair_empty_zero_total]
        let s : State primaryBlock := ⟨T.stack, a, T.legal,
          by change a ≤ T.stack.cap; simpa only [mul_one] using hle_cap, lt_infOp (.inr E)⟩
        exact (tracking_pair_from_state s (by change [a] ≠ []; simp)).trans
          (repaired_singleton_base E H s rfl rfl)
      · let s : State primaryBlock := ⟨T.stack, a * δ, T.legal, hle_cap, hins⟩
        have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
        change trackingPair [a] (a * δ) = localCountableFix s at F
        rw [F, hlast]
        have P0 : (ω : O) ^ (a + β) = a * δ := by rw [opow_add, E, hβ]
        have Ps : IsAddPrincipal s.x := by
          change IsAddPrincipal (a * δ)
          rw [← P0]
          exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
        have h1δ : 1 < δ := by
          rw [← hβ]
          exact (opow_zero (ω : O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 βp)
        have upper : a < a * δ := by
          simpa only [mul_one] using mul_lt_mul_of_pos_left h1δ ap
        have δa : δ < a := δγ.trans_lt γa
        have B : a * δ < nextEps a := by
          have cp := nextEps_isEps a
          have al := lt_nextEps a
          exact (epsMult₁₉ cp).1 al (δa.trans al)
        have N : ¬ IsEps s.x := fun he => B.not_ge (nextEps_le_of_lt_eps upper he)
        let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
          (s.stack.baseE s.legal) (s.stack.countable_base s.legal) upper s.inside Ps N
        let t' := cutCall s _ J.1 J.2
        have htx : t'.dst.x = β := by
          change log ω ((a * δ) / a) = β
          rw [Ordinal.mul_div_cancel _ ap.ne', ← hβ, log_opow one_lt_omega0]
        have βa : β < a := ((right_le_opow β one_lt_omega0).trans_eq hβ).trans_lt δa
        have βI : β < infOp 1 := βa.trans ai
        let U : State primaryBlock := ⟨.unit, t'.dst.x, trivial,
          by change t'.dst.x ≤ infOp primaryBlock.floor; rw [primary_floor, htx]; exact βI.le,
          by change t'.dst.x < infOp primaryBlock.floor; rw [primary_floor, htx]; exact βI⟩
        have herase : localCountableFix t'.dst = localCountableFix U :=
          repaired_erase_above t'.dst.x t'.dst U a rfl rfl rfl (htx.symm ▸ βa)
        have hU_eq : localCountableFix U = trackingPair [] β := by
          have hcongr : ∀ (s1 s2 : State primaryBlock),
              s1.stack = .unit → s2.stack = .unit → s1.x = s2.x →
              localCountableFix s1 = localCountableFix s2 := by
            rintro ⟨st1, x1, l1, c1, i1⟩ ⟨st2, x2, l2, c2, i2⟩ h1 h2 hx
            dsimp only at h1 h2 hx
            subst h1 h2 hx
            rfl
          let U' : State primaryBlock := ⟨.unit, β, trivial,
            by change β ≤ infOp primaryBlock.floor; rw [primary_floor]; exact βI.le,
            by change β < infOp primaryBlock.floor; rw [primary_floor]; exact βI⟩
          exact (hcongr U U' rfl rfl htx).trans (globalFix_eq_primaryBlock_unit βp βI)
        have k := epsilon_scope_local_principal_before_next (C := primaryBlock) (s := s)
          rfl rfl rfl E H Ps upper B
        have D := congrArg Prod.snd
          (fixed_log (fun y h => (globalFix y (h.trans primaryBlock.small)).2) s Ps upper N)
        change (localCountableFix s).2 = (localCountableFix t'.dst).total at D
        rw [herase, hU_eq] at D
        exact Prod.ext k D
    · let β := log ω δ
      let p : O := (ω : O) ^ β
      let r : O := δ - p
      have hp_le : p ≤ δ := opow_log_le_self ω δp.ne'
      have hp_lt : p < δ := hp_le.lt_of_ne fun heq =>
        hP (heq ▸ ⟨isPrincipal_add_omega0_opow β, (opow_pos β omega0_pos).ne'⟩)
      have hpr : p + r = δ := Ordinal.add_sub_cancel_of_le hp_le
      have hrp : 0 < r := pos_iff_ne_zero.2 fun h0 => hp_lt.not_ge (Ordinal.sub_eq_zero_iff_le.1 h0)
      have hδ_lt_pω : δ < p * ω := by
        change δ < (ω : O) ^ log ω δ * ω
        simpa only [opow_succ] using lt_opow_succ_log_self one_lt_omega0 δ
      have hr_lt_pω : r < p * ω := (hpr ▸ le_add_self).trans_lt hδ_lt_pω
      have hr_lt_δ : r < δ := by
        refine (hpr ▸ le_add_self : r ≤ δ).lt_of_ne fun heq => ?_
        have habs : p + δ = δ := heq ▸ hpr
        exact hδ_lt_pω.not_ge (Ordinal.add_eq_right_iff_mul_omega0_le.1 habs)
      have hsum : a * δ = a * p + a * r := by rw [← hpr, mul_add]
      have hPap : IsAddPrincipal (a * p) := by
        have P0 : (ω : O) ^ (a + β) = a * p := by rw [opow_add, E]
        exact P0 ▸ ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
      have har_pos : 0 < a * r := mul_pos ap hrp
      have hband : a * p + a * r < (a * p) * ω := by
        rw [← hsum, mul_assoc]
        exact mul_lt_mul_of_pos_left hδ_lt_pω ap
      have hV : ValidKappa [a] (a * p + a * r) := by
        apply Or.inr
        refine ⟨T, by simp, Or.inl ⟨?_, ?_⟩⟩
        · change a * p + a * r ≤ T.stack.cap
          rwa [← hsum]
        · rwa [← hsum]
      have hsplit := public_same_principal_band_sum hPap har_pos hband hV
      have hp_pair := ih p hp_lt (opow_pos β omega0_pos) (hp_le.trans δγ)
      have hr_pair := ih r hr_lt_δ hrp (hr_lt_δ.le.trans δγ)
      have hlast : lastExp δ = lastExp r := by
        rw [← hpr]
        exact lastExp_principal_band_add hrp hr_lt_pω
      let u := (trackingPair [] (lastExp p)).total
      have hu_lt_a : u < a :=
        global_trackingPair_total_lt_eps E H (((lastExp_le_self p).trans hp_le).trans_lt (δγ.trans_lt γa))
      have hu_abs : u + a * r = a * r := by
        have h1r : 1 ≤ r := Order.one_le_iff_pos.2 hrp
        have hr1 : 1 + (r - 1) = r := Ordinal.add_sub_cancel_of_le h1r
        calc
          u + a * r = u + a * (1 + (r - 1)) := by rw [hr1]
          _ = u + (a + a * (r - 1)) := by rw [mul_add, mul_one]
          _ = (u + a) + a * (r - 1) := (add_assoc u a _).symm
          _ = a + a * (r - 1) := by rw [(epsP₁₉ E).1.add_eq_right hu_lt_a]
          _ = a * (1 + (r - 1)) := by rw [mul_add, mul_one]
          _ = a * r := by rw [hr1]
      rw [hsum, hsplit, hp_pair, hr_pair, hlast]
      simp only [Pair.total]
      rw [add_assoc, hu_abs, ← hsum]

/-- Exact repaired-Wilken tracking pair on `a * δ + z` for every shifted binary Veblen ordinal
`a = veblen γ (veblenShift γ t) < Γ₀` (`0 < γ < Γ₀`), every `0 < δ ≤ γ`, and every `0 < z < a`
with `z ≤ zetaDeg stdΩ a`:
`trackingPair [a] (a * δ + z) = (a * δ + (trackingPair [] (lastExp δ)).total + (trackingPair [] z).1, (trackingPair [] z).2)`. -/
theorem shifted_veblen_repaired_scaled_add_pair {γ t z : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ t) < Γ₀)
    (zp : 0 < z) (hza : z < veblen γ (veblenShift γ t))
    (hz_le : z ≤ zetaDeg stdΩ (veblen γ (veblenShift γ t))) :
    let a := veblen γ (veblenShift γ t)
    ∀ δ : O, 0 < δ → δ ≤ γ →
      trackingPair [a] (a * δ + z) =
        (a * δ + (trackingPair [] (lastExp δ)).total + (trackingPair [] z).1,
         (trackingPair [] z).2) := by
  dsimp only
  let a := veblen γ (veblenShift γ t)
  have E : IsEps a := veblen_isEps_of_pos gp
  have H : a ≤ towerID 1 := eg.le.trans gamma0_le_towerID_one
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have ap : 0 < a := (one_lt_of_eps E).pos
  have γa : γ < a := (lt_veblen_zero_of_lt_gamma0 gΓ).trans_le (veblen_le_veblen_iff_right.2 zero_le)
  obtain ⟨_, _, _, _, hlam⟩ := wilken_lambda_at_shifted_veblen gp gΓ eg
  let T := singletonScope a E ai
  have hcap : T.stack.cap = a * γ + zetaDeg stdΩ a := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = _
    rw [primary_floor, baseΩ_one, hlam]
  have hlam_ins : a * γ + zetaDeg stdΩ a < infOp a := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  have htz : trackingPair [a] z = trackingPair [] z := singleton_scope_erase_lt E H zp hza
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ ih =>
    intro δp δγ
    have hle_cap : a * δ + z ≤ T.stack.cap :=
      hcap.symm ▸ add_le_add (mul_le_mul_right δγ a) hz_le
    have hins : a * δ + z < infOp a :=
      (add_le_add (mul_le_mul_right δγ a) hz_le).trans_lt hlam_ins
    have hV : ValidKappa [a] (a * δ + z) :=
      Or.inr ⟨T, by simp, Or.inl ⟨by change a * δ + z ≤ T.stack.cap; exact hle_cap, hins⟩⟩
    by_cases hP : IsAddPrincipal δ
    · obtain ⟨β, hβ⟩ := principal_eq_opow hP.1 hP.2
      have hPap : IsAddPrincipal (a * δ) := by
        have P0 : (ω : O) ^ (a + β) = a * δ := by rw [opow_add, E, hβ]
        exact P0 ▸ ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
      have hband : a * δ + z < (a * δ) * ω := by
        have h1 : a * δ + z < a * δ + a * δ :=
          (add_lt_add_iff_left _).2 (hza.trans_le (by
            simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.2 δp) a))
        have h2 : a * δ + a * δ = (a * δ) * 2 := by
          rw [← one_add_one_eq_two, mul_add_one, mul_one]
        exact h1.trans (h2.symm ▸ mul_lt_mul_of_pos_left
          (by exact_mod_cast natCast_lt_omega0 2) (mul_pos ap δp))
      have hsplit := public_same_principal_band_sum hPap zp hband hV
      have hδ_pair := shifted_veblen_repaired_scaled_pair gp gΓ eg δ δp δγ
      rw [hsplit, hδ_pair, htz]
    · let β := log ω δ
      let p : O := (ω : O) ^ β
      let r : O := δ - p
      have hp_le : p ≤ δ := opow_log_le_self ω δp.ne'
      have hp_lt : p < δ := hp_le.lt_of_ne fun heq =>
        hP (heq ▸ ⟨isPrincipal_add_omega0_opow β, (opow_pos β omega0_pos).ne'⟩)
      have hpr : p + r = δ := Ordinal.add_sub_cancel_of_le hp_le
      have hrp : 0 < r := pos_iff_ne_zero.2 fun h0 => hp_lt.not_ge (Ordinal.sub_eq_zero_iff_le.1 h0)
      have hδ_lt_pω : δ < p * ω := by
        change δ < (ω : O) ^ log ω δ * ω
        simpa only [opow_succ] using lt_opow_succ_log_self one_lt_omega0 δ
      have hr_lt_pω : r < p * ω := (hpr ▸ le_add_self).trans_lt hδ_lt_pω
      have hr_lt_δ : r < δ := by
        refine (hpr ▸ le_add_self : r ≤ δ).lt_of_ne fun heq => ?_
        have habs : p + δ = δ := heq ▸ hpr
        exact hδ_lt_pω.not_ge (Ordinal.add_eq_right_iff_mul_omega0_le.1 habs)
      have hsum : a * δ + z = a * p + (a * r + z) := by
        rw [← hpr, mul_add, add_assoc]
      have hPap : IsAddPrincipal (a * p) := by
        have P0 : (ω : O) ^ (a + β) = a * p := by rw [opow_add, E]
        exact P0 ▸ ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
      have harz_pos : 0 < a * r + z := zp.trans_le le_add_self
      have hband : a * p + (a * r + z) < (a * p) * ω := by
        rw [← hsum]
        have hδ1_lt : δ + 1 < p * ω := by
          have hpω_eq : p * ω = (ω : O) ^ (β + 1) := (opow_add_one ω β).symm
          rw [hpω_eq]
          have h1_lt : (1 : O) < (ω : O) ^ (β + 1) :=
            (opow_zero (ω : O)).symm.trans_lt
              ((opow_lt_opow_iff_right one_lt_omega0).2 (zero_le.trans_lt (lt_add_one β)))
          exact (isPrincipal_add_omega0_opow (β + 1)) (hpω_eq ▸ hδ_lt_pω) h1_lt
        calc
          a * δ + z < a * δ + a := (add_lt_add_iff_left _).2 hza
          _ = a * (δ + 1) := (mul_add_one a δ).symm
          _ < a * (p * ω) := mul_lt_mul_of_pos_left hδ1_lt ap
          _ = (a * p) * ω := (mul_assoc a p ω).symm
      have hsplit := public_same_principal_band_sum hPap harz_pos hband (hsum ▸ hV)
      have hp_pair := shifted_veblen_repaired_scaled_pair gp gΓ eg p (opow_pos β omega0_pos) (hp_le.trans δγ)
      have hr_pair := ih r hr_lt_δ hrp (hr_lt_δ.le.trans δγ)
      have hlast : lastExp δ = lastExp r := by
        rw [← hpr]
        exact lastExp_principal_band_add hrp hr_lt_pω
      let u := (trackingPair [] (lastExp p)).total
      have hu_lt_a : u < a :=
        global_trackingPair_total_lt_eps E H (((lastExp_le_self p).trans hp_le).trans_lt (δγ.trans_lt γa))
      have hu_abs : u + a * r = a * r := by
        have h1r : 1 ≤ r := Order.one_le_iff_pos.2 hrp
        have hr1 : 1 + (r - 1) = r := Ordinal.add_sub_cancel_of_le h1r
        calc
          u + a * r = u + a * (1 + (r - 1)) := by rw [hr1]
          _ = u + (a + a * (r - 1)) := by rw [mul_add, mul_one]
          _ = (u + a) + a * (r - 1) := (add_assoc u a _).symm
          _ = a + a * (r - 1) := by rw [(epsP₁₉ E).1.add_eq_right hu_lt_a]
          _ = a * (1 + (r - 1)) := by rw [mul_add, mul_one]
          _ = a * r := by rw [hr1]
      rw [hsum, hsplit, hp_pair, hr_pair, hlast]
      simp only [Pair.total]
      have hfst : a * p + u + (a * r + (trackingPair [] (lastExp r)).total + (trackingPair [] z).1) =
          a * δ + (trackingPair [] (lastExp r)).total + (trackingPair [] z).1 := by
        have h1 : a * p + a * r = a * δ := by rw [← mul_add, hpr]
        calc
          a * p + u + (a * r + (trackingPair [] (lastExp r)).total + (trackingPair [] z).1)
              = a * p + (u + a * r) + (trackingPair [] (lastExp r)).total + (trackingPair [] z).1 := by
                simp only [add_assoc]
          _ = a * p + a * r + (trackingPair [] (lastExp r)).total + (trackingPair [] z).1 := by
                rw [hu_abs]
          _ = a * δ + (trackingPair [] (lastExp r)).total + (trackingPair [] z).1 := by
                rw [h1]
      rw [hfst]

/-- Exact repaired-Wilken `trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)` total at every shifted
binary Veblen ordinal `a = veblen γ (veblenShift γ t) < Γ₀` (`0 < γ < Γ₀`). -/
theorem shifted_veblen_repaired_lambda_total {γ t : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ t) < Γ₀) :
    let a := veblen γ (veblenShift γ t)
    (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total =
      a * γ + (trackingPair [] (lastExp γ)).total + (trackingPair [] (zetaDeg stdΩ a)).total := by
  dsimp only
  let a := veblen γ (veblenShift γ t)
  obtain ⟨_, _, _, _, hlam⟩ := wilken_lambda_at_shifted_veblen gp gΓ eg
  rw [hlam]
  rcases eq_zero_or_pos (zetaDeg stdΩ a) with hz0 | hzp
  · rw [hz0, add_zero, trackingPair_empty_zero_total, add_zero,
      shifted_veblen_repaired_scaled_pair gp gΓ eg γ gp le_rfl]
  · have hza : zetaDeg stdΩ a < a := (zetaDeg_lt_shifted_veblen gp gΓ eg).2
    rw [shifted_veblen_repaired_scaled_add_pair gp gΓ eg hzp hza le_rfl γ gp le_rfl]
    simp only [Pair.total, add_assoc]
    rfl

/-! ### Section 3: Exact Repaired-Wilken Global Wall for EVERY Epsilon `a < Γ₀` -/

/-- **Exact closed-form repaired-Wilken global wall at EVERY shifted binary Veblen ordinal
`a = veblen γ (veblenShift γ t) < Γ₀` (`0 < γ < Γ₀`)**:
`(trackingPair [] a).total = a * ω^γ + a * γ + (trackingPair [] (lastExp γ)).total + (trackingPair [] (zetaDeg stdΩ a)).total`. -/
theorem shifted_veblen_repaired_global_wall_exact {γ t : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ t) < Γ₀) :
    let a := veblen γ (veblenShift γ t)
    (trackingPair [] a).total =
      a * (ω : O) ^ γ + a * γ + (trackingPair [] (lastExp γ)).total +
        (trackingPair [] (zetaDeg stdΩ a)).total := by
  dsimp only
  let a := veblen γ (veblenShift γ t)
  have E : IsEps a := veblen_isEps_of_pos gp
  have H : a ≤ towerID 1 := eg.le.trans gamma0_le_towerID_one
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have hkap : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hμ : muBase 1 a = (ω : O) ^ γ := wilken_mu_at_shifted_veblen gp gΓ eg
  have hμ_gt1 : (1 : O) < muBase 1 a := by
    rw [hμ]
    exact (opow_zero (ω : O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 gp)
  have γa : γ < a := (lt_veblen_zero_of_lt_gamma0 gΓ).trans_le (veblen_le_veblen_iff_right.2 zero_le)
  have hμ_lt_a : (ω : O) ^ γ < a := by
    rw [← E]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 γa
  have hnu : fixedOps.nu [a] (muBase 1 a) = a * (ω : O) ^ γ := by
    rw [hμ]
    exact repaired_principal_nu_next_epsilon E H
      ⟨isPrincipal_add_omega0_opow γ, (opow_pos γ omega0_pos).ne'⟩
      (hμ ▸ hμ_gt1) hμ.ge (hμ_lt_a.le.trans (lt_nextEps a).le)
      (singletonScope a E ai) (singleton_scope_mu E ai)
  rw [global_epsilon_wall_formula E ai hμ_gt1, hkap, hnu,
    shifted_veblen_repaired_lambda_total gp gΓ eg]
  have hP : IsPrincipal (· + ·) (a * (ω : O) ^ γ) := by
    have P0 : (ω : O) ^ (a + γ) = a * (ω : O) ^ γ := by rw [opow_add, E]
    exact P0 ▸ isPrincipal_add_omega0_opow _
  have ha_lt : a < a * (ω : O) ^ γ :=
    (mul_one a).symm.trans_lt (mul_lt_mul_of_pos_left (hμ ▸ hμ_gt1) (one_lt_of_eps E).pos)
  rw [← add_assoc a (a * (ω : O) ^ γ), hP.add_eq_right ha_lt,
    ← add_assoc (a * (ω : O) ^ γ), ← add_assoc (a * (ω : O) ^ γ)]

/-- **Universal exact repaired-Wilken global wall for EVERY epsilon ordinal `a < Γ₀`**:
every `a < Γ₀` with `IsEps a` has a canonical representation `a = φ(γ, veblenShift γ t)`
with `0 < γ < Γ₀` and satisfies the exact closed-form wall formula. -/
theorem all_eps_below_gamma0_repaired_global_wall {a : O} (aΓ : a < Γ₀) (E : IsEps a) :
    ∃ γ < Γ₀, 0 < γ ∧ ∃ t : O,
      a = veblen γ (veblenShift γ t) ∧
      muBase 1 a = (ω : O) ^ γ ∧
      lambdaOp stdΩ (baseΩ a) a = a * γ + zetaDeg stdΩ a ∧
      (trackingPair [] a).total =
        a * (ω : O) ^ γ + a * γ + (trackingPair [] (lastExp γ)).total +
          (trackingPair [] (zetaDeg stdΩ a)).total := by
  obtain ⟨γ, gΓ, gp, t, heq, _⟩ := last_veblen_level_of_eps_below_gamma aΓ E
  refine ⟨γ, gΓ, gp, t, heq.symm, ?_, ?_, ?_⟩
  · rw [← heq]; exact wilken_mu_at_shifted_veblen gp gΓ (heq.trans_lt aΓ)
  · rw [← heq]; exact (wilken_lambda_at_shifted_veblen gp gΓ (heq.trans_lt aΓ)).2.2.2.2
  · rw [← heq]; exact shifted_veblen_repaired_global_wall_exact gp gΓ (heq.trans_lt aΓ)

/-- Specialization at every successor-shifted `a = φ(γ, veblenShift γ (s + 1)) < Γ₀` (`0 < γ < Γ₀`):
`zetaDeg = 0` and `(trackingPair [] a).total = a * ω^γ + a * γ + (trackingPair [] (lastExp γ)).total`. -/
theorem shifted_veblen_repaired_wall_succ {γ s : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ (s + 1)) < Γ₀) :
    let a := veblen γ (veblenShift γ (s + 1))
    (trackingPair [] a).total =
      a * (ω : O) ^ γ + a * γ + (trackingPair [] (lastExp γ)).total := by
  dsimp only
  have W := shifted_veblen_repaired_global_wall_exact gp gΓ eg
  dsimp only at W
  rw [(wilken_lambda_at_succ_shifted_veblen gp gΓ eg).1, trackingPair_empty_zero_total, add_zero] at W
  exact W

/-- Specialization at every `ω`-shifted `a = φ(γ, ω)` (`0 < γ < Γ₀`):
`zetaDeg = 1` and `(trackingPair [] a).total = a * ω^γ + a * γ + (trackingPair [] (lastExp γ)).total + 1`. -/
theorem shifted_veblen_repaired_wall_omega {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀) :
    let a := veblen γ ω
    (trackingPair [] a).total =
      a * (ω : O) ^ γ + a * γ + (trackingPair [] (lastExp γ)).total + 1 := by
  dsimp only
  have hω_lt_v0 : (ω : O) < veblen γ 0 := by
    have E0 : IsEps (veblen γ 0) := veblen_isEps_of_pos gp
    calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one ω).symm
      _ < (ω : O) ^ veblen γ 0 := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps E0)
      _ = veblen γ 0 := E0
  have hsh : veblenShift γ ω = ω :=
    WilkenBridgeFiniteVeblenBands.veblenShift_eq_self_of_lt_veblen_zero hω_lt_v0
  have eg : veblen γ (veblenShift γ ω) < Γ₀ := by
    rw [hsh]
    exact veblen_lt_gamma0_of_lt gΓ omega0_lt_gamma0_local
  have W := shifted_veblen_repaired_global_wall_exact gp gΓ eg
  dsimp only at W
  rw [hsh, (wilken_lambda_at_omega_shifted_veblen gp gΓ).1, trackingPair_empty_one_total] at W
  exact W

/-- **First explicit non-absorptive `lastExp γ` + `zetaDeg` interaction at `a = φ(ω, ω)`**:
`lambdaOp = a * ω + 1`, while `(trackingPair [] (φ(ω, ω))).total = a * ω^ω + a * ω + 2`
(both `lastExp ω = 1` and `zetaDeg = 1` contribute `+ 1` without absorption!). -/
theorem phi_omega_omega_repaired_wall_exact :
    let a := veblen (ω : O) ω
    zetaDeg stdΩ a = 1 ∧
    lambdaOp stdΩ (baseΩ a) a = a * ω + 1 ∧
    (trackingPair [] a).total = a * (ω : O) ^ (ω : O) + a * ω + 2 := by
  dsimp only
  obtain ⟨hz, hlam⟩ := wilken_lambda_at_omega_shifted_veblen omega0_pos omega0_lt_gamma0_local
  have W := shifted_veblen_repaired_wall_omega omega0_pos omega0_lt_gamma0_local
  dsimp only at W
  have hlastω : lastExp (ω : O) = 1 := by
    simpa only [opow_one] using lastExp_opow (1 : O)
  rw [hlastω, trackingPair_empty_one_total, add_assoc, one_add_one_eq_two] at W
  exact ⟨hz, hlam, W⟩

/-! ### Section 4: Universal Native / Repaired-Wilken Bridge & Wall Dichotomy for ALL `a < Γ₀` -/

/-- **Unconditional native / repaired-Wilken bridge across EVERY shifted binary Veblen ordinal
`a = veblen γ (veblenShift γ t) < Γ₀` (`0 < γ < Γ₀`)**:
- exact `κ`-agreement `kappaVal R a = fixedOps.kappa [] a = a`,
- `muBase 1 a = ω^γ ≤ muVal R a < a`,
- full Wilken-domain `ν`-agreement `∀ ξ ≤ ω^γ, nuVal R a ξ = fixedOps.nu [a] ξ`
  with `nuVal R a (ω^γ) = fixedOps.nu [a] (ω^γ) = a * ω^γ`,
- exact repaired-Wilken global wall
  `(trackingPair [] a).total = a * ω^γ + a * γ + (trackingPair [] (lastExp γ)).total + (trackingPair [] (zetaDeg stdΩ a)).total`,
- unconditional native wall lower bound `a * ω^γ + a * γ ≤ lhVal a`,
- strict repaired-wall ceiling `(trackingPair [] a).total < a * ω^γ + a * (γ + 1)`. -/
theorem shifted_veblen_all_gamma_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ t : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ t) < Γ₀) :
    let a := veblen γ (veblenShift γ t)
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = (ω : O) ^ γ ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < a ∧
    (∀ ξ ≤ (ω : O) ^ γ, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    nuVal R a ((ω : O) ^ γ) = a * (ω : O) ^ γ ∧
    fixedOps.nu [a] ((ω : O) ^ γ) = a * (ω : O) ^ γ ∧
    (trackingPair [] a).total =
      a * (ω : O) ^ γ + a * γ + (trackingPair [] (lastExp γ)).total +
        (trackingPair [] (zetaDeg stdΩ a)).total ∧
    a * (ω : O) ^ γ + a * γ ≤ lhVal a ∧
    (trackingPair [] a).total < a * (ω : O) ^ γ + a * (γ + 1) := by
  let a := veblen γ (veblenShift γ t)
  have E : IsEps a := veblen_isEps_of_pos gp
  have aA : a < A := eg.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have H : a ≤ towerID 1 := eg.le.trans gamma0_le_towerID_one
  have nkap : kappaVal R a = a :=
    HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
      (HeightChainUpper.index 1 ▸ H) E
  have wkap : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hμW : muBase 1 a = (ω : O) ^ γ := wilken_mu_at_shifted_veblen gp gΓ eg
  have hμ_ge : (ω : O) ^ γ ≤ muVal R a :=
    native_mu_ge_veblen_below_A hR γ gp (veblenShift γ t) aA
  have hμ_small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a eg E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have hnu_all : ∀ ξ ≤ (ω : O) ^ γ, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    native_repaired_nu_entire_common_domain hR aA E H nkap ξ (hξ.trans hμ_ge) (hμW.symm ▸ hξ)
  have hnu_nat : nuVal R a ((ω : O) ^ γ) = a * (ω : O) ^ γ := by
    have N := nuVal_power_exact_of_small hR aA E hμ_small gp hμ_ge
    rwa [nkap] at N
  have hnu_wil : fixedOps.nu [a] ((ω : O) ^ γ) = a * (ω : O) ^ γ :=
    (hnu_all _ le_rfl).symm.trans hnu_nat
  have hwall_rep : (trackingPair [] a).total =
      a * (ω : O) ^ γ + a * γ + (trackingPair [] (lastExp γ)).total +
        (trackingPair [] (zetaDeg stdΩ a)).total :=
    shifted_veblen_repaired_global_wall_exact gp gΓ eg
  have γa : γ < a := (lt_veblen_zero_of_lt_gamma0 gΓ).trans_le (veblen_le_veblen_iff_right.2 zero_le)
  have htail1_lt : (trackingPair [] (lastExp γ)).total < a :=
    global_trackingPair_total_lt_eps E H ((lastExp_le_self γ).trans_lt γa)
  have htail2_lt : (trackingPair [] (zetaDeg stdΩ a)).total < a :=
    global_trackingPair_total_lt_eps E H (zetaDeg_lt_shifted_veblen gp gΓ eg).2
  have htail_sum_lt : (trackingPair [] (lastExp γ)).total +
      (trackingPair [] (zetaDeg stdΩ a)).total < a :=
    (epsP₁₉ E).1 htail1_lt htail2_lt
  have hrep_ceil : (trackingPair [] a).total < a * (ω : O) ^ γ + a * (γ + 1) := by
    rw [hwall_rep, add_assoc (a * (ω : O) ^ γ + a * γ),
      mul_add_one, ← add_assoc (a * (ω : O) ^ γ) (a * γ) a]
    exact (add_lt_add_iff_left _).2 htail_sum_lt
  have hnat_lo : a * (ω : O) ^ γ + a * γ ≤ lhVal a := by
    rcases hμ_ge.eq_or_lt with heq | hlt
    · have W := (terminal_wall_power_bounds hR aA E gp heq hμ_small).1
      simpa only [powerTail, nkap, mul_add, add_zero] using W
    · obtain ⟨η, ηp, hη⟩ := muVal_exists_opow hR aA E
      have hγη : γ < η := (opow_lt_opow_iff_right one_lt_omega0).1 (hη ▸ hlt)
      have hγ1_le : γ + 1 ≤ η := Order.add_one_le_of_lt hγη
      have hnu_η : nuVal R a ((ω : O) ^ η) = a * (ω : O) ^ η := by
        have N := nuVal_power_exact_of_small hR aA E hμ_small ηp hη.ge
        rwa [nkap] at N
      have hnu_le_lh : a * (ω : O) ^ η ≤ lhVal a := by
        obtain ⟨a1, ai⟩ := DotAnswerCoreWall.admissible_epsilon E
        rw [← hnu_η, ← hη]
        exact (nuVal_le_lh2_le_lhVal hR a1 aA ai le_rfl).1.trans
          (nuVal_le_lh2_le_lhVal hR a1 aA ai le_rfl).2.1
      have hγ_lt : a * γ < a * (ω : O) ^ γ * ω := by
        rw [mul_assoc]
        have h1 : γ < (ω : O) ^ γ * ω :=
          (right_le_opow γ one_lt_omega0).trans_lt
            (by simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 (opow_pos γ omega0_pos))
        exact mul_lt_mul_of_pos_left h1 (one_lt_of_eps E).pos
      have hsum_lt : a * (ω : O) ^ γ + a * γ < a * (ω : O) ^ (γ + 1) := by
        have hP : IsPrincipal (· + ·) (a * (ω : O) ^ (γ + 1)) := by
          have P0 : (ω : O) ^ (a + (γ + 1)) = a * (ω : O) ^ (γ + 1) := by rw [opow_add, E]
          exact P0 ▸ isPrincipal_add_omega0_opow _
        have h1 : a * (ω : O) ^ γ < a * (ω : O) ^ (γ + 1) :=
          mul_lt_mul_of_pos_left ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one γ))
            (one_lt_of_eps E).pos
        have h2 : a * γ < a * (ω : O) ^ (γ + 1) := by
          simpa only [opow_add_one, mul_assoc] using hγ_lt
        exact hP h1 h2
      exact (hsum_lt.le.trans (mul_le_mul_right (opow_le_opow_right omega0_pos hγ1_le) a)).trans hnu_le_lh
  exact ⟨nkap.trans wkap.symm, wkap, hμW, hμW.symm ▸ hμ_ge, hμ_small, hnu_all, hnu_nat, hnu_wil,
    hwall_rep, hnat_lo, hrep_ceil⟩

/-- **Sharp native vs repaired-Wilken wall dichotomy across EVERY shifted binary Veblen ordinal
`a = veblen γ (veblenShift γ t) < Γ₀` (`0 < γ < Γ₀`)**:
- If `muVal R a = ω^γ`, then BOTH `lhVal a` and `(trackingPair [] a).total` lie inside the single
  width-`a` window `[a * ω^γ + a * γ, a * ω^γ + a * (γ + 1))`.
- If `ω^γ < muVal R a`, then `(trackingPair [] a).total < lhVal a` strictly. -/
theorem shifted_veblen_wall_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ t : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ t) < Γ₀) :
    let a := veblen γ (veblenShift γ t)
    (muVal R a = (ω : O) ^ γ →
      a * (ω : O) ^ γ + a * γ ≤ lhVal a ∧
      lhVal a < a * (ω : O) ^ γ + a * (γ + 1) ∧
      a * (ω : O) ^ γ + a * γ ≤ (trackingPair [] a).total ∧
      (trackingPair [] a).total < a * (ω : O) ^ γ + a * (γ + 1)) ∧
    ((ω : O) ^ γ < muVal R a →
      (trackingPair [] a).total < lhVal a) := by
  let a := veblen γ (veblenShift γ t)
  have E : IsEps a := veblen_isEps_of_pos gp
  have aA : a < A := eg.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have H := shifted_veblen_all_gamma_bridge hR gp gΓ eg
  have nkap : kappaVal R a = a := H.1.trans H.2.1
  have hμ_small : muVal R a < a := H.2.2.2.2.1
  have hwall_rep := H.2.2.2.2.2.2.2.2.1
  have hnat_lo := H.2.2.2.2.2.2.2.2.2.1
  have hrep_ceil := H.2.2.2.2.2.2.2.2.2.2
  constructor
  · intro hμ_eq
    have W := (terminal_wall_power_bounds hR aA E gp hμ_eq.symm hμ_small).2
    have hnat_hi : lhVal a < a * (ω : O) ^ γ + a * (γ + 1) := by
      simpa only [powerTail, nkap, mul_add, mul_add_one, mul_one, add_assoc] using W
    have hrep_lo : a * (ω : O) ^ γ + a * γ ≤ (trackingPair [] a).total := by
      rw [hwall_rep, add_assoc (a * (ω : O) ^ γ + a * γ)]
      exact le_self_add
    exact ⟨hnat_lo, hnat_hi, hrep_lo, hrep_ceil⟩
  · intro hμ_gt
    obtain ⟨η, ηp, hη⟩ := muVal_exists_opow hR aA E
    have hγη : γ < η := (opow_lt_opow_iff_right one_lt_omega0).1 (hη ▸ hμ_gt)
    have hγ1_le : γ + 1 ≤ η := Order.add_one_le_of_lt hγη
    have hnu_η : nuVal R a ((ω : O) ^ η) = a * (ω : O) ^ η := by
      have N := nuVal_power_exact_of_small hR aA E hμ_small ηp hη.ge
      rwa [nkap] at N
    have hnu_le_lh : a * (ω : O) ^ η ≤ lhVal a := by
      obtain ⟨a1, ai⟩ := DotAnswerCoreWall.admissible_epsilon E
      rw [← hnu_η, ← hη]
      exact (nuVal_le_lh2_le_lhVal hR a1 aA ai le_rfl).1.trans
        (nuVal_le_lh2_le_lhVal hR a1 aA ai le_rfl).2.1
    have hγ1_lt : a * (γ + 1) < a * (ω : O) ^ (γ + 1) := by
      have h1 : γ + 1 < (ω : O) ^ (γ + 1) := by
        rw [opow_add_one]
        have hle : γ ≤ (ω : O) ^ γ := right_le_opow γ one_lt_omega0
        have hlt1 : γ + 1 ≤ (ω : O) ^ γ + 1 := add_le_add_left hle 1
        have hlt2 : (ω : O) ^ γ + 1 < (ω : O) ^ γ * ω := by
          calc
            (ω : O) ^ γ + 1 < (ω : O) ^ γ + (ω : O) ^ γ :=
              (add_lt_add_iff_left _).2 ((opow_zero (ω : O)).symm.trans_lt
                ((opow_lt_opow_iff_right one_lt_omega0).2 gp))
            _ = (ω : O) ^ γ * 2 := by rw [← one_add_one_eq_two, mul_add_one, mul_one]
            _ < (ω : O) ^ γ * ω :=
              mul_lt_mul_of_pos_left (by exact_mod_cast natCast_lt_omega0 2) (opow_pos γ omega0_pos)
        exact hlt1.trans_lt hlt2
      exact mul_lt_mul_of_pos_left h1 (one_lt_of_eps E).pos
    have hP : IsPrincipal (· + ·) (a * (ω : O) ^ (γ + 1)) := by
      have P0 : (ω : O) ^ (a + (γ + 1)) = a * (ω : O) ^ (γ + 1) := by rw [opow_add, E]
      exact P0 ▸ isPrincipal_add_omega0_opow _
    have h1 : a * (ω : O) ^ γ < a * (ω : O) ^ (γ + 1) :=
      mul_lt_mul_of_pos_left ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one γ))
        (one_lt_of_eps E).pos
    have hceil_lt : a * (ω : O) ^ γ + a * (γ + 1) < a * (ω : O) ^ (γ + 1) := hP h1 hγ1_lt
    exact (hrep_ceil.trans hceil_lt).trans_le
      ((mul_le_mul_right (opow_le_opow_right omega0_pos hγ1_le) a).trans hnu_le_lh)

/-- **Universal native / repaired-Wilken bridge for EVERY epsilon ordinal `a < Γ₀`**:
without naming any anchor family, every `a < Γ₀` with `IsEps a` satisfies exact `κ`-agreement,
`muBase 1 a ≤ muVal R a < a`, full Wilken-domain `ν`-agreement `∀ ξ ≤ muBase 1 a`, and
`a * muBase 1 a + a * log ω (muBase 1 a) ≤ lhVal a`, plus the exact repaired-Wilken wall
and sharp dichotomy. -/
theorem all_eps_below_gamma0_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (aΓ : a < Γ₀) (E : IsEps a) :
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < a ∧
    (∀ ξ ≤ muBase 1 a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    (muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a) := by
  obtain ⟨γ, gΓ, gp, t, heq, _⟩ := last_veblen_level_of_eps_below_gamma aΓ E
  have H := shifted_veblen_all_gamma_bridge hR gp gΓ (heq.trans_lt aΓ)
  have D := shifted_veblen_wall_dichotomy hR gp gΓ (heq.trans_lt aΓ)
  dsimp only at H D
  rw [heq] at H D
  refine ⟨H.1, H.2.1, H.2.2.2.1, H.2.2.2.2.1, ?_, ?_⟩
  · intro ξ hξ
    exact H.2.2.2.2.2.1 ξ (H.2.2.1 ▸ hξ)
  · intro hlt
    exact D.2 (H.2.2.1 ▸ hlt)

/-! ### Section 5: `R1Calculator` `by decide` Checks Below `ε₀` -/

section NumericBelowEps0
open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaPlus2 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 2 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaSqEnd : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero), by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 .zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 (.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero)), by decide⟩

theorem r1calc_one_endpoint : endpoint nOne.val = nOne.val := by decide
theorem r1calc_two_endpoint : endpoint nTwo.val = nTwo.val := by decide
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_interval : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_omegaPlus1_endpoint : endpoint nOmegaPlus1.val = nOmegaPlus1.val := by decide
theorem r1calc_omegaPlus2_endpoint : endpoint nOmegaPlus2.val = nOmegaPlus2.val := by decide
theorem r1calc_omegaSq_endpoint : endpoint nOmegaSq.val = nOmegaSqEnd.val := by decide
theorem r1calc_omegaSq_interval : intervalCheck nOmegaSq nOmegaSqEnd = true := by decide
theorem r1calc_omegaPowOmega_endpoint : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide
theorem r1calc_omegaPowOmega_interval : intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by decide

end NumericBelowEps0

#print axioms singleton_scope_erase_lt
#print axioms zetaDeg_lt_shifted_veblen
#print axioms shifted_veblen_repaired_scaled_pair
#print axioms shifted_veblen_repaired_scaled_add_pair
#print axioms shifted_veblen_repaired_lambda_total
#print axioms shifted_veblen_repaired_global_wall_exact
#print axioms all_eps_below_gamma0_repaired_global_wall
#print axioms shifted_veblen_repaired_wall_succ
#print axioms shifted_veblen_repaired_wall_omega
#print axioms phi_omega_omega_repaired_wall_exact
#print axioms shifted_veblen_all_gamma_bridge
#print axioms shifted_veblen_wall_dichotomy
#print axioms all_eps_below_gamma0_bridge
#print axioms r1calc_one_endpoint
#print axioms r1calc_two_endpoint
#print axioms r1calc_omega_endpoint
#print axioms r1calc_omega_interval
#print axioms r1calc_omegaPlus1_endpoint
#print axioms r1calc_omegaPlus2_endpoint
#print axioms r1calc_omegaSq_endpoint
#print axioms r1calc_omegaSq_interval
#print axioms r1calc_omegaPowOmega_endpoint
#print axioms r1calc_omegaPowOmega_interval

end
end LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowGamma0Walls
