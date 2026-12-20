import LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls
import LogicUnity.CrossRepo.DotWilkenBridgeFirstArithmeticWall
import LogicUnity.CrossRepo.DotWilkenBridgeDepthCone
import LogicUnity.CrossRepo.HeightStopsTernaryVeblen
import LogicUnity.CrossRepo.HeightChainUpperExact
import R1Calculator

/-!
# WILKEN-BRIDGE: Exact Repaired-Wilken Global Wall Recursion and Unconditional
`κ`/`μ`/`ν`/Wall Bridge Across All Positive Binary Veblen Zero-Anchors `φ(γ, 0)` (`0 < γ < Γ₀`)

Proves unconditionally for every `0 < γ < Γ₀` (with `a := veblen γ 0`) and every `R : Rows`
with `presents (· ≤ 2) false R`:
1. **`global_trackingPair_total_lt_eps`**: for every `IsEps a` with `a ≤ towerID 1` and every
   `β < a`, `(trackingPair [] β).total < a`.
2. **`veblen_zero_repaired_scaled_pair`**: for every `0 < δ ≤ γ`,
   `trackingPair [a] (a * δ) = (a * δ, (trackingPair [] (lastExp δ)).total)`,
   where `lastExp δ := log ω (lastSplit δ).2` is the exponent of the last Cantor-Normal-Form
   summand of `δ`. In particular (`veblen_zero_repaired_lambda_pair`):
   `trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * γ, (trackingPair [] (lastExp γ)).total)`.
3. **`veblen_zero_repaired_global_wall_exact`**: exact closed-form repaired-Wilken global wall
   for ALL `0 < γ < Γ₀`:
   `(trackingPair [] a).total = a * (ω : O) ^ γ + a * γ + (trackingPair [] (lastExp γ)).total`,
   with exact corollaries for:
   - every successor `γ = η + 1 < Γ₀`: `(trackingPair [] a).total = a * ω^(η+1) + a * (η + 1)`,
   - every principal `γ = ω^β < Γ₀`: `(trackingPair [] a).total = a * ω^(ω^β) + a * ω^β + (trackingPair [] β).total`,
   - every epsilon `γ < Γ₀` (including the entire iterated Veblen zero-tower `φ(φ(...(ε₀, 0)...), 0)`):
     `(trackingPair [] a).total = a * γ * 2 + (trackingPair [] γ).total`.
4. **`veblen_zero_all_gamma_bridge` & `veblen_zero_wall_dichotomy`**: unconditional native/repaired
   bridge at every `a = φ(γ, 0)` (`0 < γ < Γ₀`):
   - `kappaVal R a = fixedOps.kappa [] a = a`,
   - `muBase 1 a = ω^γ ≤ muVal R a < a`,
   - full Wilken-domain `ν`-agreement `∀ ξ ≤ ω^γ, nuVal R a ξ = fixedOps.nu [a] ξ`
     with `nuVal R a (ω^γ) = fixedOps.nu [a] (ω^γ) = a * ω^γ`,
   - unconditional native lower bound `a * ω^γ + a * γ ≤ lhVal a` (so `(trackingPair [] a).total ≤ lhVal a`
     for all successor `γ = η + 1 < Γ₀`),
   - sharp dichotomy: if `muVal R a = ω^γ` then both `lhVal a` and `(trackingPair [] a).total` lie in
     `[a * ω^γ + a * γ, a * ω^γ + a * (γ + 1))`; if `ω^γ < muVal R a` then `(trackingPair [] a).total < lhVal a`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeTransfiniteVeblenZeroWalls

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt isSuccLimit_gamma0_local
  bigTheta_std_two_two_zero_eq_gamma0 lt_veblen_zero_of_lt_gamma0)
open DotWilkenBridgeVeblenAnchors (wilken_mu_at_veblen_zero)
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
open DotWilkenBridgeDepthCone (local_kappa_depth_below)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open WilkenBridgeVeblenZeroWalls (veblen_zero_lambda_exact)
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

/-! ### Section 1: Basic Helper Lemmas on `Γ₀`, `lastExp`, and Global Depth Bounds -/

private theorem gamma0_le_towerID_one : (Γ₀ : O) ≤ towerID 1 := by
  rw [← bigTheta_std_two_two_zero_eq_gamma0, DotWilkenHeight.towerID_eq_thetaSup]
  exact (lt_thetaSup (n := 2) (j := 0) stdLadder (by decide) 2).le

private theorem veblen_zero_isEps {γ : O} (gp : 0 < γ) : IsEps (veblen γ 0) :=
  (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp 0)

private theorem veblen_zero_lt_gamma0 {γ : O} (gΓ : γ < Γ₀) : veblen γ 0 < Γ₀ :=
  veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt

/-- Exponent of the last Cantor-Normal-Form summand of `δ`. -/
def lastExp (δ : O) : O :=
  log ω (lastSplit δ).2

theorem lastExp_zero : lastExp 0 = 0 := by
  unfold lastExp
  have hno : ¬ ∃ p : O × O, IsLastSplit p.1 p.2 (0 : O) := by
    rintro ⟨⟨a, b⟩, hs⟩
    exact hs.2.2.1 (Ordinal.add_eq_zero_iff.1 hs.1.symm).2
  have h : (lastSplit (0 : O)).2 = 0 := by
    unfold lastSplit
    rw [dif_neg hno]
  rw [h, log_zero_right]

theorem lastExp_add_one (η : O) : lastExp (η + 1) = 0 := by
  unfold lastExp
  have hs : IsLastSplit η 1 (η + 1) := ⟨rfl, isPrincipal_add_one, one_ne_zero, one_dvd η⟩
  rw [lastSplit_eq hs, log_one_right]

theorem lastExp_opow (β : O) : lastExp ((ω : O) ^ β) = β := by
  unfold lastExp
  have hs : IsLastSplit 0 ((ω : O) ^ β) ((ω : O) ^ β) :=
    ⟨(zero_add _).symm, isPrincipal_add_omega0_opow β, (opow_pos β omega0_pos).ne', dvd_zero _⟩
  rw [lastSplit_eq hs, log_opow one_lt_omega0]

theorem lastExp_of_isEps {γ : O} (E : IsEps γ) : lastExp γ = γ := by
  conv_lhs => rw [← E]
  exact lastExp_opow γ

theorem lastExp_le_self (δ : O) : lastExp δ ≤ δ := by
  unfold lastExp
  exact (log_le_self ω _).trans (Wilken2021.lastSplit_snd_le_self δ)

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

private theorem trackingPair_empty_zero_total : (trackingPair [] (0 : O)).total = 0 := by
  have zCt : (0 : O) < ω₁ :=
    zero_lt_one.trans ((one_lt_of_eps (opow_infOp (.inl rfl))).trans
      (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0)))
  have h0 : globalFix (0 : O) zCt = (0, 0) := by
    simpa only [Nat.cast_zero] using global_nat 0 zCt
  rw [trackingPair, if_pos rfl, dif_pos zCt, h0]
  simp [Pair.total]

/-- For every epsilon `a ≤ towerID 1` and every `β < a`, the global repaired-Wilken total
`(trackingPair [] β).total` is strictly below `a`. -/
theorem global_trackingPair_total_lt_eps {a β : O} (E : IsEps a) (H : a ≤ towerID 1) (hβ : β < a) :
    (trackingPair [] β).total < a := by
  rcases eq_zero_or_pos β with rfl | βp
  · rw [trackingPair_empty_zero_total]
    exact (one_lt_of_eps E).pos
  · have βI : β < infOp 1 := hβ.trans (eps_first_sector_bho_inf H)
    let u : State primaryBlock := ⟨.unit, β, trivial,
      by change β ≤ infOp primaryBlock.floor; rw [primary_floor]; exact βI.le,
      by change β < infOp primaryBlock.floor; rw [primary_floor]; exact βI⟩
    have ub : u.stack.base < a := by
      change primaryBlock.floor < a
      rw [primary_floor]
      exact one_lt_of_eps E
    obtain ⟨k, dp⟩ := local_kappa_depth_below primary_floor E H u hβ ub
    rw [← globalFix_eq_primaryBlock_unit βp βI]
    exact principal_of_eps E k dp

/-! ### Section 2: Exact Repaired-Wilken Tracking Pair & Global Wall for All `0 < γ < Γ₀` -/

/-- Exact repaired-Wilken tracking pair on `a * δ` for every `0 < δ ≤ γ < Γ₀`, where
`a = φ(γ, 0)`: `trackingPair [a] (a * δ) = (a * δ, (trackingPair [] (lastExp δ)).total)`. -/
theorem veblen_zero_repaired_scaled_pair {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀) :
    let a := veblen γ 0
    ∀ δ : O, 0 < δ → δ ≤ γ →
      trackingPair [a] (a * δ) = (a * δ, (trackingPair [] (lastExp δ)).total) := by
  dsimp only
  let a := veblen γ 0
  have E : IsEps a := veblen_zero_isEps gp
  have aΓ : a < Γ₀ := veblen_zero_lt_gamma0 gΓ
  have H : a ≤ towerID 1 := aΓ.le.trans gamma0_le_towerID_one
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have ap : 0 < a := (one_lt_of_eps E).pos
  have γa : γ < a := lt_veblen_zero_of_lt_gamma0 gΓ
  have hlam : lambdaOp stdΩ (baseΩ a) a = a * γ := veblen_zero_lambda_exact gp gΓ
  let T := singletonScope a E ai
  have hcap : T.stack.cap = a * γ := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = a * γ
    rw [primary_floor, baseΩ_one, hlam]
  have hlam_ins : a * γ < infOp a := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ ih =>
    intro δp δγ
    have hle_cap : a * δ ≤ T.stack.cap := hcap.symm ▸ mul_le_mul_right δγ a
    have hins : a * δ < infOp a := (mul_le_mul_right δγ a).trans_lt hlam_ins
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
        let t := cutCall s _ J.1 J.2
        have htx : t.dst.x = β := by
          change log ω ((a * δ) / a) = β
          rw [Ordinal.mul_div_cancel _ ap.ne', ← hβ, log_opow one_lt_omega0]
        have βa : β < a := ((right_le_opow β one_lt_omega0).trans_eq hβ).trans_lt δa
        have βI : β < infOp 1 := βa.trans ai
        let U : State primaryBlock := ⟨.unit, t.dst.x, trivial,
          by change t.dst.x ≤ infOp primaryBlock.floor; rw [primary_floor, htx]; exact βI.le,
          by change t.dst.x < infOp primaryBlock.floor; rw [primary_floor, htx]; exact βI⟩
        have herase : localCountableFix t.dst = localCountableFix U :=
          repaired_erase_above t.dst.x t.dst U a rfl rfl rfl (htx.symm ▸ βa)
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
        change (localCountableFix s).2 = (localCountableFix t.dst).total at D
        rw [herase, hU_eq] at D
        exact Prod.ext k D
    · -- Non-principal `δ`: split `δ = p + r` with `p = ω^(log ω δ)` and `0 < r < p * ω`.
      let β := log ω δ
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
      -- Absorption: `(trackingPair [] (lastExp p)).total < a ≤ a * r`, so `u + a * r = a * r`.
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

/-- Exact repaired-Wilken tracking pair on `lambdaOp` at every positive binary Veblen zero-anchor
`a = φ(γ, 0)` (`0 < γ < Γ₀`). -/
theorem veblen_zero_repaired_lambda_pair {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀) :
    let a := veblen γ 0
    trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * γ, (trackingPair [] (lastExp γ)).total) := by
  dsimp only
  rw [veblen_zero_lambda_exact gp gΓ]
  exact veblen_zero_repaired_scaled_pair gp gΓ γ gp le_rfl

/-- **Exact closed-form repaired-Wilken global wall at every positive binary Veblen zero-anchor
`a = φ(γ, 0)` (`0 < γ < Γ₀`)**:
`(trackingPair [] a).total = a * ω^γ + a * γ + (trackingPair [] (lastExp γ)).total`. -/
theorem veblen_zero_repaired_global_wall_exact {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀) :
    let a := veblen γ 0
    (trackingPair [] a).total =
      a * (ω : O) ^ γ + a * γ + (trackingPair [] (lastExp γ)).total := by
  dsimp only
  let a := veblen γ 0
  have E : IsEps a := veblen_zero_isEps gp
  have aΓ : a < Γ₀ := veblen_zero_lt_gamma0 gΓ
  have H : a ≤ towerID 1 := aΓ.le.trans gamma0_le_towerID_one
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have hkap : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hμ : muBase 1 a = (ω : O) ^ γ := wilken_mu_at_veblen_zero gp gΓ
  have hμ_gt1 : (1 : O) < muBase 1 a := by
    rw [hμ]
    exact (opow_zero (ω : O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 gp)
  have hμ_lt_a : (ω : O) ^ γ < a := by
    rw [← E]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (lt_veblen_zero_of_lt_gamma0 gΓ)
  have hnu : fixedOps.nu [a] (muBase 1 a) = a * (ω : O) ^ γ := by
    rw [hμ]
    exact repaired_principal_nu_next_epsilon E H
      ⟨isPrincipal_add_omega0_opow γ, (opow_pos γ omega0_pos).ne'⟩
      (hμ ▸ hμ_gt1) hμ.ge (hμ_lt_a.le.trans (lt_nextEps a).le)
      (singletonScope a E ai) (singleton_scope_mu E ai)
  rw [global_epsilon_wall_formula E ai hμ_gt1, hkap, hnu, veblen_zero_repaired_lambda_pair gp gΓ]
  simp only [Pair.total]
  have hP : IsPrincipal (· + ·) (a * (ω : O) ^ γ) := by
    have P0 : (ω : O) ^ (a + γ) = a * (ω : O) ^ γ := by rw [opow_add, E]
    exact P0 ▸ isPrincipal_add_omega0_opow _
  have ha_lt : a < a * (ω : O) ^ γ :=
    (mul_one a).symm.trans_lt (mul_lt_mul_of_pos_left (hμ ▸ hμ_gt1) (one_lt_of_eps E).pos)
  rw [← add_assoc, ← add_assoc, hP.add_eq_right ha_lt]

/-- Exact repaired-Wilken global wall at every **successor** binary Veblen zero-anchor
`a = φ(η + 1, 0)` (`η < Γ₀`): zero trailing depth! -/
theorem veblen_zero_repaired_wall_succ {η : O} (hΓ : η < Γ₀) :
    let a := veblen (η + 1) 0
    (trackingPair [] a).total = a * (ω : O) ^ (η + 1) + a * (η + 1) := by
  dsimp only
  have gp : (0 : O) < η + 1 := zero_le.trans_lt (lt_add_one η)
  have gΓ : η + 1 < Γ₀ := isSuccLimit_gamma0_local.add_one_lt hΓ
  have W := veblen_zero_repaired_global_wall_exact gp gΓ
  dsimp only at W
  rw [lastExp_add_one, trackingPair_empty_zero_total, add_zero] at W
  exact W

/-- Exact repaired-Wilken global wall at every **principal** binary Veblen zero-anchor
`a = φ(ω^β, 0)` (`0 < β` and `ω^β < Γ₀`). -/
theorem veblen_zero_repaired_wall_opow {β : O} (hΓ : (ω : O) ^ β < Γ₀) :
    let a := veblen ((ω : O) ^ β) 0
    (trackingPair [] a).total =
      a * (ω : O) ^ ((ω : O) ^ β) + a * (ω : O) ^ β + (trackingPair [] β).total := by
  dsimp only
  have W := veblen_zero_repaired_global_wall_exact (opow_pos β omega0_pos) hΓ
  dsimp only at W
  rwa [lastExp_opow] at W

/-- Exact repaired-Wilken global wall at every **epsilon-indexed** binary Veblen zero-anchor
`a = φ(γ, 0)` (`IsEps γ`, `γ < Γ₀`), including the entire iterated Veblen tower
`φ(ε₀, 0)`, `φ(φ(ε₀, 0), 0)`, ... up to `Γ₀`. -/
theorem veblen_zero_repaired_wall_eps {γ : O} (Eγ : IsEps γ) (gΓ : γ < Γ₀) :
    let a := veblen γ 0
    (trackingPair [] a).total = a * γ * 2 + (trackingPair [] γ).total := by
  dsimp only
  have W := veblen_zero_repaired_global_wall_exact (one_lt_of_eps Eγ).pos gΓ
  dsimp only at W
  rw [Eγ, lastExp_of_isEps Eγ] at W
  have h2 : veblen γ 0 * γ + veblen γ 0 * γ = veblen γ 0 * γ * 2 := by
    rw [← one_add_one_eq_two, mul_add_one, mul_one]
  rwa [h2] at W

/-! ### Section 3: Unconditional Native / Repaired-Wilken Bridge & Wall Dichotomy (`0 < γ < Γ₀`) -/

/-- **Unconditional native / repaired-Wilken bridge across all positive binary Veblen zero-anchors
`a = φ(γ, 0)` (`0 < γ < Γ₀`)**:
- exact `κ`-agreement `kappaVal R a = fixedOps.kappa [] a = a`,
- `muBase 1 a = ω^γ ≤ muVal R a < a`,
- full Wilken-domain `ν`-agreement `∀ ξ ≤ ω^γ, nuVal R a ξ = fixedOps.nu [a] ξ`
  with `nuVal R a (ω^γ) = fixedOps.nu [a] (ω^γ) = a * ω^γ`,
- exact repaired-Wilken wall `(trackingPair [] a).total = a * ω^γ + a * γ + (trackingPair [] (lastExp γ)).total`,
- unconditional native wall lower bound `a * ω^γ + a * γ ≤ lhVal a`,
- strict repaired-wall ceiling `(trackingPair [] a).total < a * ω^γ + a * (γ + 1)`. -/
theorem veblen_zero_all_gamma_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀) :
    let a := veblen γ 0
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = (ω : O) ^ γ ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < a ∧
    (∀ ξ ≤ (ω : O) ^ γ, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    nuVal R a ((ω : O) ^ γ) = a * (ω : O) ^ γ ∧
    fixedOps.nu [a] ((ω : O) ^ γ) = a * (ω : O) ^ γ ∧
    (trackingPair [] a).total =
      a * (ω : O) ^ γ + a * γ + (trackingPair [] (lastExp γ)).total ∧
    a * (ω : O) ^ γ + a * γ ≤ lhVal a ∧
    (trackingPair [] a).total < a * (ω : O) ^ γ + a * (γ + 1) := by
  let a := veblen γ 0
  have E : IsEps a := veblen_zero_isEps gp
  have aΓ : a < Γ₀ := veblen_zero_lt_gamma0 gΓ
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have H : a ≤ towerID 1 := aΓ.le.trans gamma0_le_towerID_one
  have nkap : kappaVal R a = a :=
    HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
      (HeightChainUpper.index 1 ▸ H) E
  have wkap : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hμW : muBase 1 a = (ω : O) ^ γ := wilken_mu_at_veblen_zero gp gΓ
  have hμ_ge : (ω : O) ^ γ ≤ muVal R a := native_mu_ge_veblen_below_A hR γ gp 0 aA
  have hμ_small : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ E).lt_of_ne (epsilon_mu_ne_base hR aA E)
  have hnu_all : ∀ ξ ≤ (ω : O) ^ γ, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    native_repaired_nu_entire_common_domain hR aA E H nkap ξ (hξ.trans hμ_ge) (hμW.symm ▸ hξ)
  have hnu_nat : nuVal R a ((ω : O) ^ γ) = a * (ω : O) ^ γ := by
    have N := nuVal_power_exact_of_small hR aA E hμ_small gp hμ_ge
    rwa [nkap] at N
  have hnu_wil : fixedOps.nu [a] ((ω : O) ^ γ) = a * (ω : O) ^ γ :=
    (hnu_all _ le_rfl).symm.trans hnu_nat
  have hwall_rep : (trackingPair [] a).total =
      a * (ω : O) ^ γ + a * γ + (trackingPair [] (lastExp γ)).total :=
    veblen_zero_repaired_global_wall_exact gp gΓ
  have htail_lt : (trackingPair [] (lastExp γ)).total < a :=
    global_trackingPair_total_lt_eps E H ((lastExp_le_self γ).trans_lt (lt_veblen_zero_of_lt_gamma0 gΓ))
  have hrep_ceil : (trackingPair [] a).total < a * (ω : O) ^ γ + a * (γ + 1) := by
    rw [hwall_rep, mul_add_one, ← add_assoc (a * (ω : O) ^ γ) (a * γ) a]
    exact (add_lt_add_iff_left _).2 htail_lt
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

/-- At every successor binary Veblen zero-anchor `a = φ(η + 1, 0)` (`η < Γ₀`), the repaired-Wilken
global wall is unconditionally a lower bound for the native terminal wall `lhVal a`. -/
theorem veblen_zero_succ_repaired_le_native_wall {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (hΓ : η < Γ₀) :
    let a := veblen (η + 1) 0
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  have gp : (0 : O) < η + 1 := zero_le.trans_lt (lt_add_one η)
  have gΓ : η + 1 < Γ₀ := isSuccLimit_gamma0_local.add_one_lt hΓ
  rw [veblen_zero_repaired_wall_succ hΓ]
  exact (veblen_zero_all_gamma_bridge hR gp gΓ).2.2.2.2.2.2.2.2.2.1

/-- **Sharp native vs repaired-Wilken wall dichotomy across all `0 < γ < Γ₀`**:
- If `muVal R a = ω^γ`, then BOTH `lhVal a` and `(trackingPair [] a).total` lie inside the single
  width-`a` window `[a * ω^γ + a * γ, a * ω^γ + a * (γ + 1))`.
- If `ω^γ < muVal R a`, then `(trackingPair [] a).total < lhVal a` strictly. -/
theorem veblen_zero_wall_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀) :
    let a := veblen γ 0
    (muVal R a = (ω : O) ^ γ →
      a * (ω : O) ^ γ + a * γ ≤ lhVal a ∧
      lhVal a < a * (ω : O) ^ γ + a * (γ + 1) ∧
      a * (ω : O) ^ γ + a * γ ≤ (trackingPair [] a).total ∧
      (trackingPair [] a).total < a * (ω : O) ^ γ + a * (γ + 1)) ∧
    ((ω : O) ^ γ < muVal R a →
      (trackingPair [] a).total < lhVal a) := by
  let a := veblen γ 0
  have E : IsEps a := veblen_zero_isEps gp
  have aΓ : a < Γ₀ := veblen_zero_lt_gamma0 gΓ
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have H := veblen_zero_all_gamma_bridge hR gp gΓ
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
    exact ⟨hnat_lo, hnat_hi, hwall_rep ▸ le_self_add, hrep_ceil⟩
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

/-! ### Section 4: `R1Calculator` `by decide` Checks Below `ε₀` -/

section NumericBelowEps0
open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmega2 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 2 .zero, by decide⟩
private def nOmega2Plus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 2 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaSqEnd : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero), by decide⟩
private def nOmegaCube : NONote := ⟨.oadd (.oadd .zero 3 .zero) 1 .zero, by decide⟩
private def nOmegaCubeEnd : NONote := ⟨.oadd (.oadd .zero 3 .zero) 1 (.oadd .zero 3 .zero), by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 .zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 (.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero)), by decide⟩

theorem r1calc_one_endpoint : endpoint nOne.val = nOne.val := by decide
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_interval : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_omega2_endpoint : endpoint nOmega2.val = nOmega2Plus1.val := by decide
theorem r1calc_omega2_interval : intervalCheck nOmega2 nOmega2Plus1 = true := by decide
theorem r1calc_omegaSq_endpoint : endpoint nOmegaSq.val = nOmegaSqEnd.val := by decide
theorem r1calc_omegaSq_interval : intervalCheck nOmegaSq nOmegaSqEnd = true := by decide
theorem r1calc_omegaCube_endpoint : endpoint nOmegaCube.val = nOmegaCubeEnd.val := by decide
theorem r1calc_omegaCube_interval : intervalCheck nOmegaCube nOmegaCubeEnd = true := by decide
theorem r1calc_omegaPowOmega_endpoint : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide
theorem r1calc_omegaPowOmega_interval : intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by decide

end NumericBelowEps0

#print axioms global_trackingPair_total_lt_eps
#print axioms lastExp_zero
#print axioms lastExp_add_one
#print axioms lastExp_opow
#print axioms lastExp_of_isEps
#print axioms lastExp_le_self
#print axioms veblen_zero_repaired_scaled_pair
#print axioms veblen_zero_repaired_lambda_pair
#print axioms veblen_zero_repaired_global_wall_exact
#print axioms veblen_zero_repaired_wall_succ
#print axioms veblen_zero_repaired_wall_opow
#print axioms veblen_zero_repaired_wall_eps
#print axioms veblen_zero_all_gamma_bridge
#print axioms veblen_zero_succ_repaired_le_native_wall
#print axioms veblen_zero_wall_dichotomy
#print axioms r1calc_one_endpoint
#print axioms r1calc_omega_endpoint
#print axioms r1calc_omega_interval
#print axioms r1calc_omega2_endpoint
#print axioms r1calc_omega2_interval
#print axioms r1calc_omegaSq_endpoint
#print axioms r1calc_omegaSq_interval
#print axioms r1calc_omegaCube_endpoint
#print axioms r1calc_omegaCube_interval
#print axioms r1calc_omegaPowOmega_endpoint
#print axioms r1calc_omegaPowOmega_interval

end
end LogicUnity.CrossRepo.WilkenBridgeTransfiniteVeblenZeroWalls
