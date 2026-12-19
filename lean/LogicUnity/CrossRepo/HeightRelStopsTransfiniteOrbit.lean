import LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity
import LogicUnity.CrossRepo.HeightRelStopsChainCut
import LogicUnity.CrossRepo.HeightStopsTransfiniteOrbit
import LogicUnity.CrossRepo.RelativeEdgeStopsMu
import LogicUnity.CrossRepo.DotLinkSixRelativeFirstFixed
import LogicUnity.CrossRepo.DotLinkSixRelativeThresholdLeast
import LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower
import R1Calculator.Correctness

/-!
# HEIGHT (`Stops`): All-Base Relative Small-`μ` Wall Bound (`relLh < relKappa * nextEps`),
Unconditional Transfinite `nextEpsIter` / `nextEpsLimit` Orbit Laws, Arbitrary-Supremum
`RelStops` Closure, All-Level `firstIndex` Non-Epsilon Gap Laws, and `RelBHO` `RelStops` Criterion

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) for every additively
indecomposable base `ρ : Ordinal.{0}` (`p : AddIndec ρ`) and every Wilken base `τ ∈ E₁`,
generalizing `HeightStopsTransfiniteOrbit` and `HeightStopsExactSmallMuTail` §3 from pure `R₂`
(`ρ = 1`) to all bases on `[0, indexCut ρ p)` / `[0, chainCut ρ]`.

All theorems are **sorry-free**, use **zero `native_decide`**, and depend only on standard axioms
`[propext, Classical.choice, Quot.sound]`.

### Main Results

1. **All-Base Small-`μ` Wall Bound & Exact `nextEps` Product Law (Without `relKappa ρ α < nextEps α`):**
   - `relLh_lt_relKappa_mul_nextEps_of_relMuAt_lt_nextEps`: for every `AddIndec ρ` and epsilon
     `α` with `ρ < α < indexCut ρ p`, `relMuAt ρ α < nextEps α → relLh ρ (relKappa ρ α) < relKappa ρ α * nextEps α`.
   - `relKappa_nextEps_eq_relKappa_mul_nextEps_of_relMuAt_lt_nextEps`: under the same hypothesis,
     `relKappa ρ (nextEps α) = relKappa ρ α * nextEps α`.
   - `relMuAt_nextEps_le_omega`: unconditionally for every `α` with `ρ ≤ α` and
     `nextEps α < indexCut ρ p`, `relMuAt ρ (nextEps α) ≤ ω ∧ relMuAt ρ (nextEps α) < nextEps (nextEps α)`.
   - `relLh_nextEps_lt_relKappa_mul_nextEps` & `relKappa_nextEps_nextEps_eq`: unconditional
     one-step product law `relKappa ρ (nextEps (nextEps α)) = relKappa ρ (nextEps α) * nextEps (nextEps α)`.

2. **All-Base Transfinite `nextEpsIter` and Unconditional `nextEpsLimit` Orbit Laws:**
   - `relKappa_nextEpsIter_eq_relLh_mul`: for every `AddIndec ρ`, epsilon `α` with
     `ρ < α < indexCut ρ p`, and `0 < β` with `nextEpsIter α β < indexCut ρ p`, requiring
     `relMuAt ρ (nextEpsIter α γ) < nextEps (nextEpsIter α γ)` **only at limit `γ < β`**,
     `relKappa ρ (nextEpsIter α β) = relLh ρ (relKappa ρ α) * nextEpsIter α β
       = (nextEpsIter α β) ^ (Ordinal.log (nextEpsIter α β) (relLh ρ (relKappa ρ α)) + 1)`,
     with `IsSuccLimit`, `Min1 (rel1 ρ)`, `RelStops ρ`, and `< chainCut ρ`.
   - `relKappa_nextEps_iter_eq_relLh_mul` & `relKappa_nextEpsLimit_eq_relLh_mul`: **unconditional**
     (zero `μ` hypothesis, zero `relKappa`-fixity hypothesis!) at `nextEps^[k + 1] α` for every
     `k : ℕ` and at `nextEpsLimit α`.
   - `relLh_nextEpsIter_lt_relLh_mul_next` & `log_nextEpsIter_relLh_eq`: exact `relLh` envelope
     and `Ordinal.log` invariance across `0 < γ < β`.
   - `relKappa_nextEpsIter_eq_self_tfae` & `relStops_nextEpsIter_iff_of_relKappa_lt`: sharp 4-way
     `RelStops` / `Min1` / `relKappa`-fixity / `relLh < E` equivalence.

3. **Arbitrary-Supremum `RelStops` Closure, All-Level `firstIndex` Non-Epsilon Gap Laws,
   `relTowerID` / `infOp` `nextEpsLimit^[n]` Closure, and All-Base `RelBHO` `RelStops` Criterion:**
   - `relStops_sSup`: `{L | RelStops ρ L}` is closed under arbitrary bounded `sSup`.
   - `nextEps_firstIndex_succ_lt_firstTop`: unconditionally `nextEps (firstIndex ρ p (d + 1)) < firstTop ρ (d + 1)`
     for every `AddIndec ρ` and `d : ℕ`.
   - `relKappa_nextEps_firstIndex_succ_not_isEps`: unconditionally for every `AddIndec ρ` and `d : ℕ`,
     `relKappa ρ (nextEps (firstIndex ρ p (d + 1)))` is neither fixed nor an epsilon ordinal.
   - `not_relStops_nextEps_firstIndex_succ_of_relKappa_lt` & `not_relStops_nextEps_firstIndex_one`
     (unconditional at `d = 0` for every `AddIndec ρ`!).
   - `isEpsLimit_thetaLim_two_baseOmega1_add`, `nextEpsLimit_lt_relTowerID_succ`,
     `nextEpsLimit_iterate_lt_relTowerID_succ`, `nextEpsLimit_iterate_lt_infOp`: unconditional
     for every Wilken base `τ ∈ E₁` and all `m, n : ℕ`.
   - `relStops_relTowerID_one_of_le_firstIndex_one` &
     `firstIndex_one_eq_relTowerID_one_iff_not_relStops_nextEps`: for every Wilken base `τ ∈ E₁`
     with `relTowerID τ 1 ≤ firstIndex τ p 1`, `relKappa τ (relTowerID τ 1) = relTowerID τ 1`,
     `RelStops τ (relTowerID τ 1)`, and
     `firstIndex τ p 1 = relTowerID τ 1 ↔ ¬ RelStops τ (nextEps (relTowerID τ 1))`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit

open Classical Ordinal OriginalProblems.Patterns Set Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open LogicUnity.CrossRepo.DotAnswerCoreWall (O rel1 rel2 admissible_epsilon)
open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2 (AddIndec)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence
  (HasRelKappa relKappa relLh relKappa_strictMono relKappa_mono le_relKappa
   relKappa_min1 relKappa_limit relLh_lt_relKappa_of_lt relKappa_le_relLh relLh_eq_of_isLh)
open LogicUnity.CrossRepo.RelativeRowTwoSkeleton
  (RelBlockLaws relMuVal relNuVal relNuVal_zero nuVal_mem_nuSet relNuVal_isLimit_eq_iSup
   relNuVal_succ_eq_lh2_add_kappa relLh2_nuVal_zero nuVal_le_lh2_le_L relMuVal_addIndecomp)
open LogicUnity.CrossRepo.RelativeWallWitness (BoundedExceptions)
open LogicUnity.CrossRepo.RelativeChartHypBounded
  (exceptional_smallIntervals exceptional_of_later_epsilon)
open LogicUnity.CrossRepo.RelativeMuFirstLevel
  (relPowerCap_ridx_and_terminal_lt_next
   below_nextEps_data relNuWidth relNuWidth_endpoint relNuWidth_shift_power
   relPowerWidthIdx relPowerWidthIdx_mul relPowerCap bundle_of_bounded_smallIntervals
   relKappa_isLimit_of_eps relKappa_fixed_of_mu_lt_below)
open LogicUnity.CrossRepo.RelativeOrderReductionChart
  (ridx rchart rlow rchart_le_iff small_kappa lt_relKappa_of_ridx_lt)
open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (addIndec_of_eps)
open LogicUnity.CrossRepo.RelativeEdgeStops (mu_le_omega)
open LogicUnity.CrossRepo.DotLinkSixCanonicalChains
  (firstIndex firstIndex_spec firstTop firstTop_spec firstRoot)
open LogicUnity.CrossRepo.DotLinkSixRelativeChainCut
  (indexCut chainCut index_lt_cut has_before_indexCut kappa_indexCut_eq_chainCut)
open LogicUnity.CrossRepo.DotLinkSixRelativeFirstFixed (first_relative_triple_index_fixed)
open LogicUnity.CrossRepo.DotLinkSixRelativeMuExact (relative_first_mu_exact)
open LogicUnity.CrossRepo.DotLinkSixRelativeThresholdLeast
  (relMuAt firstIndex_succ_isLeast_relative_mu)
open LogicUnity.CrossRepo.NativeMuFirstLevel
  (nextEps_spec nextEps_pos eps_limit eps_principal opow_exp_lt_iff)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.HeightStopsNextEpsTower
  (nextEpsLimit nextEpsLimit_le_of_isEpsLimit)
open LogicUnity.CrossRepo.HeightStopsNextEpsIter
  (nextEpsIter nextEpsIter_zero nextEpsIter_add_one nextEpsIter_limit
   nextEpsIter_strictMono nextEpsIter_monotone le_nextEpsIter
   nextEpsIter_isEps_of_pos nextEpsIter_isEpsLimit nextEpsLimit_iterate_eq_mul_omega0)
open LogicUnity.CrossRepo.HeightStopsBandPowerLaw (mul_eps_eq_opow_succ_log)
open LogicUnity.CrossRepo.HeightStopsSmallMuClosure (mul_eps_eq_of_lt)
open LogicUnity.CrossRepo.HeightStopsEpsilonBoundary (RelStops)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy (IsEpsLimit)
open LogicUnity.CrossRepo.HeightRelStopsThirdEps
  (min1_of_relStops relStops_relKappa_of_isSuccLimit not_relStops_in_rel_component_gap)
open LogicUnity.CrossRepo.HeightRelStopsChainCut
  (relLh_firstRoot_eq_firstTop nextEpsLimit_lt_indexCut)
open LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity
  (boundedExceptions_of_lt_indexCut nextEps_lt_indexCut
   relKappa_nextEps_eq_relLh_mul_nextEps relKappa_nextEps_isEps_iff)
open LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower
  (relTowerID relTowerID_zero_of_eps isEps_relTowerID lt_relTowerID relTowerID_lt_infOp
   iSup_relTowerID_eq_infOp isEps_infOp nest_lt_thetaLimSup_of_ladder
   thetaSup_eq_thetaLim_nest_of_ladder)

/-! ### 0. Auxiliary Ordinal Helpers -/

section Helpers

private theorem eps_one_lt {E : O} (hE : (ω : O) ^ E = E) : (1 : O) < E :=
  (admissible_epsilon hE).1

private theorem eps_pos {E : O} (hE : (ω : O) ^ E = E) : (0 : O) < E :=
  zero_lt_one.trans (eps_one_lt hE)

private theorem eps_isSuccLimit {E : O} (hE : (ω : O) ^ E = E) : IsSuccLimit E :=
  hE ▸ isSuccLimit_omega0_opow (eps_pos hE)

private theorem eps_isPrincipal_add {E : O} (hE : (ω : O) ^ E = E) : IsPrincipal (· + ·) E :=
  hE ▸ Ordinal.isPrincipal_add_omega0_opow E

private theorem eps_isPrincipal_mul {E : O} (hE : (ω : O) ^ E = E) : IsPrincipal (· * ·) E := by
  have hEE : (ω : O) ^ ((ω : O) ^ E) = E := by rw [hE, hE]
  exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E

private theorem omega0_le_of_eps {E : O} (hE : (ω : O) ^ E = E) : (ω : O) ≤ E := by
  calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
    _ ≤ (ω : O) ^ E := Ordinal.opow_le_opow_right Ordinal.omega0_pos (eps_one_lt hE).le
    _ = E := hE

private theorem isSuccLimit_mul_eps {a E : O} (ha : 0 < a) (hE : (ω : O) ^ E = E) :
    IsSuccLimit (a * E) := by
  have hElim := eps_isSuccLimit hE
  have hpos : (0 : O) < a * E := mul_pos ha hElim.bot_lt
  refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', fun x hx => ?_⟩
  have hlt : x < a * E := hx.lt
  rw [(Ordinal.isNormal_mul_right ha).apply_of_isSuccLimit hElim] at hlt
  obtain ⟨⟨y, hy⟩, hxy⟩ := Ordinal.lt_iSup_iff.1 hlt
  exact hx.2 (hxy.trans ((Ordinal.isNormal_mul_right ha).strictMono (lt_add_one y)))
    ((Ordinal.isNormal_mul_right ha).strictMono (hElim.add_one_lt hy))

private theorem mul_eps_le_of_lt_mul_eps {a b E : O} (ha : 0 < a)
    (hE : (ω : O) ^ E = E) (h : b < a * E) :
    b * E ≤ a * E := by
  have hElim := eps_isSuccLimit hE
  rw [(Ordinal.isNormal_mul_right ha).apply_of_isSuccLimit hElim] at h
  obtain ⟨⟨γ, hγE⟩, hbγ⟩ := Ordinal.lt_iSup_iff.1 h
  rcases eq_zero_or_pos γ with rfl | hγpos
  · rw [mul_zero] at hbγ
    exact (not_lt_zero hbγ).elim
  · calc b * E ≤ (a * γ) * E := mul_le_mul_left hbγ.le E
      _ = a * (γ * E) := mul_assoc a γ E
      _ = a * E := by rw [mul_eps_eq_of_lt hγpos hγE hE]

end Helpers

/-! ### 1. All-Base Small-`μ` Wall Bound & Exact `nextEps` Product Law -/

section AllBaseSmallMuWall

/-- **All-base small-`μ` wall bound (without `relKappa ρ α < nextEps α`):**
for every `AddIndec ρ` and every epsilon ordinal `α` with `ρ < α < indexCut ρ p`,
if `relMuAt ρ α < nextEps α` then `relLh ρ (relKappa ρ α) < relKappa ρ α * nextEps α`. -/
theorem relLh_lt_relKappa_mul_nextEps_of_relMuAt_lt_nextEps {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α)
    (hμlt : relMuAt ρ α < nextEps α) :
    relLh ρ (relKappa ρ α) < relKappa ρ α * nextEps α := by
  have hb : BoundedExceptions ρ α := boundedExceptions_of_lt_indexCut p hαcut
  have fix := exceptional_of_later_epsilon p hρα hαep
  have hb' : ∀ η < α, BoundedExceptions ρ η := fun η h n hn => hb n (hn.trans h.le)
  have T := exceptional_smallIntervals p fix hb'
  obtain ⟨C, W, B, hκlim, hdouble⟩ := bundle_of_bounded_smallIntervals p hρα hαep hb T
  let κ := relKappa ρ α
  let L := relLh ρ κ
  have hp := C.p
  have hap := C.ap
  have hκpos : 0 < κ := B.pos
  have E := nextEps_isEps α
  have Lp := nextEps_pos α
  have Elim := eps_limit E Lp
  have hμ := relMuVal_addIndecomp hp B hdouble
  have ind : IsPrincipal (· + ·) (relMuVal ρ κ L) := fun a b am bm =>
    ((add_lt_add_iff_left a).2 bm).trans_eq (hμ.2 a am)
  obtain ⟨η, hη⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 ind).resolve_left hμ.1.ne'
  have hη' : (ω : O) ^ η = relMuVal ρ κ L := hη
  have small : η < nextEps α := (opow_exp_lt_iff E).1 (hη'.symm ▸ hμlt)
  obtain ⟨hcap, hlow⟩ := relPowerCap_ridx_and_terminal_lt_next C W B hαep hκlim hη' small
  have hidx_lt : α * η + 1 < nextEps α :=
    Elim.add_one_lt ((eps_principal E).2 (lt_nextEps α) small)
  have hD := below_nextEps_data hαep hidx_lt
  let B₀ := relKappa α (α * η + 1)
  have hB₀_lt : B₀ < nextEps α := hD.2.1
  have hwidth_le : ∀ ξ < relMuVal ρ κ L, relNuWidth ρ κ L ξ ≤ κ * B₀ := by
    intro ξ hξ
    rcases eq_zero_or_pos ξ with rfl | ξp
    · have e : relNuVal ρ κ L 0 + relNuWidth ρ κ L 0 = relNuVal ρ κ L 0 + κ := by
        rw [relNuWidth_endpoint hp B hξ, relNuVal_succ_eq_lh2_add_kappa hp B hξ,
          relLh2_nuVal_zero hp B, relNuVal_zero hp B]
      rw [add_left_cancel e]
      have h1B : (1 : O) ≤ B₀ := by
        have := le_relKappa hD.1
        exact (le_add_self : (1 : O) ≤ α * η + 1).trans this
      exact (mul_one κ).symm.trans_le (mul_le_mul_right h1B κ)
    · obtain ⟨σ, δ, hξ_eq, hδ_le⟩ := RnCarlsonRecurrence.exists_add_opow_last ξ ξp
      have δη : δ < η := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
        (hδ_le.trans_lt (hη'.symm ▸ hξ))
      have hδ_lt_μ : (ω : O) ^ δ < relMuVal ρ κ L := hδ_le.trans_lt hξ
      rw [hξ_eq, relNuWidth_shift_power hp B (hξ_eq ▸ hξ), ← relPowerWidthIdx_mul hp B hδ_lt_μ]
      apply mul_le_mul_right _ κ
      have h1 : relPowerWidthIdx ρ κ L δ ≤ relPowerCap ρ α L δ := Ordinal.le_mul_right _ hap
      have h2 : ridx α (relPowerCap ρ α L δ) < α * η + 1 :=
        (hcap δ δη).trans_lt (Order.lt_add_one_iff.2 (mul_le_mul_right (Order.add_one_le_of_lt δη) α))
      exact h1.trans (lt_relKappa_of_ridx_lt hap hD.1 h2).le
  have hν_le : ∀ ξ ≤ relMuVal ρ κ L, relNuVal ρ κ L ξ ≤ κ + (κ * B₀) * ξ := by
    intro ξ
    induction ξ using Ordinal.limitRecOn with
    | zero => intro _; rw [relNuVal_zero hp B, mul_zero, add_zero]
    | add_one ξ ih =>
      intro hξ1
      have hξ : ξ < relMuVal ρ κ L := (lt_add_one ξ).trans_le hξ1
      rw [← relNuWidth_endpoint hp B hξ, mul_add_one, ← add_assoc]
      exact add_le_add (ih hξ.le) (hwidth_le ξ hξ)
    | limit ξ lim ih =>
      intro hξ
      rw [relNuVal_isLimit_eq_iSup hp B lim hξ]
      refine Ordinal.iSup_le fun ζ => ?_
      exact (ih ζ.1 ζ.2 (ζ.2.le.trans hξ)).trans
        ((add_le_add_iff_left κ).2 (mul_le_mul_right ζ.2.le _))
  have hν_le_mul : relNuVal ρ κ L (relMuVal ρ κ L) ≤ κ * (1 + B₀ * relMuVal ρ κ L) := by
    calc relNuVal ρ κ L (relMuVal ρ κ L)
        ≤ κ + (κ * B₀) * relMuVal ρ κ L := hν_le _ le_rfl
      _ = κ * 1 + κ * (B₀ * relMuVal ρ κ L) := by rw [mul_one, mul_assoc]
      _ = κ * (1 + B₀ * relMuVal ρ κ L) := (mul_add κ 1 _).symm
  let c := rlow ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) L
  have hL_lt : L < rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) (c + 1) := by
    by_contra hge
    exact (lt_add_one c).not_ge
      ((rchart_le_iff hp C.hk hap (nuVal_mem_nuSet hp B le_rfl).1.2).1 (not_lt.1 hge))
  have hc1_lt : c + 1 < nextEps α := Elim.add_one_lt hlow
  have hq_lt : (c + 1) / α < nextEps α := by
    by_contra h
    exact hc1_lt.not_ge ((Ordinal.le_mul_right (nextEps α) hap).trans
      ((mul_le_mul_right (not_lt.1 h) α).trans (Ordinal.mul_div_le (c + 1) α)))
  have hr_lt : relKappa ρ ((c + 1) % α) < κ := small_kappa C.hk (Ordinal.mod_lt (c + 1) hap.ne')
  have h1_lt : (1 : O) < nextEps α := eps_one_lt E
  have hBμ_lt : B₀ * relMuVal ρ κ L < nextEps α := (eps_principal E).2 hB₀_lt hμlt
  have hsum_lt : (1 + B₀ * relMuVal ρ κ L) + ((c + 1) / α) + 1 < nextEps α :=
    (eps_principal E).1 ((eps_principal E).1 ((eps_principal E).1 h1_lt hBμ_lt) hq_lt) h1_lt
  have hL_bound : L < κ * ((1 + B₀ * relMuVal ρ κ L) + ((c + 1) / α) + 1) := by
    have hrchart : rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) (c + 1) <
        κ * ((1 + B₀ * relMuVal ρ κ L) + ((c + 1) / α) + 1) := by
      unfold rchart
      calc relNuVal ρ κ L (relMuVal ρ κ L) + κ * ((c + 1) / α) + relKappa ρ ((c + 1) % α)
          < relNuVal ρ κ L (relMuVal ρ κ L) + κ * ((c + 1) / α) + κ :=
            (add_lt_add_iff_left _).2 hr_lt
        _ ≤ κ * (1 + B₀ * relMuVal ρ κ L) + κ * ((c + 1) / α) + κ * 1 := by
            rw [mul_one]
            exact add_le_add (add_le_add hν_le_mul le_rfl) le_rfl
        _ = κ * ((1 + B₀ * relMuVal ρ κ L) + ((c + 1) / α) + 1) := by
            rw [← mul_add, ← mul_add]
    exact hL_lt.trans hrchart
  exact hL_bound.trans ((Ordinal.isNormal_mul_right hκpos).strictMono hsum_lt)

/-- **All-base exact `nextEps` product law under `relMuAt ρ α < nextEps α`:**
for every `AddIndec ρ` and epsilon `α` with `ρ < α < indexCut ρ p`,
if `relMuAt ρ α < nextEps α` then `relKappa ρ (nextEps α) = relKappa ρ α * nextEps α`. -/
theorem relKappa_nextEps_eq_relKappa_mul_nextEps_of_relMuAt_lt_nextEps {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α)
    (hμlt : relMuAt ρ α < nextEps α) :
    relKappa ρ (nextEps α) = relKappa ρ α * nextEps α := by
  have hEep : (ω : O) ^ nextEps α = nextEps α := nextEps_isEps α
  have hκpos : 0 < relKappa ρ α :=
    (eps_pos hαep).trans_le (le_relKappa (has_before_indexCut p hαcut))
  rw [(relKappa_nextEps_eq_relLh_mul_nextEps p hρα hαcut hαep).1]
  apply le_antisymm
  · exact mul_eps_le_of_lt_mul_eps hκpos hEep
      (relLh_lt_relKappa_mul_nextEps_of_relMuAt_lt_nextEps p hρα hαcut hαep hμlt)
  · have hle : relKappa ρ α ≤ relLh ρ (relKappa ρ α) :=
      relKappa_le_relLh p.pos
        (RelativeKappaWallRecurrence.boundedReach_of_lt_hasRelKappa
          (kappa_indexCut_eq_chainCut p).1 hαcut)
    exact mul_le_mul_left hle (nextEps α)

/-- **Unconditional `relMuAt ≤ ω` at every successor epsilon `< indexCut ρ p`:**
for every `AddIndec ρ` and `α` with `ρ ≤ α` and `nextEps α < indexCut ρ p`,
`relMuAt ρ (nextEps α) ≤ ω` and `relMuAt ρ (nextEps α) < nextEps (nextEps α)`. -/
theorem relMuAt_nextEps_le_omega {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ ≤ α) (hcut : nextEps α < indexCut ρ p) :
    relMuAt ρ (nextEps α) ≤ ω ∧ relMuAt ρ (nextEps α) < nextEps (nextEps α) := by
  have hρE : ρ < nextEps α := hρα.trans_lt (lt_nextEps α)
  have hEep : (ω : O) ^ nextEps α = nextEps α := nextEps_isEps α
  have hb : BoundedExceptions ρ (nextEps α) := boundedExceptions_of_lt_indexCut p hcut
  have htop : ∀ η < nextEps α, ρ * (ω : O) ^ η = η → η ≤ α := by
    intro η hηE hηex
    by_contra hgt
    have hαη : α < η := lt_of_not_ge hgt
    have hρη : ρ < η := hρα.trans_lt hαη
    have hηep : (ω : O) ^ η = η :=
      (DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p hηex).2
    exact (nextEps_le_of_lt_eps hαη hηep).not_gt hηE
  have hle : relMuAt ρ (nextEps α) ≤ ω :=
    mu_le_omega p hρE hEep hb (lt_nextEps α) htop
  have hlt : relMuAt ρ (nextEps α) < nextEps (nextEps α) :=
    hle.trans_lt ((omega0_le_of_eps hEep).trans_lt (lt_nextEps (nextEps α)))
  exact ⟨hle, hlt⟩

/-- **Unconditional all-base wall bound at every successor epsilon `< indexCut ρ p`:** -/
theorem relLh_nextEps_lt_relKappa_mul_nextEps {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ ≤ α) (hcut : nextEps α < indexCut ρ p) :
    relLh ρ (relKappa ρ (nextEps α)) <
      relKappa ρ (nextEps α) * nextEps (nextEps α) :=
  relLh_lt_relKappa_mul_nextEps_of_relMuAt_lt_nextEps p
    (hρα.trans_lt (lt_nextEps α)) hcut (nextEps_isEps α)
    (relMuAt_nextEps_le_omega p hρα hcut).2

/-- **Unconditional all-base successor-to-successor `nextEps` product law:**
for every `AddIndec ρ` and `α` with `ρ ≤ α` and `nextEps α < indexCut ρ p`,
`relKappa ρ (nextEps (nextEps α)) = relKappa ρ (nextEps α) * nextEps (nextEps α)`. -/
theorem relKappa_nextEps_nextEps_eq {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ ≤ α) (hcut : nextEps α < indexCut ρ p) :
    relKappa ρ (nextEps (nextEps α)) =
      relKappa ρ (nextEps α) * nextEps (nextEps α) :=
  relKappa_nextEps_eq_relKappa_mul_nextEps_of_relMuAt_lt_nextEps p
    (hρα.trans_lt (lt_nextEps α)) hcut (nextEps_isEps α)
    (relMuAt_nextEps_le_omega p hρα hcut).2

end AllBaseSmallMuWall

/-! ### 2. All-Base Transfinite `nextEpsIter` and Unconditional `nextEpsLimit` Orbit Laws -/

section AllBaseTransfiniteOrbit

/-- **All-base transfinite `nextEpsIter` orbit law (without `relKappa ρ α = α`, and requiring
small `μ` ONLY at intermediate limit steps):**
for every `AddIndec ρ`, epsilon `α` with `ρ < α < indexCut ρ p`, and `0 < β` with
`nextEpsIter α β < indexCut ρ p`, if `relMuAt ρ (nextEpsIter α γ) < nextEps (nextEpsIter α γ)`
for every limit ordinal `γ < β`, then:
`relKappa ρ (nextEpsIter α β) = relLh ρ (relKappa ρ α) * nextEpsIter α β
  = (nextEpsIter α β) ^ (Ordinal.log (nextEpsIter α β) (relLh ρ (relKappa ρ α)) + 1)`,
and `relKappa ρ (nextEpsIter α β)` is a limit ordinal, `Min1 (rel1 ρ)`, `RelStops ρ`,
and `< chainCut ρ`. -/
theorem relKappa_nextEpsIter_eq_relLh_mul {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α)
    {β : O} (hβpos : 0 < β) (hβcut : nextEpsIter α β < indexCut ρ p)
    (hlim_mu : ∀ γ : O, IsSuccLimit γ → γ < β →
      relMuAt ρ (nextEpsIter α γ) < nextEps (nextEpsIter α γ)) :
    let E := nextEpsIter α β
    let M := relLh ρ (relKappa ρ α)
    relKappa ρ E = M * E ∧
      relKappa ρ E = E ^ (Ordinal.log E M + 1) ∧
      IsSuccLimit (relKappa ρ E) ∧
      Min1 (rel1 ρ) (relKappa ρ E) ∧
      RelStops ρ (relKappa ρ E) ∧
      relKappa ρ E < chainCut ρ := by
  have hMpos : 0 < relLh ρ (relKappa ρ α) :=
    (eps_pos hαep).trans_le
      ((le_relKappa (has_before_indexCut p hαcut)).trans
        (relKappa_le_relLh p.pos
          (RelativeKappaWallRecurrence.boundedReach_of_lt_hasRelKappa
            (kappa_indexCut_eq_chainCut p).1 hαcut)))
  have hmain : ∀ δ : O, 0 < δ → δ ≤ β →
      relKappa ρ (nextEpsIter α δ) = relLh ρ (relKappa ρ α) * nextEpsIter α δ := by
    intro δ
    induction δ using Ordinal.limitRecOn with
    | zero => intro h0 _; exact (lt_irrefl _ h0).elim
    | add_one γ ih =>
      intro _ hγ1_le
      have hγ_lt : γ < β := (lt_add_one γ).trans_le hγ1_le
      have hγcut : nextEpsIter α γ < indexCut ρ p :=
        ((nextEpsIter_strictMono α) hγ_lt).trans hβcut
      rw [nextEpsIter_add_one]
      rcases eq_zero_or_pos γ with rfl | hγpos
      · rw [nextEpsIter_zero]
        exact (relKappa_nextEps_eq_relLh_mul_nextEps p hρα hαcut hαep).1
      · have hργ : ρ < nextEpsIter α γ := hρα.trans_le (le_nextEpsIter α γ)
        have hγep : (ω : O) ^ nextEpsIter α γ = nextEpsIter α γ :=
          nextEpsIter_isEps_of_pos α hγpos
        have hμγ : relMuAt ρ (nextEpsIter α γ) < nextEps (nextEpsIter α γ) := by
          rcases Ordinal.zero_or_succ_or_isSuccLimit γ with hz | ⟨ξ, hξ⟩ | hγlim
          · exact (hγpos.ne' hz).elim
          · have hγeq : nextEpsIter α γ = nextEps (nextEpsIter α ξ) := by
              rw [← hξ, Order.succ_eq_add_one, nextEpsIter_add_one]
            rw [hγeq]
            exact (relMuAt_nextEps_le_omega p (hρα.le.trans (le_nextEpsIter α ξ))
              (hγeq ▸ hγcut)).2
          · exact hlim_mu γ hγlim hγ_lt
        rw [relKappa_nextEps_eq_relKappa_mul_nextEps_of_relMuAt_lt_nextEps p hργ hγcut hγep hμγ,
          ih hγpos hγ_lt.le, mul_assoc,
          mul_eps_eq_of_lt (eps_pos hγep) (lt_nextEps _) (nextEps_isEps _)]
    | limit δ hδlim ih =>
      intro _ hδle
      have hEep : (ω : O) ^ nextEpsIter α δ = nextEpsIter α δ :=
        nextEpsIter_isEps_of_pos α hδlim.bot_lt
      have hElim : IsSuccLimit (nextEpsIter α δ) := eps_isSuccLimit hEep
      have hδcut : nextEpsIter α δ < indexCut ρ p :=
        ((nextEpsIter_monotone α) hδle).trans_lt hβcut
      have hbelow : ∀ η < nextEpsIter α δ, HasRelKappa ρ η :=
        fun η hη => has_before_indexCut p (hη.trans hδcut)
      rw [relKappa_limit hElim hbelow]
      apply le_antisymm
      · refine Ordinal.iSup_le fun ⟨η, hη⟩ => ?_
        rw [nextEpsIter_limit α hδlim] at hη
        obtain ⟨⟨γ, hγδ⟩, hηγ⟩ := Ordinal.lt_iSup_iff.1 hη
        have hγ1δ : γ + 1 < δ := hδlim.add_one_lt hγδ
        have hγ1pos : 0 < γ + 1 := by positivity
        have hη_lt : η < nextEpsIter α (γ + 1) :=
          hηγ.trans ((nextEpsIter_strictMono α) (lt_add_one γ))
        have hK_le : relKappa ρ η ≤ relKappa ρ (nextEpsIter α (γ + 1)) :=
          (relKappa_strictMono (has_before_indexCut p
            (((nextEpsIter_strictMono α) hγ1δ).trans hδcut)) hη_lt).le
        rw [ih (γ + 1) hγ1δ hγ1pos (hγ1δ.le.trans hδle)] at hK_le
        exact hK_le.trans (mul_le_mul_right ((nextEpsIter_strictMono α) hγ1δ).le _)
      · refine le_of_forall_lt fun z hz => ?_
        obtain ⟨y, hy, hzy⟩ := ((Ordinal.isNormal_mul_right hMpos).lt_iff_exists_lt hElim).1 hz
        rw [nextEpsIter_limit α hδlim] at hy
        obtain ⟨⟨γ, hγδ⟩, hyγ⟩ := Ordinal.lt_iSup_iff.1 hy
        have hγ1δ : γ + 1 < δ := hδlim.add_one_lt hγδ
        have hγ1pos : 0 < γ + 1 := by positivity
        calc z < relLh ρ (relKappa ρ α) * y := hzy
          _ < relLh ρ (relKappa ρ α) * nextEpsIter α (γ + 1) :=
              (Ordinal.isNormal_mul_right hMpos).strictMono
                (hyγ.trans ((nextEpsIter_strictMono α) (lt_add_one γ)))
          _ = relKappa ρ (nextEpsIter α (γ + 1)) :=
              (ih (γ + 1) hγ1δ hγ1pos (hγ1δ.le.trans hδle)).symm
          _ ≤ ⨆ η : Set.Iio (nextEpsIter α δ), relKappa ρ η.1 :=
              Ordinal.le_iSup (fun η : Set.Iio (nextEpsIter α δ) => relKappa ρ η.1)
                ⟨nextEpsIter α (γ + 1), (nextEpsIter_strictMono α) hγ1δ⟩
  have hmul := hmain β hβpos le_rfl
  have hEep : (ω : O) ^ nextEpsIter α β = nextEpsIter α β := nextEpsIter_isEps_of_pos α hβpos
  have hElim : IsSuccLimit (nextEpsIter α β) := eps_isSuccLimit hEep
  have hopow : relKappa ρ (nextEpsIter α β) =
      (nextEpsIter α β) ^ (Ordinal.log (nextEpsIter α β) (relLh ρ (relKappa ρ α)) + 1) :=
    hmul.trans (mul_eps_eq_opow_succ_log hEep hMpos)
  have hS := relStops_relKappa_of_isSuccLimit hElim
    (fun η hη => has_before_indexCut p (hη.trans hβcut))
  have hlt_cut : relKappa ρ (nextEpsIter α β) < chainCut ρ := by
    rw [← (kappa_indexCut_eq_chainCut p).2]
    exact relKappa_strictMono (kappa_indexCut_eq_chainCut p).1 hβcut
  exact ⟨hmul, hopow, hS.2.1, hS.2.2.1, hS.2.2.2, hlt_cut⟩

/-- **Unconditional all-base finite `nextEps^[k + 1]` orbit law (ZERO `μ` hypothesis):** -/
theorem relKappa_nextEps_iter_eq_relLh_mul {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α) (k : ℕ) :
    let E := nextEps^[k + 1] α
    let M := relLh ρ (relKappa ρ α)
    relKappa ρ E = M * E ∧
      relKappa ρ E = E ^ (Ordinal.log E M + 1) ∧
      IsSuccLimit (relKappa ρ E) ∧
      Min1 (rel1 ρ) (relKappa ρ E) ∧
      RelStops ρ (relKappa ρ E) ∧
      relKappa ρ E < chainCut ρ := by
  have hEq : nextEpsIter α ((k + 1 : ℕ) : O) = nextEps^[k + 1] α := by
    induction k with
    | zero =>
      change nextEpsIter α (0 + 1) = nextEps α
      rw [nextEpsIter_add_one, nextEpsIter_zero]
    | succ k ih =>
      rw [Nat.cast_succ, nextEpsIter_add_one, ih]
      exact (Function.iterate_succ_apply' nextEps (k + 1) α).symm
  have hcut_all : ∀ n : ℕ, nextEps^[n] α < indexCut ρ p := by
    intro n
    induction n with
    | zero => simpa using hαcut
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact nextEps_lt_indexCut p ih
  have hcut : nextEps^[k + 1] α < indexCut ρ p := hcut_all (k + 1)
  have hpos : (0 : O) < ((k + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos k
  have hnolim : ∀ γ : O, IsSuccLimit γ → γ < ((k + 1 : ℕ) : O) →
      relMuAt ρ (nextEpsIter α γ) < nextEps (nextEpsIter α γ) := by
    intro γ hγlim hγlt
    have hlt_ω : γ < ω := hγlt.trans (Ordinal.natCast_lt_omega0 (k + 1))
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hlt_ω
    cases m with
    | zero => exact (hγlim.bot_lt.ne rfl).elim
    | succ m =>
      have : ((m + 1 : ℕ) : O) = Order.succ (m : O) := by
        rw [Order.succ_eq_add_one, Nat.cast_succ]
      exact ((Order.not_isSuccLimit_succ _) (this ▸ hγlim)).elim
  have hres := relKappa_nextEpsIter_eq_relLh_mul p hρα hαcut hαep hpos (hEq.symm ▸ hcut) hnolim
  simpa only [hEq] using hres

/-- **Unconditional all-base `nextEpsLimit` orbit law (ZERO `μ` hypothesis, ZERO `relKappa` fixity):**
for every `AddIndec ρ` and every epsilon `α` with `ρ < α < indexCut ρ p`:
`relKappa ρ (nextEpsLimit α) = relLh ρ (relKappa ρ α) * nextEpsLimit α
  = (nextEpsLimit α) ^ (Ordinal.log (nextEpsLimit α) (relLh ρ (relKappa ρ α)) + 1)`. -/
theorem relKappa_nextEpsLimit_eq_relLh_mul {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α) :
    let E := nextEpsLimit α
    let M := relLh ρ (relKappa ρ α)
    relKappa ρ E = M * E ∧
      relKappa ρ E = E ^ (Ordinal.log E M + 1) ∧
      IsSuccLimit (relKappa ρ E) ∧
      Min1 (rel1 ρ) (relKappa ρ E) ∧
      RelStops ρ (relKappa ρ E) ∧
      relKappa ρ E < chainCut ρ := by
  have hEq : nextEpsIter α ω = nextEpsLimit α := by
    simpa [mul_one] using (nextEpsLimit_iterate_eq_mul_omega0 α 1).symm
  have hcut : nextEpsIter α ω < indexCut ρ p := hEq.symm ▸ nextEpsLimit_lt_indexCut p hαcut
  have hnolim : ∀ γ : O, IsSuccLimit γ → γ < ω →
      relMuAt ρ (nextEpsIter α γ) < nextEps (nextEpsIter α γ) := by
    intro γ hγlim hγlt
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hγlt
    cases m with
    | zero => exact (hγlim.bot_lt.ne rfl).elim
    | succ m =>
      have : ((m + 1 : ℕ) : O) = Order.succ (m : O) := by
        rw [Order.succ_eq_add_one, Nat.cast_succ]
      exact ((Order.not_isSuccLimit_succ _) (this ▸ hγlim)).elim
  have hres := relKappa_nextEpsIter_eq_relLh_mul p hρα hαcut hαep Ordinal.omega0_pos hcut hnolim
  simpa only [hEq] using hres

/-- Exact `relLh` envelope and `Ordinal.log` invariance across intermediate steps `0 < γ < β`. -/
theorem relLh_nextEpsIter_lt_relLh_mul_next {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α)
    {β γ : O} (hγpos : 0 < γ) (hγβ : γ < β) (hβcut : nextEpsIter α β < indexCut ρ p)
    (hlim_mu : ∀ δ : O, IsSuccLimit δ → δ < β →
      relMuAt ρ (nextEpsIter α δ) < nextEps (nextEpsIter α δ)) :
    let Eγ := nextEpsIter α γ
    let Eβ := nextEpsIter α β
    let M := relLh ρ (relKappa ρ α)
    relLh ρ (relKappa ρ Eγ) < M * nextEps Eγ ∧
      Ordinal.log Eβ (relLh ρ (relKappa ρ Eγ)) = Ordinal.log Eβ M := by
  have hγcut : nextEpsIter α γ < indexCut ρ p :=
    ((nextEpsIter_strictMono α) hγβ).trans hβcut
  have hγep : (ω : O) ^ nextEpsIter α γ = nextEpsIter α γ := nextEpsIter_isEps_of_pos α hγpos
  have hργ : ρ < nextEpsIter α γ := hρα.trans_le (le_nextEpsIter α γ)
  have hμγ : relMuAt ρ (nextEpsIter α γ) < nextEps (nextEpsIter α γ) := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit γ with hz | ⟨ξ, hξ⟩ | hγlim
    · exact (hγpos.ne' hz).elim
    · have hγeq : nextEpsIter α γ = nextEps (nextEpsIter α ξ) := by
        rw [← hξ, Order.succ_eq_add_one, nextEpsIter_add_one]
      rw [hγeq]
      exact (relMuAt_nextEps_le_omega p (hρα.le.trans (le_nextEpsIter α ξ)) (hγeq ▸ hγcut)).2
    · exact hlim_mu γ hγlim hγβ
  have hKγ := (relKappa_nextEpsIter_eq_relLh_mul p hρα hαcut hαep hγpos hγcut
    (fun δ hδlim hδγ => hlim_mu δ hδlim (hδγ.trans hγβ))).1
  have hwall : relLh ρ (relKappa ρ (nextEpsIter α γ)) <
      relLh ρ (relKappa ρ α) * nextEps (nextEpsIter α γ) := by
    calc relLh ρ (relKappa ρ (nextEpsIter α γ))
        < relKappa ρ (nextEpsIter α γ) * nextEps (nextEpsIter α γ) :=
          relLh_lt_relKappa_mul_nextEps_of_relMuAt_lt_nextEps p hργ hγcut hγep hμγ
      _ = relLh ρ (relKappa ρ α) * (nextEpsIter α γ * nextEps (nextEpsIter α γ)) := by
          rw [hKγ, mul_assoc]
      _ = relLh ρ (relKappa ρ α) * nextEps (nextEpsIter α γ) := by
          rw [mul_eps_eq_of_lt (eps_pos hγep) (lt_nextEps _) (nextEps_isEps _)]
  refine ⟨hwall, ?_⟩
  have hEβep : (ω : O) ^ nextEpsIter α β = nextEpsIter α β :=
    nextEpsIter_isEps_of_pos α (hγpos.trans hγβ)
  have hEβ1 : (1 : O) < nextEpsIter α β := eps_one_lt hEβep
  have hMpos : 0 < relLh ρ (relKappa ρ α) :=
    (eps_pos hαep).trans_le
      ((le_relKappa (has_before_indexCut p hαcut)).trans
        (relKappa_le_relLh p.pos
          (RelativeKappaWallRecurrence.boundedReach_of_lt_hasRelKappa
            (kappa_indexCut_eq_chainCut p).1 hαcut)))
  have hnext_le : nextEps (nextEpsIter α γ) ≤ nextEpsIter α β := by
    rw [← nextEpsIter_add_one]
    exact (nextEpsIter_monotone α) (Order.add_one_le_of_lt hγβ)
  have hM_le_lh : relLh ρ (relKappa ρ α) ≤ relLh ρ (relKappa ρ (nextEpsIter α γ)) := by
    have h1 := relLh_lt_relKappa_of_lt p.pos (has_before_indexCut p hγcut)
      (by simpa [nextEpsIter_zero] using (nextEpsIter_strictMono α) hγpos)
    exact h1.le.trans (relKappa_le_relLh p.pos
      (RelativeKappaWallRecurrence.boundedReach_of_lt_hasRelKappa
        (kappa_indexCut_eq_chainCut p).1 hγcut))
  apply le_antisymm
  · by_contra hgt
    have hge : Ordinal.log (nextEpsIter α β) (relLh ρ (relKappa ρ α)) + 1 ≤
        Ordinal.log (nextEpsIter α β) (relLh ρ (relKappa ρ (nextEpsIter α γ))) :=
      Order.add_one_le_of_lt (lt_of_not_ge hgt)
    have hlt1 : relLh ρ (relKappa ρ (nextEpsIter α γ)) <
        (nextEpsIter α β) ^ (Ordinal.log (nextEpsIter α β) (relLh ρ (relKappa ρ α)) + 1) :=
      (hwall.trans_le (mul_le_mul_right hnext_le _)).trans_eq
        (mul_eps_eq_opow_succ_log hEβep hMpos)
    have hle2 : (nextEpsIter α β) ^
        (Ordinal.log (nextEpsIter α β) (relLh ρ (relKappa ρ α)) + 1) ≤
        relLh ρ (relKappa ρ (nextEpsIter α γ)) :=
      ((Ordinal.isNormal_opow hEβ1).monotone hge).trans
        (Ordinal.opow_log_le_self (nextEpsIter α β)
          ((hMpos.trans_le hM_le_lh).ne'))
    exact hlt1.not_ge hle2
  · exact Ordinal.log_mono_right (nextEpsIter α β) hM_le_lh

/-- Sharp 3-way equivalence for `relKappa`-fixity at `nextEpsIter α β`. -/
theorem relKappa_nextEpsIter_eq_self_tfae {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α)
    {β : O} (hβpos : 0 < β) (hβcut : nextEpsIter α β < indexCut ρ p)
    (hlim_mu : ∀ γ : O, IsSuccLimit γ → γ < β →
      relMuAt ρ (nextEpsIter α γ) < nextEps (nextEpsIter α γ)) :
    let E := nextEpsIter α β
    let M := relLh ρ (relKappa ρ α)
    (relKappa ρ E = E ↔ M < E) ∧
      (M < E ↔ Ordinal.log E M = 0) ∧
      (relKappa ρ E = E ↔ (ω : O) ^ (relKappa ρ E) = relKappa ρ E) := by
  let E := nextEpsIter α β
  let M := relLh ρ (relKappa ρ α)
  have hEep : (ω : O) ^ E = E := nextEpsIter_isEps_of_pos α hβpos
  have hE1 : (1 : O) < E := eps_one_lt hEep
  have hMpos : 0 < M :=
    (eps_pos hαep).trans_le
      ((le_relKappa (has_before_indexCut p hαcut)).trans
        (relKappa_le_relLh p.pos
          (RelativeKappaWallRecurrence.boundedReach_of_lt_hasRelKappa
            (kappa_indexCut_eq_chainCut p).1 hαcut)))
  obtain ⟨hmul, hopow, _, _, _, _⟩ :=
    relKappa_nextEpsIter_eq_relLh_mul p hρα hαcut hαep hβpos hβcut hlim_mu
  have hlog_iff : M < E ↔ Ordinal.log E M = 0 :=
    ⟨fun h => Ordinal.log_eq_zero h,
     fun h => by simpa [h] using Ordinal.lt_opow_succ_log_self hE1 M⟩
  have hfix_iff : relKappa ρ E = E ↔ M < E := by
    rw [hlog_iff]
    constructor
    · intro hfix
      by_contra hqne
      have h1lt : (1 : O) < Ordinal.log E M + 1 :=
        (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hqne)).trans_lt (lt_add_one _)
      have hElt : E < E ^ (Ordinal.log E M + 1) := by
        calc E = E ^ (1 : O) := (Ordinal.opow_one E).symm
          _ < E ^ (Ordinal.log E M + 1) := (Ordinal.isNormal_opow hE1).strictMono h1lt
      exact hElt.ne (hfix.symm.trans hopow)
    · intro hq0
      rw [hopow, hq0, zero_add, Ordinal.opow_one]
  have heps_iff : relKappa ρ E = E ↔ (ω : O) ^ (relKappa ρ E) = relKappa ρ E := by
    constructor
    · intro hfix; rw [hfix]; exact hEep
    · intro hKep
      by_contra hne
      have hM_ge : E ≤ M := not_lt.1 fun h => hne (hfix_iff.2 h)
      have hqpos : 0 < Ordinal.log E M := pos_iff_ne_zero.2 fun h => hne (hfix_iff.2 (hlog_iff.2 h))
      have hE_lt_K : E < relKappa ρ E := by
        have h1lt : (1 : O) < Ordinal.log E M + 1 :=
          (Order.one_le_iff_pos.2 hqpos).trans_lt (lt_add_one _)
        calc E = E ^ (1 : O) := (Ordinal.opow_one E).symm
          _ < E ^ (Ordinal.log E M + 1) := (Ordinal.isNormal_opow hE1).strictMono h1lt
          _ = relKappa ρ E := hopow.symm
      have hpow_lt : (ω : O) ^ (Ordinal.log E M + 1) < relKappa ρ E := by
        have hlog_le : Ordinal.log E M ≤ M := Ordinal.log_le_self E M
        have hM_lt_K : M < relKappa ρ E := by
          rw [hmul]
          calc M = M * 1 := (mul_one M).symm
            _ < M * E := (Ordinal.isNormal_mul_right hMpos).strictMono hE1
        have hlog1_lt : Ordinal.log E M + 1 < relKappa ρ E :=
          (eps_isSuccLimit hKep).add_one_lt (hlog_le.trans_lt hM_lt_K)
        rw [← hKep]
        exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hlog1_lt
      have hK_eq : relKappa ρ E = (ω : O) ^ (E * (Ordinal.log E M + 1)) := by
        calc relKappa ρ E = E ^ (Ordinal.log E M + 1) := hopow
          _ = ((ω : O) ^ E) ^ (Ordinal.log E M + 1) := by rw [hEep]
          _ = (ω : O) ^ (E * (Ordinal.log E M + 1)) := (Ordinal.opow_mul ω E _).symm
      have hKmul : E * (Ordinal.log E M + 1) < relKappa ρ E :=
        eps_isPrincipal_mul hKep hE_lt_K
          ((Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans_lt hpow_lt)
      have hbad : relKappa ρ E < relKappa ρ E := by
        calc relKappa ρ E = (ω : O) ^ (E * (Ordinal.log E M + 1)) := hK_eq
          _ < (ω : O) ^ (relKappa ρ E) :=
              (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hKmul
          _ = relKappa ρ E := hKep
      exact lt_irrefl _ hbad
  exact ⟨hfix_iff, hlog_iff, heps_iff⟩

/-- Sharp 4-way `RelStops` / `Min1` / `relKappa`-fixity / `relLh < E` equivalence at
`E = nextEpsIter α β` whenever `relKappa ρ α < E`. -/
theorem relStops_nextEpsIter_iff_of_relKappa_lt {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α)
    {β : O} (hβpos : 0 < β) (hβcut : nextEpsIter α β < indexCut ρ p)
    (hlim_mu : ∀ γ : O, IsSuccLimit γ → γ < β →
      relMuAt ρ (nextEpsIter α γ) < nextEps (nextEpsIter α γ))
    (hκlt : relKappa ρ α < nextEpsIter α β) :
    let E := nextEpsIter α β
    let M := relLh ρ (relKappa ρ α)
    (RelStops ρ E ↔ Min1 (rel1 ρ) E) ∧
      (Min1 (rel1 ρ) E ↔ relKappa ρ E = E) ∧
      (relKappa ρ E = E ↔ M < E) := by
  let E := nextEpsIter α β
  let M := relLh ρ (relKappa ρ α)
  have hEep : (ω : O) ^ E = E := nextEpsIter_isEps_of_pos α hβpos
  have hfix_iff := (relKappa_nextEpsIter_eq_self_tfae p hρα hαcut hαep hβpos hβcut hlim_mu).1
  have hS_of_fix : relKappa ρ E = E → RelStops ρ E := by
    intro hfix
    rw [← hfix]
    exact (relKappa_nextEpsIter_eq_relLh_mul p hρα hαcut hαep hβpos hβcut hlim_mu).2.2.2.2.1
  have hnot_min1 : M < E → False → False := fun _ h => h
  have hmin1_imp_lt : Min1 (rel1 ρ) E → M < E := by
    intro hmin
    by_contra hge
    have hE_le_M : E ≤ M := le_of_not_gt hge
    have hgap := not_relStops_in_rel_component_gap p.pos
      (RelativeKappaWallRecurrence.boundedReach_of_lt_hasRelKappa
        (kappa_indexCut_eq_chainCut p).1 hαcut) hκlt hE_le_M
    exact hgap.1 hmin
  exact ⟨⟨min1_of_relStops, fun hmin => hS_of_fix (hfix_iff.2 (hmin1_imp_lt hmin))⟩,
    ⟨fun hmin => hfix_iff.2 (hmin1_imp_lt hmin), fun hfix => min1_of_relStops (hS_of_fix hfix)⟩,
    hfix_iff⟩

end AllBaseTransfiniteOrbit

/-! ### 3. Arbitrary-Supremum `RelStops` Closure, All-Level `firstIndex` Non-Epsilon Gap Laws,
`relTowerID` / `infOp` `nextEpsLimit^[n]` Closure, and All-Base `RelBHO` `RelStops` Criterion -/

section RelStopsClosureAndGaps

/-- `{L | RelStops ρ L}` is unconditionally closed under arbitrary bounded suprema (`sSup`). -/
theorem relStops_sSup {ρ : O} {S : Set O} (hbdd : BddAbove S)
    (hS : ∀ L ∈ S, RelStops ρ L) :
    RelStops ρ (sSup S) := by
  intro x hx
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [csSup_empty] at hx
    exact (not_lt_zero hx).elim
  · obtain ⟨L, hLS, hxL⟩ := (lt_csSup_iff hbdd hne).1 hx
    obtain ⟨y, hxy, hyL, hnr⟩ := hS L hLS x hxL
    exact ⟨y, hxy, hyL.trans_le (le_csSup hbdd hLS), hnr⟩

/-- Helper: `ξ ≤ relNuVal ρ κ L ξ` for all `ξ ≤ relMuVal ρ κ L`. -/
private theorem le_relNuVal_of_le {ρ κ L : O} (hp : 0 < ρ) (B : RelBlockLaws ρ κ L)
    {ξ : O} (hξ : ξ ≤ relMuVal ρ κ L) :
    ξ ≤ relNuVal ρ κ L ξ := by
  induction ξ using Ordinal.limitRecOn with
  | zero => exact zero_le
  | add_one ζ ih =>
    have hζlt : ζ < relMuVal ρ κ L := (lt_add_one ζ).trans_le hξ
    have hstep : relNuVal ρ κ L ζ < relNuVal ρ κ L (ζ + 1) := by
      rw [relNuVal_succ_eq_lh2_add_kappa hp B hζlt]
      exact (nuVal_le_lh2_le_L hp B hζlt.le).1.trans_lt (lt_add_of_pos_right _ B.pos)
    exact Order.add_one_le_of_lt ((ih hζlt.le).trans_lt hstep)
  | limit ζ hlim ih =>
    rw [relNuVal_isLimit_eq_iSup hp B hlim hξ]
    refine le_of_forall_lt fun x hx => ?_
    exact (lt_add_one x).trans_le
      ((ih (x + 1) (hlim.add_one_lt hx) ((hlim.add_one_lt hx).le.trans hξ)).trans
        (Ordinal.le_iSup (fun y : Set.Iio ζ => relNuVal ρ κ L y.1) ⟨x + 1, hlim.add_one_lt hx⟩))

/-- **Unconditional all-level `firstIndex` wall-exceeds-`nextEps` law:**
for every `AddIndec ρ` and every `d : ℕ`,
`nextEps (firstIndex ρ p (d + 1)) < firstTop ρ (d + 1)`
(equivalently `nextEps (firstIndex ρ p (d + 1)) < relLh ρ (relKappa ρ (firstIndex ρ p (d + 1)))`). -/
theorem nextEps_firstIndex_succ_lt_firstTop {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    let α := firstIndex ρ p (d + 1)
    nextEps α < firstTop ρ (d + 1) ∧
      nextEps α < relLh ρ (relKappa ρ α) := by
  let α := firstIndex ρ p (d + 1)
  have hspec := firstIndex_spec ρ p (d + 1)
  obtain ⟨hρα, hαep⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p hspec.2.2
  have hαcut : α < indexCut ρ p := index_lt_cut p (d + 1)
  have hlh_eq : relLh ρ (relKappa ρ α) = firstTop ρ (d + 1) := by
    rw [hspec.2.1]
    exact relLh_firstRoot_eq_firstTop p (d + 1)
  have hmu_eq : relMuAt ρ α = firstIndex α (addIndec_of_eps hαep) d := by
    unfold relMuAt
    rw [hlh_eq]
    exact relative_first_mu_exact p d
  have hnext_le_mu : nextEps α ≤ relMuAt ρ α := by
    rw [hmu_eq]
    obtain ⟨hαe, he_ep⟩ :=
      DotRelativeSecondEpsilon.fixed_index_is_later_epsilon (addIndec_of_eps hαep)
        (firstIndex_spec α (addIndec_of_eps hαep) d).2.2
    exact nextEps_le_of_lt_eps hαe he_ep
  have hb : BoundedExceptions ρ α := boundedExceptions_of_lt_indexCut p hαcut
  have hb' : ∀ η < α, BoundedExceptions ρ η := fun η h n hn => hb n (hn.trans h.le)
  have T := exceptional_smallIntervals p (exceptional_of_later_epsilon p hρα hαep) hb'
  obtain ⟨C, W, B, hκlim, hdouble⟩ := bundle_of_bounded_smallIntervals p hρα hαep hb T
  obtain ⟨p01, p12, upper, _, _⟩ :=
    RelativeMuFirstLevel.relTerminal_host_of_next_le_mu C W B hαep hκlim hdouble hnext_le_mu
  have hν_lt_lh : relNuVal ρ (relKappa ρ α) (relLh ρ (relKappa ρ α)) (relMuAt ρ α) <
      relLh ρ (relKappa ρ α) :=
    (p01.trans p12).trans_le (upper.trans (nuVal_le_lh2_le_L p.pos B le_rfl).2.1)
  have hlt_lh : nextEps α < relLh ρ (relKappa ρ α) :=
    (hnext_le_mu.trans (le_relNuVal_of_le p.pos B le_rfl)).trans_lt hν_lt_lh
  exact ⟨hlh_eq ▸ hlt_lh, hlt_lh⟩

/-- **Unconditional all-level `firstIndex` non-epsilon gap law:**
for every `AddIndec ρ` and every `d : ℕ`, at `E := nextEps (firstIndex ρ p (d + 1))`,
`relKappa ρ E` is NEITHER fixed (`relKappa ρ E ≠ E`) NOR an epsilon ordinal
(`(ω : O) ^ (relKappa ρ E) ≠ relKappa ρ E`). -/
theorem relKappa_nextEps_firstIndex_succ_not_isEps {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    let E := nextEps (firstIndex ρ p (d + 1))
    relKappa ρ E ≠ E ∧ (ω : O) ^ (relKappa ρ E) ≠ relKappa ρ E := by
  let α := firstIndex ρ p (d + 1)
  obtain ⟨hρα, hαep⟩ :=
    DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p (firstIndex_spec ρ p (d + 1)).2.2
  have hαcut : α < indexCut ρ p := index_lt_cut p (d + 1)
  have hrig := relKappa_nextEps_isEps_iff p hρα hαcut hαep
  have hnot_lt : ¬ relLh ρ (relKappa ρ α) < nextEps α :=
    not_lt.2 (nextEps_firstIndex_succ_lt_firstTop p d).2.le
  have hne : relKappa ρ (nextEps α) ≠ nextEps α := fun h => hnot_lt (hrig.2.1.1 h)
  exact ⟨hne, fun hep => hne (hrig.1.1 hep)⟩

/-- For every `AddIndec ρ` and `d : ℕ`, whenever `relKappa ρ (firstIndex ρ p (d + 1)) < nextEps (firstIndex ρ p (d + 1))`,
`nextEps (firstIndex ρ p (d + 1))` fails both `Min1 (rel1 ρ)` and `RelStops ρ`. -/
theorem not_relStops_nextEps_firstIndex_succ_of_relKappa_lt {ρ : O} (p : AddIndec ρ) (d : ℕ)
    (hκlt : relKappa ρ (firstIndex ρ p (d + 1)) < nextEps (firstIndex ρ p (d + 1))) :
    ¬ Min1 (rel1 ρ) (nextEps (firstIndex ρ p (d + 1))) ∧
      ¬ RelStops ρ (nextEps (firstIndex ρ p (d + 1))) :=
  not_relStops_in_rel_component_gap p.pos
    (RelativeKappaWallRecurrence.boundedReach_of_lt_hasRelKappa
      (kappa_indexCut_eq_chainCut p).1 (index_lt_cut p (d + 1)))
    hκlt (nextEps_firstIndex_succ_lt_firstTop p d).2.le

/-- **Unconditional all-base `d = 0` `RelStops` failure at `nextEps (firstIndex ρ p 1)`:**
for EVERY `AddIndec ρ`, `nextEps (firstIndex ρ p 1)` fails both `Min1 (rel1 ρ)` and `RelStops ρ`. -/
theorem not_relStops_nextEps_firstIndex_one {ρ : O} (p : AddIndec ρ) :
    ¬ Min1 (rel1 ρ) (nextEps (firstIndex ρ p 1)) ∧
      ¬ RelStops ρ (nextEps (firstIndex ρ p 1)) := by
  have hfix : relKappa ρ (firstIndex ρ p 1) = firstIndex ρ p 1 :=
    (first_relative_triple_index_fixed p).2
  have hκlt : relKappa ρ (firstIndex ρ p 1) < nextEps (firstIndex ρ p 1) := by
    rw [hfix]; exact lt_nextEps _
  exact not_relStops_nextEps_firstIndex_succ_of_relKappa_lt p 0 hκlt

/-! #### General-ladder (`baseΩ τ`) `nextEpsLimit^[n]` closure of `relTowerID τ (m + 1)` and `infOp τ` -/

section RelTowerNextEpsLimitClosure

private theorem nest_isPrincipal_of_ladder {Ω : ℕ → O} (L : Ladder Ω) {n m : ℕ} :
    IsPrincipal (· + ·) (nest Ω n m) := by
  rw [nest]
  split_ifs with h
  · exact thetaLim_principal L m _
  · exact thetaLim_principal L m 0

private theorem Omega1_lt_nest_succ_of_ladder {Ω : ℕ → O} (L : Ladder Ω) (m : ℕ) :
    Ω 1 < nest Ω (m + 2) 1 := by
  have hstep : ∀ k : ℕ, nest Ω (k + 1) 1 < nest Ω (k + 2) 1 := by
    intro k
    have h1 : nest Ω (k + 1) 1 = bigTheta Ω (k + 2) 1 1 := nest_eq L (by omega)
    have h2 : bigTheta Ω (k + 2) 1 1 < thetaSup Ω (k + 2) 1 := lt_thetaSup L (by omega) 1
    have h3 : thetaSup Ω (k + 2) 1 = nest Ω (k + 2) 1 := thetaSup_eq_nest L (by omega)
    exact (h1 ▸ h2).trans_eq h3
  have hbase : Ω 1 = nest Ω 1 1 := by
    rw [nest, if_neg (lt_irrefl _)]
    exact (thetaLim_zero L 1).symm
  induction m with
  | zero => exact hbase.symm ▸ hstep 0
  | succ m ih => exact ih.trans (hstep (m + 1))

private theorem TLim_Omega1_of_ladder {Ω : ℕ → O} (L : Ladder Ω) : TLim Ω 1 (Ω 1) := by
  rw [← thetaLim_zero L 1]
  exact TLim.high le_rfl (L.pos _) (TLim.lowΩ (L.pos 1))

private theorem starLim_two_Omega1_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    starLim Ω 0 (Ω 1 + Ω 1) = 0 := by
  apply le_antisymm _ zero_le
  have h := starLim_add_le (m := 0) L (TLim_Omega1_of_ladder L) (TLim_Omega1_of_ladder L)
  rw [starLim_Omega1 L, max_self] at h
  exact h

/-- For EVERY ladder `L : Ladder Ω` and every `α < Ω 1` with `Ω 1 + Ω 1 + α < thetaLimSup Ω 1`,
`thetaLim Ω 0 (Ω 1 + Ω 1 + α)` is an `IsEpsLimit` strictly above `α`. -/
theorem isEpsLimit_thetaLim_two_Omega1_add_of_ladder {Ω : ℕ → O} (L : Ladder Ω) {α : O}
    (hα : α < Ω 1) (hdom : Ω 1 + Ω 1 + α < thetaLimSup Ω 1) :
    IsEpsLimit (thetaLim Ω 0 (Ω 1 + Ω 1 + α)) ∧
      α < thetaLim Ω 0 (Ω 1 + Ω 1 + α) := by
  let E := thetaLim Ω 0 (Ω 1 + Ω 1 + α)
  have hdvd : Ω 1 ∣ Ω 1 + Ω 1 := dvd_add (dvd_refl (Ω 1)) (dvd_refl (Ω 1))
  have hα_lt_E : α < E := lt_thetaLim_add L hdvd hα hdom
  have hE_ep : (ω : O) ^ E = E := by
    have hge : Ω 1 ≤ Ω 1 + Ω 1 + α := le_self_add.trans le_self_add
    exact ((thetaLim_epsilon_iff (m := 0) L hdom).2 hge).1
  have hE_lim : IsEpsLimit E := by
    refine ⟨hE_ep, fun x hx => ?_⟩
    have hx_lt_Omega1 : x < Ω 1 := hx.trans (thetaLim_lt L hdom)
    have hsum_lt : Ω 1 + x < Ω 1 + Ω 1 + α :=
      ((Ordinal.isNormal_add_right (Ω 1)).strictMono hx_lt_Omega1).trans_le le_self_add
    have hdom_x : Ω 1 + x < thetaLimSup Ω 1 := hsum_lt.trans hdom
    have hx_lt_e : x < thetaLim Ω 0 (Ω 1 + x) :=
      lt_thetaLim_add L (dvd_refl (Ω 1)) hx_lt_Omega1 hdom_x
    have he_ep : (ω : O) ^ thetaLim Ω 0 (Ω 1 + x) = thetaLim Ω 0 (Ω 1 + x) :=
      ((thetaLim_epsilon_iff (m := 0) L hdom_x).2 le_self_add).1
    have hstar_x : starLim Ω 0 (Ω 1 + x) < E := by
      have hle := starLim_add_low L (TLim_Omega1_of_ladder L) hx_lt_Omega1
      rw [starLim_Omega1 L, max_eq_right (zero_le : (0 : O) ≤ x)] at hle
      exact hle.trans_lt hx
    have he_lt_E : thetaLim Ω 0 (Ω 1 + x) < E :=
      thetaLim_lt_of_lt (m := 0) L hdom_x hdom hsum_lt hstar_x
    exact (nextEps_le_of_lt_eps hx_lt_e he_ep).trans_lt he_lt_E
  exact ⟨hE_lim, hα_lt_E⟩

/-- **Unconditional all-base `nextEpsLimit`-closure of EVERY positive relative Wilken tower level
`relTowerID τ (m + 1)`** (including `m = 0`, `RelBHO = relTowerID τ 1`), for every `τ ∈ E₁`. -/
theorem nextEpsLimit_lt_relTowerID_succ {τ : O} (hτ : IsE1 τ) (m : ℕ) {α : O}
    (hα : α < relTowerID τ (m + 1)) :
    nextEpsLimit α < relTowerID τ (m + 1) := by
  let L := baseLadder hτ
  have hσ : α < baseΩ τ 1 := hα.trans ((relTowerID_lt_infOp hτ (m + 1)).trans (oneInf_lt L))
  have hnest_gt : baseΩ τ 1 < nest (baseΩ τ) (m + 2) 1 := Omega1_lt_nest_succ_of_ladder L m
  have htwo_lt : baseΩ τ 1 + baseΩ τ 1 < nest (baseΩ τ) (m + 2) 1 :=
    nest_isPrincipal_of_ladder L hnest_gt hnest_gt
  have hα_lt_nest : α < nest (baseΩ τ) (m + 2) 1 := hσ.trans hnest_gt
  have hsum_lt_nest : baseΩ τ 1 + baseΩ τ 1 + α < nest (baseΩ τ) (m + 2) 1 :=
    nest_isPrincipal_of_ladder L htwo_lt hα_lt_nest
  have hdom_nest : nest (baseΩ τ) (m + 2) 1 < thetaLimSup (baseΩ τ) 1 :=
    nest_lt_thetaLimSup_of_ladder L (by omega)
  have hdom_sum : baseΩ τ 1 + baseΩ τ 1 + α < thetaLimSup (baseΩ τ) 1 :=
    hsum_lt_nest.trans hdom_nest
  obtain ⟨hE_lim, hα_lt_E⟩ := isEpsLimit_thetaLim_two_Omega1_add_of_ladder L hσ hdom_sum
  have hstar_lt : starLim (baseΩ τ) 0 (baseΩ τ 1 + baseΩ τ 1 + α) <
      thetaLim (baseΩ τ) 0 (nest (baseΩ τ) (m + 2) 1) := by
    have hle := starLim_add_low L
      (TLim.add (TLim_Omega1_of_ladder L) (TLim_Omega1_of_ladder L)) hσ
    rw [starLim_two_Omega1_of_ladder L, max_eq_right (zero_le : (0 : O) ≤ α)] at hle
    rw [← thetaSup_eq_thetaLim_nest_of_ladder L (m + 1)]
    exact hle.trans_lt hα
  have hE_lt : thetaLim (baseΩ τ) 0 (baseΩ τ 1 + baseΩ τ 1 + α) < relTowerID τ (m + 1) := by
    unfold relTowerID
    rw [thetaSup_eq_thetaLim_nest_of_ladder L (m + 1)]
    exact thetaLim_lt_of_lt (m := 0) L hdom_sum hdom_nest hsum_lt_nest hstar_lt
  exact (nextEpsLimit_le_of_isEpsLimit hE_lim hα_lt_E).trans_lt hE_lt

/-- Every positive relative Wilken tower level `relTowerID τ (m + 1)` (`τ ∈ E₁`) is closed under
all finite iterates `nextEpsLimit^[n] α = nextEpsIter α (ω * n)`. -/
theorem nextEpsLimit_iterate_lt_relTowerID_succ {τ : O} (hτ : IsE1 τ) (m n : ℕ) {α : O}
    (hα : α < relTowerID τ (m + 1)) :
    nextEpsLimit^[n] α < relTowerID τ (m + 1) ∧
      nextEpsIter α (ω * (n : O)) < relTowerID τ (m + 1) := by
  have hiter : nextEpsLimit^[n] α < relTowerID τ (m + 1) := by
    induction n with
    | zero => simpa using hα
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact nextEpsLimit_lt_relTowerID_succ hτ m ih
  exact ⟨hiter, (nextEpsLimit_iterate_eq_mul_omega0 α n) ▸ hiter⟩

/-- `infOp τ` (`τ ∈ E₁`) is closed under all finite iterates `nextEpsLimit^[n] α = nextEpsIter α (ω * n)`. -/
theorem nextEpsLimit_iterate_lt_infOp {τ : O} (hτ : IsE1 τ) (n : ℕ) {α : O}
    (hα : α < infOp τ) :
    nextEpsLimit^[n] α < infOp τ ∧
      nextEpsIter α (ω * (n : O)) < infOp τ := by
  rw [← iSup_relTowerID_eq_infOp τ] at hα
  obtain ⟨m, hαm⟩ := Ordinal.lt_iSup_iff.1 hα
  have hαsucc : α < relTowerID τ (m + 1) :=
    hαm.trans (HeightRelBaseWilkenMuTower.relTowerID_strictMono hτ (Nat.lt_succ_self m))
  obtain ⟨h1, h2⟩ := nextEpsLimit_iterate_lt_relTowerID_succ hτ m n hαsucc
  exact ⟨h1.trans (relTowerID_lt_infOp hτ (m + 1)), h2.trans (relTowerID_lt_infOp hτ (m + 1))⟩

end RelTowerNextEpsLimitClosure

/-! #### All-base `RelBHO` (`firstIndex τ p 1 = relTowerID τ 1`) `RelStops` criterion -/

section RelBHORelStopsCriterion

/-- Helper: every epsilon `β` with `ρ < β ≤ firstIndex ρ p 1` is fixed by `relKappa ρ`
and satisfies `RelStops ρ β`. -/
theorem relKappa_fixed_and_relStops_of_eps_le_firstIndex_one {ρ β : O} (p : AddIndec ρ)
    (hρβ : ρ < β) (hβep : (ω : O) ^ β = β) (hβle : β ≤ firstIndex ρ p 1) :
    relKappa ρ β = β ∧ RelStops ρ β := by
  have hβcut : β < indexCut ρ p := hβle.trans_lt (index_lt_cut p 1)
  have hfix : relKappa ρ β = β := by
    have hb : BoundedExceptions ρ β := boundedExceptions_of_lt_indexCut p hβcut
    have hchart : ∀ γ : O, ρ < γ → γ < β → (ω : O) ^ γ = γ →
        RelativeRowTwoSkeleton.RelSmallIntervals ρ (relKappa ρ γ) := by
      intro γ hργ hγβ hγep
      have hγb : BoundedExceptions ρ γ := fun i hi => hb i (hi.trans hγβ.le)
      exact exceptional_smallIntervals p (exceptional_of_later_epsilon p hργ hγep)
        (fun η hη i hi => hγb i (hi.trans hη.le))
    have hmu_small : ∀ γ : O, ρ < γ → γ < β → (ω : O) ^ γ = γ →
        relMuVal ρ (relKappa ρ γ) (relLh ρ (relKappa ρ γ)) < nextEps γ := by
      intro γ hργ hγβ hγep
      by_contra hge
      have hbig : nextEps γ ≤ relMuAt ρ γ := not_lt.1 hge
      have hfirst0 : firstIndex γ (addIndec_of_eps hγep) 0 ≤ relMuAt ρ γ := by
        have h0eq : firstIndex γ (addIndec_of_eps hγep) 0 = nextEps γ := by
          have hroot0 := HeightAllLevelTowerBridge.firstRoot_zero_of_eps hγep
          have hspec0 := firstIndex_spec γ (addIndec_of_eps hγep) 0
          have hfix0 := (RelativeBelowEpsilon.relKappa_nextEps (addIndec_of_eps hγep)
            (nextEps_spec γ)).2
          have hKeq : relKappa γ (firstIndex γ (addIndec_of_eps hγep) 0) =
              relKappa γ (nextEps γ) := by
            rw [hspec0.2.1, hroot0, hfix0]
          rcases lt_trichotomy (firstIndex γ (addIndec_of_eps hγep) 0) (nextEps γ) with h1 | heq | h2
          · exact ((relKappa_strictMono
              (RelativeBelowEpsilon.relKappa_nextEps (addIndec_of_eps hγep) (nextEps_spec γ)).1
              h1).ne hKeq).elim
          · exact heq
          · exact ((relKappa_strictMono hspec0.1 h2).ne hKeq.symm).elim
        exact h0eq.symm ▸ hbig
      have hleast := (firstIndex_succ_isLeast_relative_mu p 0).2 ⟨hγep, hργ, hfirst0⟩
      exact (hγβ.trans_le hβle).not_ge hleast
    exact (relKappa_fixed_of_mu_lt_below p hρβ hβep hb hchart hmu_small).2
  have hS := relStops_relKappa_of_isSuccLimit (eps_isSuccLimit hβep)
    (fun η hη => has_before_indexCut p (hη.trans hβcut))
  rw [hfix] at hS
  exact ⟨hfix, hS.2.2.2⟩

/-- For every Wilken base `τ ∈ E₁` (`p : AddIndec τ`), if `relTowerID τ 1 ≤ firstIndex τ p 1`,
then `relKappa τ (relTowerID τ 1) = relTowerID τ 1` and `RelStops τ (relTowerID τ 1)`. -/
theorem relStops_relTowerID_one_of_le_firstIndex_one {τ : O} (hτ : IsE1 τ) (p : AddIndec τ)
    (hle : relTowerID τ 1 ≤ firstIndex τ p 1) :
    relKappa τ (relTowerID τ 1) = relTowerID τ 1 ∧ RelStops τ (relTowerID τ 1) :=
  relKappa_fixed_and_relStops_of_eps_le_firstIndex_one p
    (lt_relTowerID hτ 1) (isEps_relTowerID hτ 1) hle

/-- **All-base `RelBHO` (`firstIndex τ p 1 = relTowerID τ 1`) `RelStops` criterion:**
for every Wilken base `τ ∈ E₁` (`p : AddIndec τ`) with `relTowerID τ 1 ≤ firstIndex τ p 1`,
`firstIndex τ p 1 = relTowerID τ 1 ↔ ¬ RelStops τ (nextEps (relTowerID τ 1))`. -/
theorem firstIndex_one_eq_relTowerID_one_iff_not_relStops_nextEps {τ : O}
    (hτ : IsE1 τ) (p : AddIndec τ) (hle : relTowerID τ 1 ≤ firstIndex τ p 1) :
    firstIndex τ p 1 = relTowerID τ 1 ↔ ¬ RelStops τ (nextEps (relTowerID τ 1)) := by
  constructor
  · intro heq
    rw [← heq]
    exact (not_relStops_nextEps_firstIndex_one p).2
  · intro hnotS
    rcases hle.eq_or_lt with heq | hlt
    · exact heq.symm
    · exfalso
      have hα1_ep : (ω : O) ^ firstIndex τ p 1 = firstIndex τ p 1 :=
        (DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p (firstIndex_spec τ p 1).2.2).2
      have hnext_le : nextEps (relTowerID τ 1) ≤ firstIndex τ p 1 :=
        nextEps_le_of_lt_eps hlt hα1_ep
      have hS := (relKappa_fixed_and_relStops_of_eps_le_firstIndex_one p
        ((lt_relTowerID hτ 1).trans (lt_nextEps _)) (nextEps_isEps _) hnext_le).2
      exact hnotS hS

end RelBHORelStopsCriterion

end RelStopsClosureAndGaps

/-! ### 4. `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nFour : NONote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaAddOne : NONote := ⟨.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaAddTwo : NONote := ⟨.oadd nOne.val 1 nTwo.val, by decide⟩

private def nPowOmegaAddTwo : NONote := ⟨.oadd nOmegaAddTwo.val 1 .zero, by decide⟩
private def nPowOmegaAddTwoWall : NONote :=
  ⟨.oadd nOmegaAddTwo.val 1 (.oadd nOne.val 1 nThree.val), by decide⟩
private def nPowOmegaAddTwoPast : NONote :=
  ⟨.oadd nOmegaAddTwo.val 1 (.oadd nOne.val 1 nFour.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω + 1)) = ω ^ (ω + 1) + ω + 2` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaAddOne :
    endpoint (.oadd nOmegaAddOne.val 1 .zero) =
      .oadd nOmegaAddOne.val 1 (.oadd nOne.val 1 nTwo.val) := by
  decide

/-- Below `ε₀`: `intervalCheck (ω ^ (ω + 2)) (ω ^ (ω + 2) + ω + 3) = true` (`by decide`). -/
theorem r1calc_intervalCheck_omegaPowOmegaAddTwo_wall :
    intervalCheck nPowOmegaAddTwo nPowOmegaAddTwoWall = true := by
  decide

/-- Below `ε₀`: `intervalCheck (ω ^ (ω + 2)) (ω ^ (ω + 2) + ω + 4) = false` (`by decide`). -/
theorem r1calc_intervalCheck_omegaPowOmegaAddTwo_past :
    intervalCheck nPowOmegaAddTwo nPowOmegaAddTwoPast = false := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit

#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relLh_lt_relKappa_mul_nextEps_of_relMuAt_lt_nextEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relKappa_nextEps_eq_relKappa_mul_nextEps_of_relMuAt_lt_nextEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relMuAt_nextEps_le_omega
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relLh_nextEps_lt_relKappa_mul_nextEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relKappa_nextEps_nextEps_eq
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relKappa_nextEpsIter_eq_relLh_mul
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relKappa_nextEps_iter_eq_relLh_mul
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relKappa_nextEpsLimit_eq_relLh_mul
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relLh_nextEpsIter_lt_relLh_mul_next
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relKappa_nextEpsIter_eq_self_tfae
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relStops_nextEpsIter_iff_of_relKappa_lt
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relStops_sSup
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.nextEps_firstIndex_succ_lt_firstTop
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relKappa_nextEps_firstIndex_succ_not_isEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.not_relStops_nextEps_firstIndex_succ_of_relKappa_lt
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.not_relStops_nextEps_firstIndex_one
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.isEpsLimit_thetaLim_two_Omega1_add_of_ladder
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.nextEpsLimit_lt_relTowerID_succ
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.nextEpsLimit_iterate_lt_relTowerID_succ
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.nextEpsLimit_iterate_lt_infOp
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relKappa_fixed_and_relStops_of_eps_le_firstIndex_one
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.relStops_relTowerID_one_of_le_firstIndex_one
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.firstIndex_one_eq_relTowerID_one_iff_not_relStops_nextEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.r1calc_endpoint_omegaPowOmegaAddOne
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.r1calc_intervalCheck_omegaPowOmegaAddTwo_wall
#print axioms LogicUnity.CrossRepo.HeightRelStopsTransfiniteOrbit.r1calc_intervalCheck_omegaPowOmegaAddTwo_past
