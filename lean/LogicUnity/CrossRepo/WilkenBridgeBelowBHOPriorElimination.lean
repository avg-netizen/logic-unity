import LogicUnity.CrossRepo.DotWilkenBridgeFirstArithmeticWall
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWall
import LogicUnity.CrossRepo.DotWilkenBridgePrincipalGridBound
import LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls
import LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
import R1Calculator

/-!
# Unconditional Prior-Wall Closure Below `BHO` and Elimination of `Prior`

This module proves unconditionally that for every epsilon ordinal `a ≤ towerID 1` (`BHO`)
and every `β < a`, the empty-scope repaired-Wilken wall total satisfies
`(trackingPair [] β).total < a` (in particular, `towerID 1` is closed under
`β ↦ (trackingPair [] β).total`).

This immediately eliminates the undischarged hypothesis
`Prior : ∀ β < a, (trackingPair [] β).total < a` from:
1. `DotWilkenBridgeMixedBranchLocal.repaired_singleton_grid_and_small_tail`
2. `DotWilkenBridgeMixedBranchLocal.repaired_mixed_cap_with_residual_total`
3. `DotWilkenBridgeMixedBranchWall.repaired_mixed_branch_wall`
4. `WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_transfinite_grid_total`
5. `WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_transfinite_landmark_global_wall`

It also yields:
- an unconditional closed-form repaired-Wilken global wall and exact `% a` remainder for every
  epsilon ordinal `a < towerID 1` whose `lambdaOp` grid exponent satisfies `x + k < a`;
- unconditional exact `% a` remainder `(trackingPair [] (logend δ)).total` at every transfinite
  post-diagonal landmark `postTransfiniteLandmark δ = φ(ω + 1, δ, 0)`
  (`ω ≤ δ < a < smallVeblenOrdinal`);
- unconditional native/repaired bridges with `(trackingPair [] a).total ≤ lhVal a` for **all**
  transfinite successors `δ` (`¬ IsSuccLimit δ`, `% a = 0`) and **all** `ω`-cofinal limits `δ`
  (`IsSuccLimit δ ∧ logend δ = 1`, `% a = 1`).
-/

namespace LogicUnity.CrossRepo.WilkenBridgeBelowBHOPriorElimination

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W84CorrectedGlobalKappaDepth (paperGlobalPrincipal)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W102IntrinsicCountableAdditiveCut (intrinsic_additive_cut)
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W197PublicScopeProjection (virtual_state_is_global)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightThetaSvo hiding O
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope primary_floor singleton_scope_mu)
open DotWilkenBridgeEpsilonGridIdentity
open DotWilkenBridgeFirstArithmeticWall
open DotWilkenBridgeGlobalWall
open DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgePrincipalGridBound (strict_global_kappa_principal)
open DotWilkenBridgeMixedBranchLocal
open DotWilkenBridgeMixedBranchWall
open DotWilkenBridgeMixedBranchArgument (phaseB)
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeRankedCapRaw (cutGrid cutExp)
open DotWilkenBridgePowerCapBaseChange (terminal_limit_root_wall)
open DotWilkenBridgePostDiagonalEarly DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeRelativeWallAdd (relativeWallIndex)
open AnswerCoreFirstChainThreshold
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open WilkenBridgeAllEpsBelowBHOWalls
open WilkenBridgePostDiagonalRepairedWalls (repaired_post_transfinite_grid_total)
open WilkenBridgePostDiagonalTransfiniteWalls
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)

open private paper_one from
  LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open private empty_tracking_zero_total from
  LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
open private sub_opow_log_lt_local from
  LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero

noncomputable section
set_option maxHeartbeats 1500000

/-! ### Section 1: Unconditional Prior-Wall Closure Below `BHO` -/

private theorem trackingPair_empty_eq_primary {β : O} (hβ : β < infOp 1) :
    let u : State primaryBlock :=
      ⟨.unit, β, trivial,
        by change β ≤ infOp primaryBlock.floor; rw [primary_floor]; exact hβ.le,
        by change β < infOp primaryBlock.floor; rw [primary_floor]; exact hβ⟩
    trackingPair [] β = localCountableFix u := by
  intro u
  have ct : β < (ω₁ : O) :=
    hβ.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  rw [trackingPair, if_pos rfl, dif_pos ct]
  exact (virtual_state_is_global u rfl ct).symm

private theorem primary_unit_base : (Stack.unit (C := primaryBlock)).base = 1 := by
  change max (upsilon (primaryBlock.limit + (primaryBlock.width : O))) 1 = 1
  have h0 : primaryBlock.limit + (primaryBlock.width : O) = 0 := by
    simp [primaryBlock]
  rw [h0, upsilon_zero, max_eq_right zero_le_one]

/-- The empty-scope repaired-Wilken wall total at `1` is `1`. -/
theorem trackingPair_empty_one_total : (trackingPair [] 1).total = 1 := by
  have h1Inf : (1 : O) < infOp 1 :=
    (one_lt_of_eps (by rw [towerID_eq_thetaSup]; exact HeightTowerLocChains.isEps_thetaSup 1)).trans
      (eps_first_sector_bho_inf le_rfl)
  let u : State primaryBlock :=
    ⟨.unit, 1, trivial,
      by change (1 : O) ≤ infOp primaryBlock.floor; rw [primary_floor]; exact h1Inf.le,
      by change (1 : O) < infOp primaryBlock.floor; rw [primary_floor]; exact h1Inf⟩
  have hu : trackingPair [] 1 = localCountableFix u := trackingPair_empty_eq_primary h1Inf
  have hP : IsAddPrincipal (1 : O) :=
    ⟨by simpa only [opow_zero] using isPrincipal_add_omega0_opow 0, one_ne_zero⟩
  have hfix : localCountableFix u = (paperGlobalPrincipal 1, 0) := by
    rw [localCountableFix, localFix_unfold, repairedBody, body]
    have hfirst : first u (principalκ u) = paperGlobalPrincipal 1 := by
      rw [first, if_pos ⟨rfl, hP⟩]
    have hbody : (first u (body (fun y hy => (globalFix y (hy.trans primaryBlock.small)).2) u
        (fun t _ => localFix (fun y hy => (globalFix y (hy.trans primaryBlock.small)).2) t)).1,
      (body (fun y hy => (globalFix y (hy.trans primaryBlock.small)).2) u
        (fun t _ => localFix (fun y hy => (globalFix y (hy.trans primaryBlock.small)).2) t)).2) =
        (first u (principalκ u), 0) := by
      simp [body, selectPlan, u, hP]
    simpa [body, hfirst] using hbody
  rw [hu, hfix, paper_one, Pair.total, add_zero]

/-- **Core unconditional prior-wall closure theorem below `BHO`**:
for every epsilon ordinal `a ≤ towerID 1` and every `β < a`,
`(trackingPair [] β).total < a`. -/
theorem trackingPair_empty_total_lt_eps_of_le_BHO {a : O}
    (E : IsEps a) (AH : a ≤ towerID 1) :
    ∀ β < a, (trackingPair [] β).total < a := by
  have haInf : a < infOp 1 := eps_first_sector_bho_inf AH
  have ap : (0 : O) < a := (one_lt_of_eps E).pos
  intro β
  induction β using Ordinal.lt_wf.induction with
  | h β IH =>
    intro hβa
    rcases eq_zero_or_pos β with rfl | hβpos
    · rw [empty_tracking_zero_total]; exact ap
    rcases eq_or_lt_of_le (one_le_iff_pos.2 hβpos) with rfl | h1lt
    · rw [trackingPair_empty_one_total]; exact one_lt_of_eps E
    have hβInf : β < infOp 1 := hβa.trans haInf
    have hβct : β < (ω₁ : O) :=
      hβInf.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
    let u : State primaryBlock :=
      ⟨.unit, β, trivial,
        by change β ≤ infOp primaryBlock.floor; rw [primary_floor]; exact hβInf.le,
        by change β < infOp primaryBlock.floor; rw [primary_floor]; exact hβInf⟩
    have hu : trackingPair [] β = localCountableFix u := trackingPair_empty_eq_primary hβInf
    by_cases hP : IsAddPrincipal β
    · by_cases hEβ : IsEps β
      · have hlt : (trackingPair [] β).total < nextEps β :=
          global_wilken_wall_below_nextEps_of_before_BHO hEβ (hβa.trans_le AH)
        exact hlt.trans_le (nextEps_le_of_lt_eps hβa E)
      · have hBase : u.stack.base = 1 := primary_unit_base
        have hUp : u.stack.base < u.x := by rw [hBase]; exact h1lt
        have hLog := fixed_log (fun y hy => (globalFix y (hy.trans primaryBlock.small)).2)
          u hP hUp hEβ
        set Q := current_quotient_guard
          (reference_policy u.stack.bases (u.stack.bases_E u.legal))
          (u.stack.baseE u.legal) (u.stack.countable_base u.legal) hUp u.inside hP hEβ
        set q : O := log ω (u.x / u.stack.base)
        have hqEq : q = log ω β := by
          change log ω (β / u.stack.base) = log ω β
          rw [hBase, Ordinal.div_one]
        have hqLt : q < β := by
          rw [hqEq]
          refine lt_of_le_of_ne (log_le_self ω β) ?_
          intro hEq
          apply hEβ
          rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hP.1 with hZ | ⟨e, he⟩
          · exact (hβpos.ne' hZ).elim
          · have hle : log ω β = e := by rw [← he, log_opow one_lt_omega0]
            have hβe : β = e := hEq.symm.trans hle
            change (ω : O) ^ β = β
            rw [hβe]
            exact he.trans hβe
        have hFst : (localCountableFix u).1 = paperGlobalPrincipal β := by
          rw [localCountableFix, hLog]
          exact if_pos ⟨rfl, hP⟩
        have hSnd : (localCountableFix u).2 = (trackingPair [] q).total := by
          rw [localCountableFix, hLog]
          change (localCountableFix (u.cut q Q.1)).total = _
          have hqInf : q < infOp 1 := hqLt.trans hβInf
          have hqct : q < (ω₁ : O) :=
            hqInf.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
          have hEq : localCountableFix (u.cut q Q.1) = trackingPair [] q := by
            rw [trackingPair, if_pos rfl, dif_pos hqct]
            exact virtual_state_is_global (u.cut q Q.1) rfl hqct
          exact congrArg Pair.total hEq
        have hKlt : paperGlobalPrincipal β < a := by
          rw [← fixed_kappa_global β hβct hP, ← first_sector_epsilon_grid_identity E AH]
          exact strict_global_kappa_principal hP (epsP₁₉ E) haInf hβa
        have hSndlt : (trackingPair [] q).total < a :=
          IH q hqLt (hqLt.trans hβa)
        rw [hu, Pair.total, hFst, hSnd]
        exact (principal_of_eps E) hKlt hSndlt
    · have hSum := fixed_sum (fun y hy => (globalFix y (hy.trans primaryBlock.small)).2)
        u hβpos.ne' hP
      set K := chosenCut u hβpos.ne' hP
      have hCut := intrinsic_additive_cut u hβpos.ne' hP
      change K.g = (ω : O) ^ log ω β ∧ K.d = β - (ω : O) ^ log ω β at hCut
      have hGlt : K.g < β := by
        have hle : (ω : O) ^ log ω β ≤ β := opow_log_le_self ω hβpos.ne'
        refine lt_of_le_of_ne (hCut.1 ▸ hle) ?_
        intro hEq
        apply hP
        rw [← hEq, hCut.1]
        exact ⟨isPrincipal_add_omega0_opow _, opow_ne_zero _ omega0_pos.ne'⟩
      have hDlt : K.d < β := hCut.2 ▸ sub_opow_log_lt_local hβpos
      have hGEq : localCountableFix (u.cut K.g K.gle) = trackingPair [] K.g := by
        have hgct : K.g < (ω₁ : O) :=
          (hGlt.trans hβInf).trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
        rw [trackingPair, if_pos rfl, dif_pos hgct]
        exact virtual_state_is_global (u.cut K.g K.gle) rfl hgct
      have hDEq : localCountableFix (u.cut K.d K.dle) = trackingPair [] K.d := by
        have hdct : K.d < (ω₁ : O) :=
          (hDlt.trans hβInf).trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
        rw [trackingPair, if_pos rfl, dif_pos hdct]
        exact virtual_state_is_global (u.cut K.d K.dle) rfl hdct
      have hTot : (localCountableFix u).total =
          (trackingPair [] K.g).total + (trackingPair [] K.d).total := by
        rw [localCountableFix, hSum]
        change Pair.total ((localCountableFix (u.cut K.g K.gle)).total +
          (localCountableFix (u.cut K.d K.dle)).1,
          (localCountableFix (u.cut K.d K.dle)).2) = _
        rw [Pair.total, add_assoc, ← Pair.total, hGEq, hDEq]
      rw [hu, hTot]
      exact (principal_of_eps E) (IH K.g hGlt (hGlt.trans hβa)) (IH K.d hDlt (hDlt.trans hβa))

/-- `BHO` (`towerID 1`) is unconditionally closed under `β ↦ (trackingPair [] β).total`. -/
theorem trackingPair_empty_total_lt_BHO :
    ∀ β < towerID 1, (trackingPair [] β).total < towerID 1 := by
  have hEBHO : IsEps (towerID 1) := by
    rw [towerID_eq_thetaSup]
    exact HeightTowerLocChains.isEps_thetaSup 1
  exact trackingPair_empty_total_lt_eps_of_le_BHO hEBHO le_rfl

/-! ### Section 2: Unconditional Mixed-Branch Local & Global Walls -/

/-- Unconditional version of `DotWilkenBridgeMixedBranchLocal.repaired_singleton_grid_and_small_tail`:
the `Prior` hypothesis is discharged via `trackingPair_empty_total_lt_eps_of_le_BHO`. -/
theorem repaired_singleton_grid_and_small_tail_uncond {a : O} (E : IsEps a) (AH : a ≤ towerID 1) :
    ∀ δ < a, ∀ r < a, 0 < δ → ∀ (s : State primaryBlock), s.stack = .push .unit a →
      s.x = a * δ + r →
      (localCountableFix s).total =
        a * δ + (trackingPair [] (logend δ)).total + (trackingPair [] r).total :=
  repaired_singleton_grid_and_small_tail E AH (trackingPair_empty_total_lt_eps_of_le_BHO E AH)

/-- Unconditional version of `DotWilkenBridgeMixedBranchLocal.repaired_mixed_cap_with_residual_total`:
the `Prior` hypothesis is discharged via `trackingPair_empty_total_lt_eps_of_le_BHO`. -/
theorem repaired_mixed_cap_with_residual_total_uncond {a δ r : O}
    (E : IsEps a) (AH : a ≤ towerID 1) (W : ω ≤ δ) (D : δ < a) (RA : r < a)
    (s : State primaryBlock) (S : s.stack = .push .unit a) (X : s.x = cutGrid a δ + r) :
    (localCountableFix s).total =
      cutGrid a δ + (trackingPair [] (logend δ)).total + (trackingPair [] r).total :=
  repaired_mixed_cap_with_residual_total E AH W D RA
    (trackingPair_empty_total_lt_eps_of_le_BHO E AH) s S X

/-- Unconditional version of `DotWilkenBridgeMixedBranchWall.repaired_mixed_branch_wall`:
the `Prior` hypothesis is discharged via `trackingPair_empty_total_lt_eps_of_le_BHO`. -/
theorem repaired_mixed_branch_wall_uncond {δ i : O} (W : ω ≤ δ)
    (B : phaseB δ i < secOmegaSuccZero) (D : δ < phaseB δ i) (I : i < phaseB δ i) :
    let a := phaseB δ i
    (trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + cutGrid a δ +
      (trackingPair [] (logend δ)).total + (trackingPair [] (logend i)).total := by
  have E : IsEps (phaseB δ i) := DotWilkenBridgeMixedBranchArgument.phaseB_eps δ i
  have H : phaseB δ i < towerID 1 := B.trans (by
    rw [← HeightChainUpper.host]
    exact arithmetic_diagonal_below_native_host)
  exact repaired_mixed_branch_wall W B D I (trackingPair_empty_total_lt_eps_of_le_BHO E H.le)

/-! ### Section 3: Universal Below-`BHO` Small-Exponent Repaired Global Wall -/

/-- For every epsilon ordinal `a < towerID 1` whose normal `lambdaOp` grid exponent satisfies
`x + k < a` (where `lambdaOp stdΩ (baseΩ a) a = a * (x + k) + zetaDeg stdΩ a`), the repaired-Wilken
global wall has the unconditional exact closed form
`(trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + a * (x + k) +
  (trackingPair [] (logend (x + k))).total + (trackingPair [] (zetaDeg stdΩ a)).total`,
with exact `% a` remainder
`(trackingPair [] (logend (x + k))).total + (trackingPair [] (zetaDeg stdΩ a)).total < a`. -/
theorem below_BHO_small_exp_global_wall {a x : O} {k : ℕ}
    (haB : a < towerID 1) (E : IsEps a)
    (hLam : lambdaOp stdΩ (baseΩ a) a = a * (x + (k : O)) + zetaDeg stdΩ a)
    (hxk_pos : 0 < x + (k : O)) (hxk_lt : x + (k : O) < a) (hζ_lt : zetaDeg stdΩ a < a) :
    (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a) + a * (x + (k : O)) +
        (trackingPair [] (logend (x + (k : O)))).total +
        (trackingPair [] (zetaDeg stdΩ a)).total ∧
    (trackingPair [] a).total % a =
      (trackingPair [] (logend (x + (k : O)))).total +
        (trackingPair [] (zetaDeg stdΩ a)).total := by
  have haInf : a < infOp 1 := eps_first_sector_bho_inf haB.le
  obtain ⟨hNuW, hWallSplit, _⟩ := below_BHO_repaired_global_wall_split haB E
  let T := singletonScope a E haInf
  let l := lambdaOp stdΩ (baseΩ a) a
  have Cap : T.stack.cap = l := by
    rw [show T.stack.cap = lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a from rfl,
      primary_floor, baseΩ_one]
  have inside : l < infOp a := by
    simpa only [l, baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) haInf
  let s : State primaryBlock := ⟨T.stack, l, T.legal, Cap.ge, inside⟩
  have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
  change trackingPair [a] l = localCountableFix s at F
  have hLoc := repaired_singleton_grid_and_small_tail_uncond E haB.le
    (x + (k : O)) hxk_lt (zetaDeg stdΩ a) hζ_lt hxk_pos s rfl hLam
  have hWall : (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a) + a * (x + (k : O)) +
        (trackingPair [] (logend (x + (k : O)))).total +
        (trackingPair [] (zetaDeg stdΩ a)).total := by
    rw [hWallSplit, show lambdaOp stdΩ (baseΩ a) a = l from rfl, F, hLoc, hNuW]
    simp only [add_assoc]
  have hPrior := trackingPair_empty_total_lt_eps_of_le_BHO E haB.le
  have hLogLt : logend (x + (k : O)) < a := (logend_le_self _).trans_lt hxk_lt
  have hRemLt : (trackingPair [] (logend (x + (k : O)))).total +
      (trackingPair [] (zetaDeg stdΩ a)).total < a :=
    (principal_of_eps E) (hPrior _ hLogLt) (hPrior _ hζ_lt)
  have hMod : (trackingPair [] a).total % a =
      (trackingPair [] (logend (x + (k : O)))).total +
        (trackingPair [] (zetaDeg stdΩ a)).total := by
    rw [hWall, hNuW, add_assoc (a * muBase 1 a + a * (x + (k : O))), ← mul_add,
      Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hRemLt]
  exact ⟨hWall, hMod⟩

/-! ### Section 4: Unconditional General Transfinite Post-Diagonal Walls & Bridges -/

/-- Unconditional version of `WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_transfinite_grid_total`. -/
theorem repaired_post_transfinite_grid_total_uncond {a δ r : O}
    (E : IsEps a) (AH : a ≤ towerID 1) (hω : ω ≤ δ) (hδ : δ < a) (RA : r < a)
    (s : State primaryBlock) (S : s.stack = .push .unit a)
    (X : s.x = a * (diagonalExp a + δ) + r) :
    (localCountableFix s).total =
      a * (diagonalExp a + δ) +
        (trackingPair [] (logend δ)).total + (trackingPair [] r).total :=
  repaired_post_transfinite_grid_total E AH hω hδ RA
    (trackingPair_empty_total_lt_eps_of_le_BHO E AH) s S X

/-- **Unconditional** exact repaired-Wilken global wall and exact `% a` remainder at **every**
transfinite post-diagonal landmark `a = postTransfiniteLandmark δ = φ(ω + 1, δ, 0)`
(`ω ≤ δ < a < smallVeblenOrdinal`). Eliminates `Prior` from
`WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_transfinite_landmark_global_wall`. -/
theorem repaired_post_transfinite_landmark_global_wall_uncond {δ : O} (hω : ω ≤ δ)
    (hδ : δ < postTransfiniteLandmark δ) (hsvo : postTransfiniteLandmark δ < smallVeblenOrdinal) :
    let a := postTransfiniteLandmark δ
    (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a) + a * postMixedExp a δ + (trackingPair [] (logend δ)).total ∧
    (trackingPair [] a).total % a = (trackingPair [] (logend δ)).total := by
  intro a
  have E : IsEps a := postTransfiniteLandmark_eps δ
  have B : a < towerID 1 := by
    rw [towerID_eq_thetaSup]
    exact hsvo.trans
      (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
  have hPrior := trackingPair_empty_total_lt_eps_of_le_BHO E B.le
  have hWall := repaired_post_transfinite_landmark_global_wall hω hδ hsvo hPrior
  obtain ⟨hNuW, _, _⟩ := below_BHO_repaired_global_wall_split B E
  have hLogLt : logend δ < a := (logend_le_self δ).trans_lt hδ
  have hMod : (trackingPair [] a).total % a = (trackingPair [] (logend δ)).total := by
    rw [hWall, hNuW, ← mul_add, Ordinal.mul_add_mod_self,
      Ordinal.mod_eq_of_lt (hPrior _ hLogLt)]
  exact ⟨hWall, hMod⟩

/-- **Unconditional** full native/repaired-Wilken bridge at **every** transfinite successor
post-diagonal landmark `a = postTransfiniteLandmark δ = φ(ω + 1, δ, 0)`
(`ω ≤ δ < a < smallVeblenOrdinal`, `¬ IsSuccLimit δ`):
exact global wall `nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ`, exact divisibility
`(trackingPair [] a).total % a = 0`, and unconditional lower bound `(trackingPair [] a).total ≤ lhVal a`. -/
theorem post_transfinite_succ_native_repaired_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    {δ : O} (hω : ω ≤ δ) (hNotLim : ¬ IsSuccLimit δ)
    (hδ : δ < postTransfiniteLandmark δ) (hsvo : postTransfiniteLandmark δ < smallVeblenOrdinal) :
    let a := postTransfiniteLandmark δ
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = postMixedIndex a δ ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ j ≤ muBase 1 a, nuVal R a j = fixedOps.nu [a] j) ∧
    (trackingPair [] a).total = nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ ∧
    (trackingPair [] a).total % a = 0 ∧
    (trackingPair [] a).total ≤ lhVal a ∧
    (muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a) ∧
    (muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a) ∧
    (muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a) ∧
    (muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a) := by
  intro a
  have E : IsEps a := postTransfiniteLandmark_eps δ
  have B : a < towerID 1 := by
    rw [towerID_eq_thetaSup]
    exact hsvo.trans
      (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
  obtain ⟨hK, hKW, hMU, hMuLe, hMuLt, hNu, hDivIff, hAddIff, hStrictIff, hStrictLt⟩ :=
    post_transfinite_native_repaired_bridge hR hω hδ hsvo
  have hZeta : zetaDeg stdΩ a = 0 :=
    (repaired_post_transfinite_landmark_lambda hω hδ hsvo).2.2.1
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨t, rfl⟩ | hL
  · exact (omega0_pos.not_ge hω).elim
  · have hNotLimMu : ¬ IsSuccLimit (logend (muBase 1 a)) := by
      have hlog : logend (muBase 1 a) = postMixedExp a (Order.succ t) := by
        rw [hMU, postMixedIndex]
        apply (isNormal_opow one_lt_omega0).strictMono.injective
        exact opow_logend_of_principal (isPrincipal_add_omega0_opow _)
          (opow_ne_zero _ omega0_pos.ne')
      rw [hlog, postMixedExp, cutExp, Order.succ_eq_add_one, ← add_assoc, ← add_assoc]
      exact Order.not_isSuccLimit_succ _
    obtain ⟨hMod, hWallLe⟩ := all_eps_below_BHO_succ_zero_zeta_wall_le hR B E hZeta hNotLimMu
    have hLog0 : logend (Order.succ t) = 0 := by
      rw [Order.succ_eq_add_one]
      exact finite_logend_add_one t
    have hWall : (trackingPair [] a).total =
        nuVal R a (postMixedIndex a (Order.succ t)) + a * postMixedExp a (Order.succ t) := by
      have hW := (repaired_post_transfinite_landmark_global_wall_uncond hω hδ hsvo).1
      rw [hW, hLog0, empty_tracking_zero_total, add_zero, ← hNu (muBase 1 a) le_rfl, hMU]
    exact ⟨hK, hKW, hMU, hMuLe, hMuLt, hNu, hWall, hMod, hWallLe,
      hDivIff, hAddIff, hStrictIff, hStrictLt⟩
  · exact (hNotLim hL).elim

/-- **Unconditional** full native/repaired-Wilken bridge at **every** `ω`-cofinal transfinite
limit post-diagonal landmark `a = postTransfiniteLandmark δ = φ(ω + 1, δ, 0)`
(`IsSuccLimit δ`, `logend δ = 1`, `δ < a < smallVeblenOrdinal`, e.g., `δ = ω`, `ω * 2`,
`ω ^ 2 + ω`, `ε₀ + ω`, ...):
exact global wall `nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ + 1`, exact remainder
`(trackingPair [] a).total % a = 1`, and unconditional lower bound `(trackingPair [] a).total ≤ lhVal a`. -/
theorem post_transfinite_cofinal_omega_native_repaired_bridge
    {R : Rows} (hR : presents (· ≤ 2) false R)
    {δ : O} (hLim : IsSuccLimit δ) (hLog1 : logend δ = 1)
    (hδ : δ < postTransfiniteLandmark δ) (hsvo : postTransfiniteLandmark δ < smallVeblenOrdinal) :
    let a := postTransfiniteLandmark δ
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = postMixedIndex a δ ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ j ≤ muBase 1 a, nuVal R a j = fixedOps.nu [a] j) ∧
    (trackingPair [] a).total = nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ + 1 ∧
    (trackingPair [] a).total % a = 1 ∧
    (trackingPair [] a).total ≤ lhVal a ∧
    (muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a) ∧
    (muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a) ∧
    (muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a) ∧
    (muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a) := by
  intro a
  have hω : ω ≤ δ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
    cases n with
    | zero => exact hLim.ne_bot rfl
    | succ m => simp at hLim
  have E : IsEps a := postTransfiniteLandmark_eps δ
  have B : a < towerID 1 := by
    rw [towerID_eq_thetaSup]
    exact hsvo.trans
      (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
  obtain ⟨hK, hKW, hMU, hMuLe, hMuLt, hNu, hDivIff, hAddIff, hStrictIff, hStrictLt⟩ :=
    post_transfinite_native_repaired_bridge hR hω hδ hsvo
  obtain ⟨hWallRaw, hModRaw⟩ :=
    repaired_post_transfinite_landmark_global_wall_uncond hω hδ hsvo
  have hWall : (trackingPair [] a).total =
      nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ + 1 := by
    rw [hWallRaw, hLog1, trackingPair_empty_one_total, ← hNu (muBase 1 a) le_rfl, hMU]
  have hMod : (trackingPair [] a).total % a = 1 := by
    rw [hModRaw, hLog1, trackingPair_empty_one_total]
  have hWallLe : (trackingPair [] a).total ≤ lhVal a := by
    rcases hMuLe.lt_or_eq with hLt | hEq
    · exact le_self_add.trans (hStrictIff.1 hLt)
    · have AA : a < A :=
        (HeightChainUpper.host.symm ▸ B).trans (nativeChainIndex_lt_A 1)
      obtain ⟨a1, ai⟩ := DotAnswerCoreWall.admissible_epsilon E
      have L0 : IsSuccLimit (postMixedExp a δ) :=
        isSuccLimit_add (a * ω) (isSuccLimit_add a hLim)
      have hQ : (ω : O) ^ postMixedExp a δ = muVal R a := hMU.symm.trans hEq
      obtain ⟨w, W0, Lo, _⟩ := terminal_limit_root_wall hR AA E L0 hQ
      obtain ⟨β, hβ, _, _, _, G, _⟩ := raw_post_transfinite_limit_grid E hδ hLim
      have hβ1 : β = 1 := hβ.trans hLog1
      change w = relativeWallIndex a (cutGrid a (a + δ)) at W0
      rw [W0, G, hβ1] at Lo
      have hLiftLe : liftChart R a (nuVal R a (muVal R a))
          (a * postMixedExp a δ + 1) ≤ lhVal a := by
        apply (chart_adjunction hR AA E
          (nuVal_mem_nuSet hR a1 AA ai (le_refl (muVal R a))).1.2).2
        change a * postMixedExp a δ + 1 ≤
          lowerChart R a (nuVal R a ((ω : O) ^ postMixedExp a δ)) (lhVal a) at Lo
        rwa [hQ] at Lo
      have hLiftEq : liftChart R a (nuVal R a (muVal R a))
          (a * postMixedExp a δ + 1) =
          nuVal R a (muVal R a) + a * postMixedExp a δ + 1 := by
        rw [lift_mul_add a1, kappaVal_one hR, hK, hKW]
      rw [hWall, ← hMU, hEq]
      exact hLiftEq ▸ hLiftLe
  exact ⟨hK, hKW, hMU, hMuLe, hMuLt, hNu, hWall, hMod, hWallLe,
    hDivIff, hAddIff, hStrictIff, hStrictLt⟩

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def cOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def cTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def cOmega : ONote := ONote.oadd cOne 1 ONote.zero
private def cOmega2 : ONote := ONote.oadd cTwo 1 ONote.zero
private def cOmega2PlusOmega : ONote := ONote.oadd cTwo 1 cOmega
private def cOmega2PlusOmegaPlus1 : ONote :=
  ONote.oadd cTwo 1 (ONote.oadd cOne 1 cOne)

private def cPowOmega2 : ONote := ONote.oadd cOmega2 1 ONote.zero
private def cPowOmega2End : ONote :=
  ONote.oadd cOmega2 1 (ONote.oadd cTwo 1 (ONote.oadd ONote.zero 2 ONote.zero))

private def cPowOmega2PlusOmega : ONote := ONote.oadd cOmega2PlusOmega 1 ONote.zero
private def cPowOmega2PlusOmegaEnd : ONote :=
  ONote.oadd cOmega2PlusOmega 1 (ONote.oadd cTwo 1 (ONote.oadd cOne 1 cOne))

private def cPowOmega2PlusOmegaPlus1 : ONote := ONote.oadd cOmega2PlusOmegaPlus1 1 ONote.zero
private def cPowOmega2PlusOmegaPlus1End : ONote :=
  ONote.oadd cOmega2PlusOmegaPlus1 1 (ONote.oadd cTwo 1 (ONote.oadd cOne 1 cTwo))

/-- `< ε₀` kernel check (`ω^2` limit exponent, `logend (ω^2) = 2`):
`endpoint (ω^(ω^2)) = ω^(ω^2) + ω^2 + 2`. -/
theorem r1_check_omega2_limit :
    endpoint cPowOmega2 = cPowOmega2End ∧
      intervalCheck ⟨cPowOmega2, by decide⟩ ⟨cPowOmega2End, by decide⟩ = true := by decide

/-- `< ε₀` kernel check (`ω^2 + ω` `ω`-cofinal limit exponent, `logend = 1`):
`endpoint (ω^(ω^2 + ω)) = ω^(ω^2 + ω) + ω^2 + ω + 1`. -/
theorem r1_check_omega2_plus_omega :
    endpoint cPowOmega2PlusOmega = cPowOmega2PlusOmegaEnd ∧
      intervalCheck ⟨cPowOmega2PlusOmega, by decide⟩ ⟨cPowOmega2PlusOmegaEnd, by decide⟩ = true := by
  decide

/-- `< ε₀` kernel check (`ω^2 + ω + 1` successor exponent):
`endpoint (ω^(ω^2 + ω + 1)) = ω^(ω^2 + ω + 1) + ω^2 + ω + 2`. -/
theorem r1_check_omega2_plus_omega_succ :
    endpoint cPowOmega2PlusOmegaPlus1 = cPowOmega2PlusOmegaPlus1End ∧
      intervalCheck ⟨cPowOmega2PlusOmegaPlus1, by decide⟩
        ⟨cPowOmega2PlusOmegaPlus1End, by decide⟩ = true := by decide

end R1CalculatorChecks

#print axioms trackingPair_empty_one_total
#print axioms trackingPair_empty_total_lt_eps_of_le_BHO
#print axioms trackingPair_empty_total_lt_BHO
#print axioms repaired_singleton_grid_and_small_tail_uncond
#print axioms repaired_mixed_cap_with_residual_total_uncond
#print axioms repaired_mixed_branch_wall_uncond
#print axioms below_BHO_small_exp_global_wall
#print axioms repaired_post_transfinite_grid_total_uncond
#print axioms repaired_post_transfinite_landmark_global_wall_uncond
#print axioms post_transfinite_succ_native_repaired_bridge
#print axioms post_transfinite_cofinal_omega_native_repaired_bridge
#print axioms r1_check_omega2_limit
#print axioms r1_check_omega2_plus_omega
#print axioms r1_check_omega2_plus_omega_succ

end
end LogicUnity.CrossRepo.WilkenBridgeBelowBHOPriorElimination
