import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakLow
import LogicUnity.CrossRepo.WilkenLocationLow

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenOrdinaryWeak
open WilkenLocation DotWilkenLimitDiagonal DotWilkenLimitDiagonalAgreement DotWilkenFinitePlanesRanges DotWilkenFinitePlanesMu DotWilkenFinitePlanesComplete
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomClassification
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeWeakCycleRoomOrder DotWilkenBridgeTransfiniteWeakOrder
open DotWilkenBridgeHighStarts
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeLimitWeakSolved
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartComparison
open DotWilkenBridgeUniformRestartReduction
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeWeakDiagonalConsequences
open DotWilkenBridgeMixedBranchArgument DotWilkenBridgeMixedBranchMu DotWilkenBridgeMixedBranchWall
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapExact DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomReduction DotWilkenBridgeMixedRoomOrder
open DotWilkenBridgeTransfiniteStrictWall DotWilkenBridgeNextCycleFull
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeFiniteBranchWallsTracking
open DotWilkenBridgeOrdinaryWallLogEnd
open DotWilkenBridgeSecondTowerTheta (Ω)
open HeightThetaSvo hiding O
open Wilken2021W22Witness
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead
open WilkenBridgeBelowBHOPriorElimination
open private omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomRank DotWilkenBridgeMixedRoomWall
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
noncomputable section
set_option maxHeartbeats 5500000

theorem weak_order_to_limit {R : Rows} (hR : presents (·≤2) false R) :
    ∀ b≤limitVertex,WeakCycle R b↔b∈Set.range G := by
  have D : Diagonal R limitVertex :=
    ⟨limitVertex_lt.le,limitVertex_eps,
      ((isNormal_opow (one_lt_of_eps limitVertex_eps)).monotone
        ((add_le_add_iff_left _).2 one_lt_omega0.le)).trans (limitVertex_lower hR)⟩
  exact weak_order_of_continue hR limitVertex_lt (diagonal_weak D) (continue_to_limit hR)

theorem low_coordinates {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<limitVertex) (W : WeakCycle R a) (nD : ¬Diagonal R a) :
    ∃ δ<a,∃ i<a,phaseB δ i=a ∧ muVal R a=mixedIndex a δ := by
  obtain ⟨AH,E,Q⟩ := W
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have N : muVal R a<a^(ω+1) := lt_of_not_ge
    (fun H=>nD ⟨AH,E,H⟩)
  obtain ⟨u,_,MU⟩ := muVal_exists_opow hR AA E
  have OP : (ω:O)^(a*ω+a)=a^(ω+1) := by
    rw [←mul_add_one,opow_mul,show (ω:O)^a=a from E]
  have U : a*ω≤u := (isNormal_opow one_lt_omega0).strictMono.le_iff_le.1
    ((idx_power E).trans_le (Q.trans_eq MU))
  have V : u<a*ω+a := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1
    (MU.symm.trans_lt (N.trans_eq OP.symm))
  obtain ⟨δ,Eq⟩ := exists_add_of_le U
  have D : δ<a := (add_lt_add_iff_left _).1 (Eq.symm.trans_lt V)
  have L : muVal R a=mixedIndex a δ := MU.trans (congrArg ((ω:O)^·) Eq)
  have Host : MixedHost R δ a := ⟨D,AH,E,L.ge⟩
  have H := mixed_iff_above_coefficient hR limitVertex_lt.le (weak_order_to_limit hR)
  obtain ⟨_,i,I⟩ := (H δ _ B.le).1 Host
  have F : i<a := ((phaseB_normal δ).strictMono.le_apply.trans_eq I).lt_of_ne fun J=>by
    have Fix : veblenWith G δ a=a := J ▸ I
    have X := (H (δ+1) _ B.le).2
      ⟨(NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D,
        (mixed_veblen_range_succ_iff_fixed δ a).2 Fix⟩
    exact L.not_gt ((mixed_next_iff_strict hR AH E).1 X.2.2.2)
  exact ⟨δ,D,i,F,I,L⟩

theorem weak_grid {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<limitVertex) (W : WeakCycle R a) : GridAgreement R a := by
  by_cases D : Diagonal R a
  · exact (diagonal_grid_agreement_below_limit hR B D).1
  obtain ⟨δ,d,i,I,rfl,L⟩ := low_coordinates hR B W D
  exact grid_of_cap hR (B.trans limitVertex_lt) W.2.1 (L.trans (low_mu_lambda d B I).1.symm)

theorem skip_end (δ j : O) : logend (skip δ+j)=logend j := by
  rcases eq_zero_or_pos j with rfl|h
  · rw [add_zero]
    unfold skip
    split
    · rfl
    · simpa only [zero_add,Nat.cast_zero,Nat.cast_one,nat_log] using
        (nat_log 1).trans (nat_log 0).symm
  exact logend_add_tail h

theorem mixed_wall_position {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (W : ω≤δ) (D : δ<phaseB δ i) (B : phaseB δ i<limitVertex)
    (M : muVal R (phaseB δ i)=mixedIndex (phaseB δ i) δ) :
    let a := phaseB δ i
    lhVal a=mixedGrid R a δ+lhVal (logend δ+logend i) := by
  have S : skip δ≤ i := by
    unfold skip
    split
    · exact zero_le
    · next q => exact one_le_iff_pos.2 (pos_of_ne_zero (fun hi=>q (hi ▸ D)))
  obtain ⟨k,rfl⟩ := exists_add_of_le S
  let f := aboveBranch δ
  let e := prefixIso f (above_strict δ) (MixedHost R δ)
    (fun b A=>(mixed_iff_above_coefficient hR limitVertex_lt.le (weak_order_to_limit hR)
      δ b (A.trans B.le)).trans (above_range δ b).symm)
  let j : Set.Iio (k+1) := ⟨k,lt_add_one k⟩
  have Wall := exact_mixed_terminal_wall_in_native_host_order hR W e.symm (e j) M
  rw [e.symm_apply_apply] at Wall
  dsimp only
  rw [skip_end]
  exact Wall

#print axioms low_coordinates
#print axioms weak_grid
#print axioms skip_end
#print axioms mixed_wall_position
end
end LogicUnity.CrossRepo.DotWilkenOrdinaryWeak
