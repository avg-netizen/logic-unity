import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakLowFinite
import LogicUnity.CrossRepo.WilkenLocationLowFinite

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

theorem low_positive_wall {δ i : O} (D : δ<phaseB δ i) (B : phaseB δ i<limitVertex)
    (I : i<phaseB δ i) (P : 0<δ) :
    let a := phaseB δ i
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+
      (a*(if δ<ω then cutExp a δ+1 else cutExp a δ)+
        (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total) := by
  intro a
  have E := phaseB_eps δ i
  have H : a<towerID 1 := (B.trans limitVertex_lt).trans_eq HeightChainUpper.host
  obtain ⟨M,Lam⟩ := low_mu_lambda D B I
  have L : 1<muBase 1 a := by
    rw [M,mixedIndex,cutExp]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_of_pos_right _ P).bot_lt.ne'⟩
  apply wall_of_local E H L
  intro s S X
  have RA := (logend_le_self i).trans_lt I
  rw [Lam] at X
  split
  · next h =>
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
    cases n with
    | zero => simp at P
    | succ n =>
      rw [nat_log,show (trackingPair [] 0).total=0 from zero_wall.symm.trans lhVal_zero,add_zero]
      exact finite_cap_with_residual_total E H.le RA s S X
  · next h =>
    exact repaired_mixed_cap_with_residual_total_uncond E H.le (le_of_not_gt h) D RA s S X

theorem low_positive_native {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (D : δ<phaseB δ i) (B : phaseB δ i<limitVertex)
    (I : i<phaseB δ i) (P : 0<δ) (M : muVal R (phaseB δ i)=mixedIndex (phaseB δ i) δ) :
    let a := phaseB δ i
    lhVal a=nuVal R a (muVal R a)+
      (a*(if δ<ω then cutExp a δ+1 else cutExp a δ)+lhVal (logend δ)+lhVal (logend i)) := by
  dsimp only
  split
  · next h =>
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
    cases n with
    | zero => simp at P
    | succ n =>
      obtain ⟨N,_,W⟩ := exact_positive_native_wall_through_lower_section hR (n:=n) (i:=i) B I
      change muVal R (phaseB _ i)=_ at N
      rw [nat_log,lhVal_zero,add_zero,N]
      rw [two_logend_definitions_agree] at W
      simpa only [branch,phaseB,phaseCrest,phaseSpan,phaseExp,cutExp,Nat.cast_succ,add_assoc] using W
  · next h =>
    have A0 := B.trans (limitVertex_lt.trans (nativeChainIndex_lt_A 1))
    have Y := lhVal_add ((logend_le_self δ).trans_lt (D.trans A0))
      ((logend_le_self i).trans_lt (I.trans A0))
    rw [mixed_wall_position hR (le_of_not_gt h) D B M,M,mixedGrid,cutGrid,Y,add_assoc,add_assoc]

theorem low_positive_iff {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (D : δ<phaseB δ i) (B : phaseB δ i<limitVertex)
    (I : i<phaseB δ i) (P : 0<δ) (M : muVal R (phaseB δ i)=mixedIndex (phaseB δ i) δ) :
    Agreement R (phaseB δ i) ↔
      lhVal (logend δ)+lhVal (logend i)=
        (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total := by
  have G := grid_of_cap hR (B.trans limitVertex_lt) (phaseB_eps _ _)
    (M.trans (low_mu_lambda D B I).1.symm)
  rw [wall_iff_grid G,ExactWall,low_positive_native hR D B I P M,low_positive_wall D B I P,
    ←G.2.1,←G.2.2 _ le_rfl,add_right_inj,add_assoc,add_assoc,add_right_inj]

#print axioms low_positive_wall
#print axioms low_positive_native
#print axioms low_positive_iff
end
end LogicUnity.CrossRepo.DotWilkenOrdinaryWeak
