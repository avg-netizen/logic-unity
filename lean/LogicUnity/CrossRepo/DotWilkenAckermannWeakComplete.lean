import LogicUnity.CrossRepo.DotWilkenAckermannWeak
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakLowWall

/-!
# Every weak carrier before the second diagonal reduces to two strictly smaller wall values
-/

namespace LogicUnity.CrossRepo.DotWilkenAckermannWeakComplete
open DotWilkenAckermannWeak DotWilkenAckermannEndpointRepaired DotWilkenAckermannFirstLocation
open DotWilkenTernaryTerminalComplete
open DotWilkenLimitDiagonal DotWilkenLimitDiagonalAgreement DotWilkenFinitePlanesRanges DotWilkenFinitePlanesMu DotWilkenFinitePlanesComplete
open WilkenLocation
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

open RnKappaRecursion (lhVal_zero)
/-- Every weak epsilon before the limit has exact κ, μ, and all admitted ν. -/
theorem all_weak_grid_to_ackermann {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a≤ackVertex) (W : WeakCycle R a) : GridAgreement R a := by
  rcases B.eq_or_lt with rfl|L
  · exact grid_of_cap hR ackVertex_lt ackVertex_eps
      ((DotWilkenAckermannEndpointExact.ack_native_exact hR).1.trans ack_arith_cap.symm)
  · exact DotWilkenAckermannWeak.weak_grid hR L W

theorem ordinary_weak_wall_reduction {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<ackVertex) (W : WeakCycle R a) (D : ¬Diagonal R a) :
    ∃ δ<a,∃ i<a,phaseB δ i=a ∧ (Agreement R a ↔ TwoTest δ i) := by
  obtain ⟨δ,d,i,I,Eq,M⟩ := DotWilkenAckermannWeak.low_coordinates hR B W D
  refine ⟨δ,d,i,I,Eq,?_⟩
  rw [←Eq] at d I B M W ⊢
  rcases eq_zero_or_pos δ with rfl|P
  · rw [wall_iff_grid (DotWilkenAckermannWeak.weak_grid hR B W)]
    have Z : phaseB 0 i=G i := by simp [phaseB,veblenWith_zero]
    rw [Z] at B I ⊢
    obtain ⟨_,_,_,_,Q⟩ :=
      DotWilkenAckermannWeak.ordinary_branch_comparison_through_lower_section hR B I
    have L : logend 0=0 := by simp [logend]
    have T : (trackingPair [] 0).total=0 := zero_wall.symm.trans lhVal_zero
    rw [TwoTest,L,lhVal_zero,T,zero_add,zero_add]
    exact Q
  exact DotWilkenAckermannWeak.low_positive_iff hR d B I P M

theorem all_weak_agreement_of_earlier {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a≤ackVertex) (W : WeakCycle R a) (Earlier : ∀ b<a,ExactWall b) :
    Agreement R a := by
  rcases B.eq_or_lt with rfl|L
  · exact ack_endpoint_agreement hR
  by_cases D : Diagonal R a
  · exact diagonal_ternary_agreement_of_earlier_walls hR L D Earlier
  obtain ⟨δ,d,i,I,_,Q⟩ := ordinary_weak_wall_reduction hR L W D
  exact Q.2 (congrArg₂ (·+·) (Earlier _ ((logend_le_self _).trans_lt d))
    (Earlier _ ((logend_le_self _).trans_lt I)))

/-- The first discrepancy through the closed limit, if one exists,
is necessarily nonweak. This does not assume anything about its location. -/
theorem through_ackermann_iff_nonweak {R : Rows} (hR : presents (·≤2) false R) :
    (∀ a≤ackVertex,ExactWall a) ↔
      ∀ a<ackVertex,¬WeakCycle R a→ExactWall a := by
  refine ⟨fun F a B _=>F a B.le,?_⟩
  intro F a
  induction a using Ordinal.lt_wf.induction with
  | h a IH =>
    intro B
    rcases B.eq_or_lt with rfl|L
    · exact (ack_endpoint_agreement hR).2.2.2
    by_cases W : WeakCycle R a
    · exact (all_weak_agreement_of_earlier hR L.le W
        (fun b BA=>IH b BA (BA.trans L).le)).2.2.2
    · exact F a L W


#print axioms all_weak_grid_to_ackermann
#print axioms all_weak_agreement_of_earlier
#print axioms through_ackermann_iff_nonweak
end
end LogicUnity.CrossRepo.DotWilkenAckermannWeakComplete
