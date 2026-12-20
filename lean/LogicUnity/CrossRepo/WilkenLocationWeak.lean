import LogicUnity.CrossRepo.WilkenLocationLowWall

/-!
# Every weak carrier before the second diagonal reduces to two strictly smaller wall values
-/

namespace LogicUnity.CrossRepo.WilkenLocation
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

def TwoTest (δ i : O) : Prop :=
  lhVal (logend δ)+lhVal (logend i)=
    (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total

theorem weak_reduction {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<second) (W : WeakCycle R a) :
    ∃ δ<a,∃ i<a,(phaseB δ i=a ∨ postBranch δ i=a) ∧ (Agreement R a ↔ TwoTest δ i) := by
  by_cases D : Diagonal R a
  · obtain ⟨δ,d,i,I,rfl⟩ := post_coordinates hR B D
    exact ⟨δ,d,i,I,.inr rfl,interior_agreement_iff hR B I⟩
  obtain ⟨δ,d,i,I,rfl,M⟩ := low_coordinates hR B W D
  refine ⟨δ,d,i,I,.inl rfl,?_⟩
  rcases eq_zero_or_pos δ with rfl|P
  · rw [wall_iff_grid (weak_grid hR B W)]
    have Z : phaseB 0 i=G i := by simp [phaseB,veblenWith_zero]
    rw [Z] at B I ⊢
    obtain ⟨_,_,_,_,Q⟩ := ordinary_branch_comparison_through_lower_section hR B I
    have L : logend 0=0 := by simp [logend]
    have T : (trackingPair [] 0).total=0 := zero_wall.symm.trans lhVal_zero
    rw [TwoTest,L,lhVal_zero,T,zero_add,zero_add]
    exact Q
  exact low_positive_iff hR d B I P M

theorem weak_agreement {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<second) (W : WeakCycle R a)
    (earlier : ∀ b<a,ExactWall b) : Agreement R a := by
  obtain ⟨δ,d,i,I,_,Q⟩ := weak_reduction hR B W
  exact Q.2 (congrArg₂ (·+·) (earlier _ ((logend_le_self _).trans_lt d))
    (earlier _ ((logend_le_self _).trans_lt I)))

theorem all_walls_iff_nonweak {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (B : b≤second) :
    (∀ a<b,ExactWall a) ↔ ∀ a<b,¬WeakCycle R a→ExactWall a := by
  refine ⟨fun H a l _=>H a l,?_⟩
  intro H a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    intro L
    by_cases W : WeakCycle R a
    · exact (weak_agreement hR (L.trans_le B) W (fun x e=>ih x e (e.trans L))).2.2.2
    exact H a L W

theorem all_weak_iff_nonweak {R : Rows} (hR : presents (·≤2) false R) :
    (∀ a<second,WeakCycle R a→Agreement R a) ↔ ∀ a<second,¬WeakCycle R a→ExactWall a := by
  rw [←all_walls_iff_nonweak hR le_rfl]
  exact ⟨fun H=>(all_diagonals_iff hR).1 (fun a B D=>H a B (diagonal_weak D)),
    fun H a B W=>(wall_iff_grid (weak_grid hR B W)).2 (H _ B)⟩

#print axioms TwoTest
#print axioms weak_reduction
#print axioms weak_agreement
#print axioms all_walls_iff_nonweak
#print axioms all_weak_iff_nonweak
end
end LogicUnity.CrossRepo.WilkenLocation
