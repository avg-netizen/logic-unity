import LogicUnity.CrossRepo.DotWilkenBinaryPhaseGrid
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Binary phase geometry: the outer term is zero. -/

namespace LogicUnity.CrossRepo.DotWilkenBinaryPhasePrefix
open DotWilkenBinaryPhaseGrid DotWilkenBridgeWideTailGeometry
open DotWilkenCompositeCoefficientSupport
open DotWilkenBridgeMarkedNativeCut (native_marked_carry_at_restart)
open DotWilkenBridgePacketDescent (no_proper_three_chain_below_native_first_host)
open DotWilkenBridgePolyPhase hiding phase
open DotWilkenBridgePolyRooms hiding crest Room
open DotWilkenBridgeCarryNormalForm DotWilkenBridgeDisjointPacketExact
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgePolyPhase (phase)
open RnKappaIndex RelativeKappaWallRecurrence
open DotWilkenBridgePolyDerivative
open DotWilkenBridgeFiniteGuardReflection
open DotWilkenAckermannFirstLocation DotWilkenAckermannEndpointRepaired
open DotWilkenTernaryTerminalComplete DotWilkenAckermannFirstComplete
open DotWilkenOrdinaryWeak (lowBlock)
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
open Wilken2021W22Witness hiding A
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead
open WilkenBridgeBelowBHOPriorElimination
open private omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
noncomputable section
set_option maxHeartbeats 5500000

open DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomRank DotWilkenBridgeMixedRoomWall
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)


open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open private first_coeff_mul_add_base from LogicUnity.CrossRepo.DotWilkenHeightCyclePower

open DotAnswerCoreWall (A rel1 admissible_epsilon native_kappa_gt_one)
open DotWilkenBridgeHigherPhaseBar (width_of_folded_power)
open DotWilkenThirdDiagonalRoom (modeExp_pos)
open DotWilkenHeight (relative_cycle_wall_mul_nat relative_grid_restart_lh relative_cell_classifier)


def BinPrefix (R : Rows) (n : ℕ) (x j t : O) : Prop :=
  x<j ∧ j≤t ∧ R 2 x j ∧ R 1 x t

theorem bin_prefix_bounds {R : Rows} {n : ℕ} {x j t : O} (P : BinPrefix R n x j t) :
    x<j ∧ j≤t ∧ R 2 x j ∧ R 1 x t := P

theorem bin_prefix_support {R : Rows} {n : ℕ} {x j t : O} (P : BinPrefix R n x j t) :
    ∃ U : Finset O,x∈U ∧ j∈U ∧ t∈U ∧ (∀ p∈U,x≤p ∧ p≤t) ∧
      ∀ f : O→O,IsCovering R U f → BinPrefix R n (f x) (f j) (f t) := by
  let U := ({x,j,t} : Finset O)
  have X : x∈U := by simp [U]
  have J : j∈U := by simp [U]
  have T : t∈U := by simp [U]
  refine ⟨U,X,J,T,?_,?_⟩
  · intro p H
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at H
    rcases H with rfl|rfl|rfl
    · exact ⟨le_rfl,P.1.le.trans P.2.1⟩
    · exact ⟨P.1.le,P.2.1⟩
    · exact ⟨P.1.le.trans P.2.1,le_rfl⟩
  · intro f F
    exact ⟨F.1 _ X _ J P.1,cover_mono_le F J T P.2.1,F.2.2 _ X _ J P.2.2.1,F.2.1 _ X _ T P.2.2.2⟩

theorem bin_prefix_actual {R : Rows} (hR : presents (·≤2) false R)
    {a δ r : O} {n : ℕ} (H : BinHost n R δ a) (Room : BinRoom n R a δ r) :
    let ξ := binMode n a δ
    let v := nuVal R a ξ
    BinPrefix R n v (v+a) (binCrest n R a δ+r) := by
  obtain ⟨D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a (binMode n a δ)
  have V : a ∣ v := K ▸ (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have J : v+a≤binCrest n R a δ+r := by
    change v+a≤v+a*modeExp δ+r
    have H : a*1≤a*modeExp δ := mul_le_mul_right (one_le_iff_pos.2 (modeExp_pos δ)) a
    rw [mul_one] at H
    exact ((add_le_add_iff_left _).2 H).trans le_self_add
  have B := bin_grid_room_bar hR AH E D Q Room (le_self_add : v≤v+a) J
  have T := bin_grid_room_bar hR AH E D Q Room (le_self_add.trans le_self_add) le_rfl
  exact ⟨lt_add_of_pos_right _ a1.pos,J,(rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
    ⟨B,by rw [K]; exact dvd_add V (dvd_refl a)⟩,bar_rowone hR a1 AA ai Q T⟩

theorem bin_base_mu {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) (n : ℕ) : binMode n a 0≤muVal R a := by
  obtain ⟨u,U,M⟩ := muVal_exists_opow hR AA E
  have H := (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 U)
  simpa only [binMode,binGridExp,modeExp,if_pos omega0_pos,zero_add,←M] using H

theorem bin_prefix_read {R : Rows} (hR : presents (·≤2) false R)
    {a ξ j t : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ξ≤muVal R a)
    {n : ℕ} (P : BinPrefix R n (nuVal R a ξ) j t) :
    binMode n a 0≤muVal R a ∧ nuVal R a ξ+a≤j := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have B := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 P.2.2.1
  obtain ⟨k,H⟩ := DotAnswerCoreWall.on_grid (native_kappa_gt_one hR AA E).pos
    (nuVal_mem_nuSet hR a1 AA ai Q).2.1 B.2 (in_bar_lower B.1)
  rw [K] at H
  have KP : 0<k := by
    apply pos_iff_ne_zero.2
    intro L
    rw [L,mul_zero,add_zero] at H
    exact P.1.ne' H
  refine ⟨bin_base_mu hR AA E n,?_⟩
  rw [H]
  have U : a*1≤a*k := mul_le_mul_right (one_le_iff_pos.2 KP) a
  rw [mul_one] at U
  exact (add_le_add_iff_left _).2 U

#print axioms bin_prefix_read
#print axioms bin_prefix_actual
end
end LogicUnity.CrossRepo.DotWilkenBinaryPhasePrefix
