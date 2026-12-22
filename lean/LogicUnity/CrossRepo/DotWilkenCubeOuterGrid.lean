import LogicUnity.CrossRepo.DotWilkenCubeOuterBound
import LogicUnity.CrossRepo.DotWilkenLimitInnerGrid
import LogicUnity.CrossRepo.DotWilkenLimitInnerBadge
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterGrid
open DotWilkenLimitInnerGrid DotWilkenLimitInnerBadge
open DotWilkenLimitInnerOuter DotWilkenCompositeCoefficientStep
open DotWilkenLimitInnerCell DotWilkenCompositeCoefficientRealize
open DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom DotWilkenArbitraryBandClimb DotWilkenArbitraryBandClosed DotWilkenCompositeCoefficientCell
open DotWilkenCompositeCoefficientWord
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenMovingCoefficientDetector
open DotWilkenMovingCoefficientRead DotWilkenLimitDiagonalDetector
open DotWilkenMovingCoefficientCaps
open DotWilkenMovingCoefficientTail
open DotWilkenMovingCoefficientRaw
open DotWilkenBridgeRankedCapWidth
open DotWilkenLimitDiagonalRaw
open DotWilkenLimitDiagonal
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000


open WilkenBridgePostDiagonalTransfiniteWalls
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RnCarlson2016Part1Sec2
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open RnKappaIndex (laws)




open DotWilkenCubeOuterRaw DotWilkenCubeOuterRoom DotWilkenCubeOuterCaps DotWilkenCubeOuterBound
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ)
open private one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
theorem outerInnerBase_strict (a c : O) : StrictMono (outerInnerBase a c) := by
  intro x y L
  have E (r : O) : outerInnerBase a c r=outerExp a c+(if 0<logend c then modeExp r else r) := by
    rw [outerInnerBase,add_assoc,outerPadding]
    by_cases P : 0<logend c
    · rw [if_pos P]
      by_cases Q : r<ω
      · rw [if_pos ⟨P,Q⟩,modeExp,if_pos Q]
      · rw [if_neg (fun X=>Q X.2),modeExp,if_neg Q,add_zero]
    · rw [if_neg P,if_neg (fun Q=>P Q.1),add_zero]
  rw [E,E]
  apply (add_lt_add_iff_left _).2
  split
  · rw [←one_add_eq_modeExp,←one_add_eq_modeExp]
    exact (add_lt_add_iff_left _).2 L
  · exact L

theorem q_inner_grid_read {R : Rows} (hR : presents (·≤2) false R)
    {a c δ ξ p j : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (CP : 0<c)
    (CA : c<a) (D : δ<a)
    (Low : (ω:O)^outerExp a c≤muVal R a) (Small : muVal R a≤qArbMode c a δ)
    (Q : ξ≤muVal R a) (B : p∈blockJBar R a ξ)
    (Grid : p=nuVal R a ξ+kappaVal R a*j) :
    j≤qArbGridExp c a δ ∧ (j=qArbGridExp c a δ→ ξ=muVal R a ∧ muVal R a=qArbMode c a δ) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨u,_,HU⟩ := muVal_exists_opow hR AA E
  let g := outerExp a c
  have G0 : ackExp a+1≤g := by
    apply (add_le_add_iff_left _).2
    exact one_le_iff_pos.2 (mul_pos a1.pos CP)
  let F := (isNormal_opow one_lt_omega0).strictMono
  have L : g≤u := F.le_iff_le.1 (Low.trans_eq HU)
  have U : u≤g+qAdmOffset c δ := F.le_iff_le.1 (HU.symm.trans_le (by
    simpa only [qArbMode,qArbExp] using Small))
  obtain ⟨r,Ur⟩ := exists_add_of_le L
  have RD : r≤qAdmOffset c δ := (add_le_add_iff_left _).1 (Ur.symm.trans_le U)
  have RA := RD.trans_lt (qAdmOffset_lt E D)
  let b := outerInnerBase a c r
  have BT : b≤qArbGridExp c a δ := (outerInnerBase_strict a c).monotone RD |>.trans_eq (outerInnerBase_eq_grid c a δ)
  have gu : g≤b := le_self_add.trans le_self_add
  have Cut : ackQ a≤muVal R a := (F.monotone G0).trans Low
  have Bcap : muVal R a=(ω:O)^(g+r) := HU.trans (congrArg ((ω:O)^·) Ur)
  rcases Q.lt_or_eq with NT|T
  · have BB : nuWidth R a ξ≤a*b := by
      rcases eq_zero_or_pos ξ with rfl|P
      · have L := nuWidth_endpoint hR AA E NT
        rw [nuVal_succ_eq_lh2_add_kappa hR a1 AA ai NT,lh2_nuVal_zero hR a1 AA ai,
          nuVal_zero hR a1 AA ai] at L
        rw [add_left_cancel L,K]
        have P : 1≤b := (one_le_iff_pos.2 ((mul_pos a1.pos CP).trans_le le_add_self : 0<g)).trans gu
        simpa only [mul_one] using mul_le_mul_right P a
      obtain ⟨ζ,J,W⟩ := cOuter_nonterminal_width hR AH E NT P
      have I := J.trans_lt NT
      have U0 := F.lt_iff_lt.1 (I.trans_eq HU)
      rw [W]
      rcases lt_or_ge ζ g with L|L
      · exact (cOuter_width_before hR AH E CA CP Cut L I).trans (mul_le_mul_right gu _)
      · obtain ⟨z,ZE⟩ := exists_add_of_le L
        have ZR : z<r := (add_lt_add_iff_left _).1 (ZE.symm.trans_lt (U0.trans_eq Ur))
        rw [ZE,cube_outer_nonterminal_cap hR AA E CP CA _ (ZR.trans RA) (ZE ▸ I)]
        exact mul_le_mul_right (add_one_le_of_lt (outerInnerBase_strict a c ZR)) _
    unfold blockJBar at B
    rw [if_pos NT,←nuWidth_endpoint hR AA E NT,Grid,K] at B
    have LT : j<b := (mul_lt_mul_iff_right₀ a1.pos).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 BB)))
    exact ⟨LT.le.trans BT,fun J=>(LT.not_ge (J.symm ▸ BT)).elim⟩
  have P : liftChart R a (nuVal R a ξ) (a*j)=p := by
    rw [←add_zero (a*j),lift_mul_add a1.pos,kappaVal_zero hR,add_zero,Grid]
  have W := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
  have L' := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (P.trans_le W)
  change a*j≤lowerChart R a (nuVal R a ξ) (lhVal a) at L'
  rw [T,Bcap] at L'
  change a*j≤terminalCap R a (g+r) at L'
  have J := Order.lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ a1.pos).1
    (L'.trans_lt (cube_outer_terminal_bounds hR AA E CP CA RA Bcap).2))
  refine ⟨J.trans BT,fun JE=>⟨T,?_⟩⟩
  have M : r=qAdmOffset c δ := RD.antisymm (le_of_not_gt fun H=>(outerInnerBase_strict a c H).not_ge (by
    have JV := JE ▸ J
    rwa [←outerInnerBase_eq_grid] at JV))
  rw [Bcap,M,qArbMode,qArbExp]

theorem q_terminal_at_grid {R : Rows} (hR : presents (·≤2) false R)
    {a c δ ξ p : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (CP : 0<c)
    (CA : c<a) (D : δ<a) (L : (ω:O)^outerExp a c≤muVal R a)
    (M : muVal R a≤qArbMode c a δ) (Q : ξ≤muVal R a)
    (LOW : nuVal R a ξ+qArbGrid c a δ≤p) (P : R 2 (nuVal R a ξ) p) :
    muVal R a=qArbMode c a δ ∧ ξ=qArbMode c a δ ∧ p=qArbCrest c R a δ := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 P
  obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
    (nuVal_mem_nuSet hR a1 AA ai Q).2.1 PP.2 (in_bar_lower PP.1)
  obtain ⟨V,W⟩ := q_inner_grid_read hR AH E CP CA D L M Q PP.1 J
  have JL : qArbGridExp c a δ≤j := (mul_le_mul_iff_right₀ a1.pos).1
    ((add_le_add_iff_left _).1 (LOW.trans_eq (J.trans (by rw [K]))))
  have JE := V.antisymm JL
  have I := W JE
  exact ⟨I.2,I.1.trans I.2,by rw [J,I.1,I.2,JE,K,qArbCrest,qArbGrid]⟩


#print axioms q_inner_grid_read
#print axioms q_terminal_at_grid
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterGrid
