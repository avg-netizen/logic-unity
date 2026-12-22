import LogicUnity.CrossRepo.DotWilkenLimitInnerRead
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenLimitInnerGrid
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



theorem innerBase_strict (a c : O) : StrictMono (innerBase a c) := by
  intro x y XY
  have O : ∀ r, innerBase a c r = movingExp a c +
    (if 0<logend c ∧ r<ω then r+1 else r) := by
    intro r; simp only [innerBase,padding]; split <;> simp only [add_assoc,add_zero]
  rw [O,O]
  apply (add_lt_add_iff_left _).2
  by_cases C : 0<logend c
  · by_cases Y : y<ω
    · rw [if_pos ⟨C,XY.trans Y⟩,if_pos ⟨C,Y⟩]
      exact (lt_add_one_iff.2 (add_one_le_of_lt XY))
    · rw [if_neg (show ¬ (0<logend c ∧ y<ω) from fun H=>Y H.2)]
      split
      · exact (isSuccLimit_omega0.add_one_lt ‹0<logend c ∧ x<ω›.2).trans_le (le_of_not_gt Y)
      · exact XY
  · simp only [C,false_and,if_false]; exact XY

theorem limit_inner_grid_read {R : Rows} (hR : presents (·≤2) false R)
    {a c δ ξ p j : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (CL : IsSuccLimit c)
    (CA : c<a) (D : δ<a)
    (Low : (ω:O)^movingExp a c≤muVal R a) (Small : muVal R a≤arbMode c a δ)
    (Q : ξ≤muVal R a) (B : p∈blockJBar R a ξ)
    (Grid : p=nuVal R a ξ+kappaVal R a*j) :
    j≤arbGridExp c a δ ∧ (j=arbGridExp c a δ→ ξ=muVal R a ∧ muVal R a=arbMode c a δ) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨u,_,HU⟩ := muVal_exists_opow hR AA E
  let g := movingExp a c
  have G0 : diagonalExp a≤g := by
    rw [diagonalExp,cutExp,show g=movingExp a c from rfl,moving_exp_form]
    exact (add_le_add_iff_left _).2 ((mul_one a).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 CL.pos) _))
  let F := (isNormal_opow one_lt_omega0).strictMono
  have L : g≤u := F.le_iff_le.1 (Low.trans_eq HU)
  have U : u≤g+δ := F.le_iff_le.1 (HU.symm.trans_le (by
    simpa only [arbMode,limit_arb_admission CL] using Small))
  obtain ⟨r,Ur⟩ := exists_add_of_le L
  have RD : r≤δ := (add_le_add_iff_left _).1 (Ur.symm.trans_le U)
  have RA := RD.trans_lt D
  let b := innerBase a c r
  have BT : b≤arbGridExp c a δ := (innerBase_strict a c).monotone RD |>.trans_eq (by
    rw [←innerBase_eq_grid,admOffset,if_neg (logend_pos_of_limit CL).ne'])
  have gu : g≤b := le_self_add.trans le_self_add
  have DC : diagonalPower a≤muVal R a := (F.monotone G0).trans Low
  have Bcap : muVal R a=(ω:O)^(g+r) := HU.trans (congrArg ((ω:O)^·) Ur)
  rcases Q.lt_or_eq with NT|T
  · have BB : nuWidth R a ξ≤a*b := by
      rcases lt_or_ge ξ (diagonalPower a) with L|L
      · have H := pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl DC L
        rw [K] at H
        exact H.trans (mul_le_mul_right (G0.trans gu) _)
      have ξp : 0<ξ := (opow_pos _ omega0_pos).trans_le L
      obtain ⟨ζ,m,J⟩ := exact_last_power ξp
      have QQ : (ω:O)^ζ≤ξ := by
        rw [J]
        exact (mul_one _).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 (lt_add_one m).bot_lt) _)
      have I := QQ.trans_lt NT
      have U0 := F.lt_iff_lt.1 (I.trans_eq HU)
      have W0 : nuWidth R a ξ = kappaVal R a * powerWidthIdx R a ζ := by
        have P : ξ = (ω:O)^ζ*m+(ω:O)^ζ := J.trans (mul_add_one _ _)
        rw [P,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (P ▸ NT),
          ←powerWidthIdx_mul hR AA E I]
      rw [W0,K]
      change powerCap R a ζ≤a*b
      rcases lt_or_ge ζ (diagonalExp a) with Z|Z
      · have D0 : (ω:O)^ζ<diagonalPower a := F Z
        have LL := pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl DC D0
        rw [←powerWidthIdx_mul hR AA E I,K] at LL
        exact LL.trans (mul_le_mul_right (G0.trans gu) _)
      rcases lt_or_ge ζ g with Zg|ZG
      · obtain ⟨β,BP,BC,z,ZA,ZE⟩ := moving_split E Z Zg
        have C0 := moving_cap_bound hR AA E BP (BC.trans CA) z ZA (ZE ▸ I)
        rw [←ZE] at C0
        have J0 : ζ+1+1≤g := ((moving_exp_limit E c).add_one_lt
          ((moving_exp_limit E c).add_one_lt Zg)).le
        exact C0.trans ((mul_add_one _ _).symm.le.trans (mul_le_mul_right (J0.trans gu) _))
      · obtain ⟨z,ZE⟩ := exists_add_of_le ZG
        have ZR : z<r := (add_lt_add_iff_left _).1 (ZE.symm.trans_lt (U0.trans_eq Ur))
        rw [ZE,arbitrary_nonterminal_cap hR AA E CL.pos CA _ (ZR.trans RA) (ZE ▸ I)]
        exact mul_le_mul_right (add_one_le_of_lt (innerBase_strict a c ZR)) _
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
    (L'.trans_lt (arbitrary_terminal_bounds hR AA E CL.pos CA RA Bcap).2))
  refine ⟨J.trans BT,fun JE=>⟨T,?_⟩⟩
  have M : r=δ := RD.antisymm (le_of_not_gt fun H=>(innerBase_strict a c H).not_ge (by
    have JV := JE ▸ J
    rwa [←innerBase_eq_grid,admOffset,if_neg (logend_pos_of_limit CL).ne'] at JV))
  rw [Bcap,M,arbMode,limit_arb_admission CL]

#print axioms limit_inner_grid_read
end
end LogicUnity.CrossRepo.DotWilkenLimitInnerGrid
