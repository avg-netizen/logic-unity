import LogicUnity.CrossRepo.DotWilkenMovingCoefficientCaps
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenMovingCoefficientRead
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
theorem moving_grid_before_threshold {R : Rows} (hR : presents (·≤2) false R)
    {a c ξ p j : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (C1 : 1≤c) (C : c<a) (Cut : phaseIndex a 0≤muVal R a)
    (Small : muVal R a<(ω:O)^movingExp a c) (Q : ξ≤muVal R a)
    (B : p∈blockJBar R a ξ) (Grid : p=nuVal R a ξ+kappaVal R a*j) :
    j<movingExp a c := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have D : diagonalExp a≤movingExp a c := by
    rw [diagonalExp,cutExp,moving_exp_form]
    exact (add_le_add_iff_left _).2 ((mul_one a).symm.trans_le (mul_le_mul_right C1 _))
  rcases lt_or_ge (muVal R a) (diagonalPower a) with Low|Low
  · rw [←edge_one] at D
    exact (before_edge hR AA E Cut (by rw [edge_one]; exact Low) Q B Grid).trans_le D
  let g := movingExp a c
  have Lg := moving_exp_limit E c
  obtain ⟨u,_,U⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have DU : diagonalExp a≤u := F.le_iff_le.1 (Low.trans_eq U)
  have UG : u<g := F.lt_iff_lt.1 (U.symm.trans_lt Small)
  rcases Q.lt_or_eq with NT|T
  · have BB : nuWidth R a ξ≤a*g := by
      rcases lt_or_ge ξ (diagonalPower a) with L|L
      · have H := pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl Low L
        rw [K] at H
        exact H.trans (mul_le_mul_right D a)
      have ξp : 0<ξ := (opow_pos _ omega0_pos).trans_le L
      obtain ⟨ζ,m,J⟩ := exact_last_power ξp
      have QQ : (ω:O)^ζ≤ξ := by
        rw [J]
        exact (mul_one _).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 (lt_add_one m).bot_lt) _)
      have I := QQ.trans_lt NT
      have U0 := F.lt_iff_lt.1 (I.trans_eq U)
      have W0 : nuWidth R a ξ = kappaVal R a * powerWidthIdx R a ζ := by
        have P : ξ = (ω:O)^ζ*m+(ω:O)^ζ := J.trans (mul_add_one _ _)
        rw [P,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (P ▸ NT),
          ←powerWidthIdx_mul hR AA E I]
      rw [W0,K]
      rcases lt_or_ge ζ (diagonalExp a) with Z|Z
      · have D0 : (ω:O)^ζ<diagonalPower a := F Z
        have LL := pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl Low D0
        rw [←powerWidthIdx_mul hR AA E I,K] at LL
        exact LL.trans (mul_le_mul_right D _)
      obtain ⟨β,BP,BC,r,RA,ZE⟩ := moving_split E Z (U0.trans UG)
      have C0 := moving_cap_bound hR AA E BP (BC.trans C) r RA (ZE ▸ I)
      rw [←ZE] at C0
      have J0 : ζ+1+1≤g := (Lg.add_one_lt (Lg.add_one_lt (U0.trans UG))).le
      have W : a * powerWidthIdx R a ζ=powerCap R a ζ := rfl
      exact W.le.trans (C0.trans ((mul_add_one _ _).symm.le.trans (mul_le_mul_right J0 _)))
    unfold blockJBar at B
    rw [if_pos NT,←nuWidth_endpoint hR AA E NT,Grid,K] at B
    exact (mul_lt_mul_iff_right₀ a1.pos).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 BB)))
  have P : liftChart R a (nuVal R a ξ) (a*j)=p := by
    rw [←add_zero (a*j),lift_mul_add a1.pos,kappaVal_zero hR,add_zero,Grid]
  have W := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
  have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (P.trans_le W)
  change a*j≤lowerChart R a (nuVal R a ξ) (lhVal a) at L
  rw [T,U] at L
  change a*j≤terminalCap R a u at L
  obtain ⟨β,BP,BC,r,RA,UE⟩ := moving_split E DU UG
  have M := moving_terminal_cap_bound hR AA E BP (BC.trans C) RA (U.trans (congrArg ((ω:O)^·) UE))
  rw [←UE,←mul_add_one] at M
  exact ((mul_lt_mul_iff_right₀ a1.pos).1 (L.trans_lt M)).trans
    (Lg.add_one_lt (Lg.add_one_lt UG))

#print axioms moving_grid_before_threshold
end
end LogicUnity.CrossRepo.DotWilkenMovingCoefficientRead
