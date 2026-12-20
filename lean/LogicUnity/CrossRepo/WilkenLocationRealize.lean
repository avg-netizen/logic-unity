import LogicUnity.CrossRepo.WilkenLocationChainRead
import LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts

/-!
# A chain in every bar admitting its final grid point
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open RnCarlson2016Part1Sec2
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgePostDiagonalTransfinite DotWilkenBridgeMixedCapGeometry
open DotAnswerCoreWall (native_kappa_gt_one on_grid)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeUniformRestartFan DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalFan DotWilkenBridgePostDiagonalRealize
open DotWilkenBridgeMixedCapExact
open RnKappaIndex (laws)
open WilkenBridgePostDiagonalTransfiniteHosts (later_grid_carry_of_mem_bar)
noncomputable section
set_option maxHeartbeats 5400000

theorem chain_in_bar {R : Rows} (hR : presents (·≤2) false R)
    {a q : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : q≤muVal R a)
    (n : ℕ) (Bar : nuVal R a q+a*(edge a (n+1)+1)∈blockJBar R a q) :
    CarryChain R (nuVal R a q) n (nuVal R a q+a*(edge a (n+1)+1)) := by
  induction n with
  | zero =>
    rw [edge_one] at Bar ⊢
    exact later_grid_carry_of_mem_bar hR AH E Q Bar
  | succ n IH =>
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    obtain ⟨a1,ai⟩ := admissible_epsilon E
    let v := nuVal R a q
    let e := edge a (n+1+1)
    let s := v+a*(edge a (n+1)+1)
    let p := v+a*e
    let t := v+a*(e+1)
    have ap := a1.pos
    have V := nuVal_mem_nuSet hR a1 AA ai Q
    have SP : s<p := (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono
      (((add_lt_add_iff_left _).2 a1).trans_eq (edge_succ a (n+1)).symm))
    have PT : p<t := (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono (lt_add_one e))
    have R2 (i : O) (L : v+a*i≤t) : R 2 v (v+a*i) :=
      (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
        ⟨bar_bounds Bar le_self_add L,K.symm ▸ dvd_add (show a∣v from K ▸ V.2.1) (dvd_mul_right a i)⟩
    have Jp : v+kappaVal R a*(e+1)+kappaVal R 0∈blockJBar R a q := by
      rw [K,kappaVal_zero hR,add_zero]; exact Bar
    have EP : 0<e := (zero_le.trans_lt (lt_add_of_pos_right _ ap)).trans_eq (edge_succ a (n+1)).symm
    have Raw := (native_grid_to_residual hR AA E Q EP (by rw [kappaVal_zero hR]; exact
      (native_kappa_gt_one hR AA E).pos) Jp).1.2
    rw [kIndex_kappaVal hR AA.pos,kappaVal_zero hR,add_zero,add_zero] at Raw
    have RP : R 1 p t := by
      change R 1 (nuVal R a q+a*e) (nuVal R a q+a*(e+1))
      simpa only [K] using Raw (edge_carry E (n+1)).2.2.1
    exact ⟨s,p,IH (bar_bounds Bar le_self_add (SP.trans PT).le),SP,PT,R2 _ PT.le,
      R2 _ le_rfl,RP,bar_rowone hR a1 AA ai Q Bar⟩

#print axioms chain_in_bar
end
end LogicUnity.CrossRepo.WilkenLocation
