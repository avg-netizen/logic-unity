import LogicUnity.CrossRepo.DotWilkenPostLimitVertexCarry
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalExact
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalReflect
import LogicUnity.CrossRepo.DeepTermCompare7Fix
import LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite
import LogicUnity.CrossRepo.DotWilkenFinitePlanesRanges
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalAnchor
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalWall
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalInfinity
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenPostLimitVertexExact
open DotWilkenPostLimitVertexCarry
open DotWilkenPostLimitVertexLocation DotWilkenLimitDiagonalExact DotWilkenLimitDiagonalReflect
open DotWilkenPostLimitVertexForward DotWilkenFinitePlanesRanges
open DotWilkenThirdDiagonalLocation DotWilkenThirdDiagonalForward DotWilkenThirdDiagonalBoundary
open FiniteArityVeblen (V Sec V_lt_svo base_fixes sec_zero_len)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open HeightThetaSvo hiding O
open WilkenBridgeFiniteArityVeblenMu (svo_isEps ternary_veblen_wilken_mu_succ_finite)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open DeepTermCompare7 (sec_limit_range)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
open DotWilkenThirdDiagonalForward (position_le_coordinate)
open DotWilkenThirdDiagonalGrid
open DotWilkenLimitInnerRank
open DotWilkenLimitInnerPacket
open DotWilkenLimitInnerBadge
open DotWilkenLimitInnerFan DotWilkenLimitInnerMark DotWilkenLimitInnerPoint
open WilkenBridgePostDiagonalTransfiniteHosts (logend_wordValue_eq_lastRank)
open DotWilkenLimitInnerPrefix DotWilkenCompositeCoefficientSupport
open DotWilkenLimitInnerGrid DotWilkenThirdDiagonalInfinity
open DotWilkenLimitInnerOuter DotWilkenCompositeCoefficientStep
open DotWilkenLimitInnerCell DotWilkenCompositeCoefficientRealize
open DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom DotWilkenArbitraryBandClimb DotWilkenArbitraryBandClosed DotWilkenCompositeCoefficientCell
open DotWilkenCompositeCoefficientWord
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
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





open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeGridCoordinates DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
open DotWilkenBridgePostDiagonalRealize DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open WilkenBridgePostDiagonalTransfiniteHosts
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeStackedRoofSyntax (Head RoofPredicate Transports)
open DotWilkenBridgeMixedAnchorTemplate DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
open DotWilkenBridgeLimitWeakPhaseAnchor
open RnCanonicalValueLimit
open RnDepthTwo (Ex)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid DotWilkenThirdDiagonalPackets DotWilkenThirdDiagonalClosed
open DotAnswerCoreWall (O A)
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapAll
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeMixedRoomOrder (mixed_host_closed)
open DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder

open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomSuccessor
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open private multiples_cofinal from LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open RnCarlsonRecurrence
open RnCarlsonRecurrence RnCanonicalValueLimit RnCarlsonIncompressible Proofs.N61 Proofs.N27






def postExp (a : O) : O := movingExp a (ω+1)
def postQ (a : O) : O := (ω:O)^(postExp a+1)
def postPeak (R : Rows) (a : O) : O := nuVal R a (postQ a)+a*(postExp a+1)

theorem post_logend : logend (ω+1)=0 := by
  rw [logend_add_tail (zero_lt_one : (0:O)<1)]
  have H : logend ((ω:O)^(0:O))=0 := mu_log_pow 0
  simpa only [opow_zero] using H

theorem post_mode_zero (a : O) : arbMode (ω+1) a 0=postQ a := by
  rw [arbMode,arbExp,admOffset,if_pos post_logend,modeExp,if_pos omega0_pos,zero_add]
  rfl

theorem postPeak_eq_crest (R : Rows) (a : O) : postPeak R a=arbCrest (ω+1) R a 0 := by
  rw [arbCrest,post_mode_zero,arbGrid,arbGridExp,modeExp,if_pos omega0_pos,zero_add]
  rfl

theorem post_peak_witness {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (H : OuterHost (ω+1) R a) :
    (∃ x,0<x ∧ PostCarry R x (postPeak R a)) ∧ postPeak R a≤lhVal a ∧
      (postQ a<muVal R a→postPeak R a<lhVal a) := by
  obtain ⟨CP,CA,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have K1 := unit_kappa hR AA E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let g := postExp a
  let d := limitEdge a
  let ξ := postQ a
  let v := nuVal R a ξ
  let p0 := v+a*d
  let t0 := v+a*(d+1)
  let e0 := t0+1
  let p := v+a*g
  let q := postPeak R a
  have D : g=d+a := moving_exp_succ a ω
  have Adm : arbMode (ω+1) a 0≤muVal R a := ((arb_base_iff hR).2
    (show OuterHost (ω+1) R a from ⟨CP,CA,AH,E,Q⟩)).2.2.2.2.2
  have Q0 : ξ≤muVal R a := (post_mode_zero a).symm.trans_le Adm
  have V := nuVal_mem_nuSet hR a1 AA ai Q0
  have VP : 0<v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have Raw := raw_limit_edge E
  have Dp : 0<d := mul_pos a1.pos (omega0_pos.trans_le le_self_add)
  have Gp : 0<g := Dp.trans_le (D.symm ▸ le_self_add)
  have Room := ArbRoom_zero hR AH E CP CA a1.pos Adm
  have B : q∈blockJBar R a ξ := by
    rw [show q=postPeak R a from rfl,postPeak_eq_crest,show ξ=postQ a from rfl,←post_mode_zero]
    simpa only [arbCrest,arbOffset,add_zero] using
      ArbRoom_in_bar hR AA E K CP CA a1.pos Adm Room (le_rfl : arbOffset (ω+1) a 0 0≤arbOffset (ω+1) a 0 0)
  have Strict (I : ξ<muVal R a) : q<lhVal a := by
    have I' : arbMode (ω+1) a 0<muVal R a := (post_mode_zero a).trans_lt I
    have J : (1:O)<a := a1
    have U := (bandHigher_all_room hR AH E CP CA a1.pos I' J).2
    rw [←postPeak_eq_crest] at U
    exact (lt_add_one q).trans_le U
  have S0 : edge a 1+1<d := by
    calc
      _ < edge a 1+a := (add_lt_add_iff_left _).2 a1
      _ = edge a 2 := (edge_succ a 1).symm
      _ < d := by
        change edge a 2<limitEdge a
        rw [edge,cutExp,←mul_add,limitEdge]
        exact (isNormal_mul_right a1.pos).strictMono
          ((add_lt_add_iff_left _).2 (natCast_lt_omega0 2))
  let s := v+a*(edge a 1+1)
  have SP : s<p0 := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono S0)
  have PT : p0<t0 := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one d))
  have TE : t0<e0 := lt_add_one _
  have EP : e0<p := by
    have L : d+1+1≤g := by
      rw [D,add_assoc,show (1:O)+1=2 by norm_num]
      exact (add_le_add_iff_left _).2
        ((show (2:O)<ω by exact_mod_cast natCast_lt_omega0 2).le.trans (omega0_le_of_opow_self E))
    have U : e0<t0+a := (add_lt_add_iff_left _).2 a1
    refine U.trans_le ?_
    change v+a*(d+1)+a≤v+a*g
    rw [add_assoc,←mul_add_one]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right L _)
  have PQ : p<q := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one g))
  have SE : s≤e0 := (SP.trans (PT.trans TE)).le
  have C : CarryChain R v 0 s := chain_in_bar hR AH E Q0 0 (bar_bounds B le_self_add (SE.trans (EP.trans PQ).le))
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp V.2.1
  have RT (j : O) (J : v+a*j≤q) : R 2 v (v+a*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q0).2
      ⟨bar_bounds B le_self_add J,by rw [K]; exact dvd_add DV (dvd_mul_right _ _)⟩
  have Re : R 1 p0 e0 := by
    have B' : v+kappaVal R a*(d+1)+kappaVal R 1∈blockJBar R a ξ := by
      rw [K,K1]; exact bar_bounds B (le_self_add.trans le_self_add) (EP.trans PQ).le
    have T := (native_grid_to_residual hR AA E Q0 (i:=d) (j:=d+1) Dp
      (kappaVal_strictMono hR a1 AA) B').1.2
    rw [kIndex_kappaVal hR (a1.trans AA),mul_add_one] at T
    exact (by simpa only [p0,e0,t0,K,K1,mul_add_one] using T Raw.2.2.1)
  have Rq : R 1 p q := by
    have B' : v+kappaVal R a*(g+1)+kappaVal R 0∈blockJBar R a ξ := by
      rw [K,kappaVal_zero hR,add_zero]; exact B
    have T := (native_grid_to_residual hR AA E Q0 (i:=g) (j:=g+1) Gp
      (kappaVal_strictMono hR a1.pos AA) B').1.2
    rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,mul_add_one] at T
    have P := (raw_moving_grid E CP CA).2.2.1
    rw [post_logend,add_zero,movingGrid] at P
    simpa only [p,q,postPeak,K,mul_add_one,add_zero] using T P
  have RX := bar_rowone hR a1 AA ai Q0 B
  have Re0 : R 1 v e0 := (laws hR).between RX (le_self_add.trans le_self_add) (EP.trans PQ).le
  have C0 : LimitCarry R v e0 := ⟨s,p0,t0,C,SP,PT,TE,RT _ (PT.trans (TE.trans (EP.trans PQ))).le,
      RT _ (TE.trans (EP.trans PQ)).le,Re,Re0⟩
  exact ⟨⟨v,VP,e0,p,C0,EP,PQ,RT _ PQ.le,RT _ le_rfl,Rq,RX⟩,
    ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q0,B⟩).2,Strict⟩

theorem post_exact_at_first {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (H : IsLeast {b : O | OuterHost (ω+1) R b} a) :
    muVal R a=postQ a ∧ lhVal a=postPeak R a := by
  obtain ⟨P,PL,Strict⟩ := post_peak_witness hR H.1
  obtain ⟨CP,CA,AH,E,Q⟩ := H.1
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Q0 : postQ a≤muVal R a := (post_mode_zero a) ▸ ((arb_base_iff hR).2 H.1).2.2.2.2.2
  have Reach : R 1 a (lhVal a) := by
    have L := (kappaVal_spec hR AA).2.1.1
    change R 1 (kappaVal R a) (lhVal a) at L
    rwa [K] at L
  have No : ¬postPeak R a<lhVal a := by
    intro T
    obtain ⟨t,TA,x,X,J⟩ := reflect_post_carry hR Reach T P
    obtain ⟨b,BT,B⟩ := post_carry_forces_host hR (TA.trans_le AH) X J
    exact (BT.trans TA).not_ge (H.2 B)
  exact ⟨(le_of_not_gt (fun H=>No (Strict H))).antisymm Q0,(le_of_not_gt No).antisymm PL⟩

theorem post_limit_native_exact {R : Rows} (hR : presents (·≤2) false R) :
    muVal R postLimitVertex=postQ postLimitVertex ∧ lhVal postLimitVertex=postPeak R postLimitVertex :=
  post_exact_at_first hR (first_post_limit_vertex hR)

#print axioms post_peak_witness
#print axioms post_limit_native_exact
end
end LogicUnity.CrossRepo.DotWilkenPostLimitVertexExact
