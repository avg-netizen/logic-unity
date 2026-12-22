import LogicUnity.CrossRepo.DotWilkenPostLimitVertexLocation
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

namespace LogicUnity.CrossRepo.DotWilkenPostLimitVertexCarry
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





/-- First cross the limit grid with positive residual, then make an
independent row-one jump from a strictly later grid to another grid. -/
def PostCarry (R : Rows) (x q : O) : Prop :=
  ∃ e p,LimitCarry R x e ∧ e<p ∧ p<q ∧ R 2 x p ∧ R 2 x q ∧ R 1 p q ∧ R 1 x q

theorem post_carry_support {R : Rows} {x q : O} (J : PostCarry R x q) :
    ∃ D : Finset O,x∈D ∧ q∈D ∧ (∀ u∈D,x≤u ∧ u≤q) ∧
      ∀ f : O→O,IsCovering R D f → PostCarry R (f x) (f q) := by
  obtain ⟨e,p,C,EP,PQ,RP,RQ,RE,RX⟩ := J
  obtain ⟨D,X,E,B,M⟩ := limit_carry_support C
  let U := insert p (insert q D)
  have I {v : O} (V : v∈D) : v∈U := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem V)
  have P : p∈U := Finset.mem_insert_self _ _
  have Q : q∈U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have XP := (B e E).1.trans EP.le
  refine ⟨U,I X,Q,?_,?_⟩
  · intro y Y
    rcases Finset.mem_insert.1 Y with rfl|Y
    · exact ⟨XP,PQ.le⟩
    rcases Finset.mem_insert.1 Y with rfl|Y
    · exact ⟨XP.trans PQ.le,le_rfl⟩
    · exact ⟨(B _ Y).1,(B _ Y).2.trans (EP.trans PQ).le⟩
  · intro f F
    exact ⟨f e,f p,M f (cover_restrict F (fun _ V=>I V)),
      F.1 _ (I E) _ P EP,F.1 _ P _ Q PQ,F.2.2 _ (I X) _ P RP,
      F.2.2 _ (I X) _ Q RQ,F.2.1 _ P _ Q RE,F.2.1 _ (I X) _ Q RX⟩

theorem limit_carry_source_grid {R : Rows} (hR : presents (·≤2) false R)
    {a ξ s p t q : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Q : ξ≤muVal R a) (W : q≤lhVal a)
    (C : CarryChain R (nuVal R a ξ) 0 s)
    (SP : s<p) (PT : p<t) (TQ : t<q) (RP : R 2 (nuVal R a ξ) p)
    (RT : R 2 (nuVal R a ξ) t) (RQ : R 1 p q) :
    ∃ j,limitEdge a≤j ∧ p=nuVal R a ξ+kappaVal R a*j := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have VD := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RP
  have TB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
  obtain ⟨i,I⟩ := on_grid KP VD PB.2 (in_bar_lower PB.1)
  obtain ⟨j,J⟩ := on_grid KP VD TB.2 (in_bar_lower TB.1)
  refine ⟨i,le_of_not_gt fun I1=>?_,I⟩
  have U1 := unit_kappa hR AA E
  obtain ⟨k,KS,U⟩ := chain_grid hR AA E Q C
  have KI : k < i := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left _).1
    (KS.symm.trans_lt (SP.trans_eq I)))
  have IJ : i < j := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left _).1
    (I.symm.trans_lt (PT.trans_eq J)))
  have I0 : edge a 1 ≤ i := U.le.trans KI.le
  have T1B : t+kappaVal R 1∈blockJBar R a ξ := by
    rw [U1]
    unfold blockJBar
    rcases Q.lt_or_eq with M|M
    · rw [if_pos M]
      have P2 := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 AA ai Q).1 RT).1.2
      have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai M
      exact ⟨(in_bar_lower TB.1).trans le_self_add,
        (((add_lt_add_iff_left _).2 (native_kappa_gt_one hR AA E)).trans_le
          (add_le_add_left P2 _)).trans_eq V.symm⟩
    · rw [if_neg M.not_lt]
      exact ⟨(in_bar_lower TB.1).trans le_self_add,(add_one_le_of_lt TQ).trans W⟩
  have F : R 1 p (t+kappaVal R 1) := (laws hR).between RQ
    (PT.le.trans le_self_add) (by simpa only [U1] using add_one_le_of_lt TQ)
  rw [J] at T1B F
  have Y := (native_grid_to_residual hR AA E Q (i := i) (j := j)
    KI.bot_lt (kappaVal_strictMono hR (one_lt_of_eps E) AA) T1B).1.1
  rw [←I,kIndex_kappaVal hR ((one_lt_of_eps E).trans AA)] at Y
  exact pre_limit_tail_stops E I0 I1 _ IJ (Y F)

theorem post_carry_read {R : Rows} (hR : presents (·≤2) false R)
    {a ξ q : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0≤muVal R a) (Q : ξ≤muVal R a) (W : q≤lhVal a)
    (P : PostCarry R (nuVal R a ξ) q) :
    OuterHost (ω+1) R a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have CA := (NativeMuFirstLevel.eps_limit E a1.pos).add_one_lt
    ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E))
  refine ⟨(lt_add_one _).bot_lt,CA,AH,E,le_of_not_gt fun Small=>?_⟩
  obtain ⟨e,p,⟨s,p0,t0,C,SP,P0,T0,Rp0,Rt0,Re,_⟩,EP,PQ,RP,RQ,RE,_⟩ := P
  have R0 := limit_carry_source_grid hR AH E Q ((EP.trans PQ).le.trans W) C SP P0 T0 Rp0 Rt0 Re
  obtain ⟨k,K0,Kp⟩ := R0
  let v := nuVal R a ξ
  have VD := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RP
  have QB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RQ
  obtain ⟨i,I⟩ := on_grid KP VD PB.2 (in_bar_lower PB.1)
  obtain ⟨j,J⟩ := on_grid KP VD QB.2 (in_bar_lower QB.1)
  have KI : k < i := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left _).1
    (Kp.symm.trans_lt ((P0.trans (T0.trans EP)).trans_eq I)))
  have IJ : i < j := (mul_lt_mul_iff_right₀ KP).1
    ((add_lt_add_iff_left _).1 (I.symm.trans_lt (PQ.trans_eq J)))
  have I0 : movingExp a ω < i := K0.trans_lt KI
  have I1 := moving_grid_before_threshold hR AH E (one_le_iff_pos.2 (lt_add_one ω).bot_lt)
    CA Cut Small Q PB.1 I
  rw [moving_exp_succ] at I1
  obtain ⟨d,D⟩ := exists_add_of_le I0.le
  have DP : 0<d := (add_lt_add_iff_left _).1 ((add_zero _).trans_lt (I0.trans_eq D))
  have DA : d<a := (add_lt_add_iff_left _).1 (D.symm.trans_lt I1)
  have B : v+kappaVal R a*j+kappaVal R 0∈blockJBar R a ξ := by
    rw [kappaVal_zero hR,add_zero,←J]; exact QB.1
  have G := (native_grid_to_residual hR AA E Q (i:=i) (j:=j) KI.bot_lt
    (kappaVal_strictMono hR a1.pos AA) B).1.1
  rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero,←I,←J] at G
  have Raw := moving_tail_reach E ((lt_add_one ω).trans CA) DP DA
  rw [←D] at Raw
  have Y := Raw.2 (G RE)
  have Z : a*i+logend d<a*j := ((add_lt_add_iff_left _).2
    ((Wilken2021.logend_le_self d).trans_lt DA)).trans_le
      ((mul_add_one _ _).symm.le.trans (mul_le_mul_right (add_one_le_of_lt IJ) _))
  exact Z.not_ge Y

theorem reflect_post_carry {R : Rows} (hR : presents (·≤2) false R)
    {a q L : O} (H : R 1 a L) (T : q<L) (P : ∃ x,0<x ∧ PostCarry R x q) :
    ∃ t<a,∃ x,0<x ∧ PostCarry R x t := by
  obtain ⟨x,X,F⟩ := P
  obtain ⟨D,DX,DQ,B,M⟩ := post_carry_support F
  let Y := insert (0:O) D
  have I {u : O} (U : u∈D) : u∈Y := Finset.mem_insert_of_mem U
  have M0 : (0:O)∈Y := Finset.mem_insert_self _ _
  have Below (u) (U : u∈Y) : u<L := by
    rcases Finset.mem_insert.1 U with rfl|U
    · exact zero_le.trans_lt T
    · exact (B _ U).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H Below
  have f0 := (FL 0 M0).antisymm zero_le
  have fx : 0<f x := by simpa only [f0] using C.1 _ M0 _ (I DX) X
  exact ⟨f q,FA _ (I DQ),f x,fx,M f ⟨(fun p P q Q=>C.1 p (I P) q (I Q)),
    (fun p P q Q=>C.2.1 p (I P) q (I Q)),(fun p P q Q=>C.2.2 p (I P) q (I Q))⟩⟩

/-- A positive copy of the signed detector forces a genuinely earlier
carrier of the double-omega edge. -/
theorem post_carry_forces_host {R : Rows} (hR : presents (·≤2) false R)
    {x q : O} (QH : q<nativeChainIndex 1) (X : 0<x) (P : PostCarry R x q) :
    ∃ a<q,OuterHost (ω+1) R a := by
  have P0 := P
  obtain ⟨e0,p1,⟨s,p,t,C,SP,PT,TQ,_,_,_,_⟩,EP,PQ,_,_,_,RX⟩ := P
  obtain ⟨y,z,w,d,e,F,DE,ES,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR QH X (show GridFan R x y z w 0 d from F)
    ((DE.trans ES).le.trans (SP.trans (PT.trans (TQ.trans (EP.trans PQ)))).le) RX
  let a := W.a
  let k := W.shift
  let ξ := W.ξ
  let v := nuVal R a ξ
  let L := W.local_iso
  obtain ⟨AH,E,Cut⟩ := W.phase
  obtain ⟨D,DX,DT,Bounds,Map⟩ := post_carry_support P0
  have P' : PostCarry R v (q-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  exact ⟨a,W.base_lt,post_carry_read hR AH E Cut W.admitted W.endpoint P'⟩


#print axioms post_carry_forces_host
#print axioms reflect_post_carry
end
end LogicUnity.CrossRepo.DotWilkenPostLimitVertexCarry
