import LogicUnity.CrossRepo.DotWilkenTernaryTerminalComplete
import LogicUnity.CrossRepo.DotWilkenPostLimitVertexCarry
import LogicUnity.CrossRepo.WilkenIntervalGammaOmega
import LogicUnity.CrossRepo.DotWilkenFinitePlanesWall
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenAckermannEndpointRaw
open DotWilkenPostLimitVertexCarry DotWilkenLimitDiagonalReflect DotWilkenLimitDiagonalDetector
open DotWilkenMovingCoefficientRead DotWilkenMovingCoefficientCaps DotWilkenMovingCoefficientRaw
open DotWilkenThirdDiagonalBoundary DotWilkenThirdDiagonalForward
open RelativeBelowEpsilon (belowRelEps_of_lt_nextEps has_below_nextEps)
open NativeMuFirstLevel (nextEps_spec)
open DotWilkenTernaryTerminalNative
open DotWilkenTernaryTerminalRepaired DotWilkenAckermannFirstCoverage
open DotWilkenSuccessorOuterBadge DotWilkenSuccessorOuterRank DotWilkenLimitInnerRank DotWilkenLimitInnerBadge
open DotWilkenThirdDiagonalPackets DotWilkenThirdDiagonalInfinity
open DotWilkenFinitePlanesWall (logend_one_add)
open DotWilkenTernaryTerminalSquare
open DotWilkenAckermannFirstArithmetic
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W40ReferencePolicy (reference_policy)
open DotWilkenBridgeMixedCapCNF
open HeightStopsTerminalCaps (nextEps_le_of_lt_eps)
open WilkenBridgeBelowBHOPriorElimination (repaired_singleton_grid_and_small_tail_uncond trackingPair_empty_total_lt_eps_of_le_BHO)
open DotWilkenAckermannFirstLocation DotWilkenAckermannFirstForward DotWilkenSuccessorOuterCell
open DotWilkenSuccessorOuterBadge DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom
open DotWilkenPostLimitVertexForward (veblen_mode_next)
open DotWilkenPostLimitVertexLocation DotWilkenLimitDiagonalRepaired
open DotWilkenMovingCoefficientRaw DotWilkenArbitraryBandClosed
open WilkenLocation DotWilkenLimitDiagonal DotWilkenLimitDiagonalRaw
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeGridCoordinates DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalFan
open DotWilkenBridgePostDiagonalRealize DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open WilkenBridgePostDiagonalTransfiniteHosts
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeStackedRoofSyntax (Head RoofPredicate Transports)
open DotWilkenBridgeMixedAnchorTemplate DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
open DotWilkenBridgeLimitWeakPhaseAnchor
open RnCanonicalValueLimit
open RnDepthTwo (Ex)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeNativeSecondTower (G)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open DotWilkenBridgePostDiagonalComparison
open WilkenBridgePostDiagonalRepairedWalls
open WilkenBridgePostDiagonalTransfiniteWalls
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open private omega_lt_svo omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open FiniteArityVeblen (V Sec base_fixes V_lt_svo)
open HeightThetaSvo hiding O
open RnTernaryVeblen
open WilkenBridgeFiniteArityVeblenMu (svo_isEps ternary_veblen_wilken_mu_succ_finite)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open WilkenBridgeAllEpsBelowBHOWalls (all_eps_below_BHO_wall_grid_dichotomy)
open DotWilkenBridgeSecondTowerTheta (Ω)
open Wilken2021W22Witness
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open WilkenBridgeBelowBHOPriorElimination
open private empty_tracking_zero_total from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
open WilkenBridgeFiniteArityVeblenMu hiding Ω
open FiniteArityVeblen (sec_props)
open DotWilkenBridgeMixedBranchLocal (local_sum_of_head_power)
open DotWilkenBridgeDiagonalCapRepaired (relative_diagonal_principal_tracking_total)
open DotWilkenBridgeRestartResidualArithmetic (base_grid_pair)
noncomputable section
set_option maxHeartbeats 6000000


open private limPart_eq_zero_of_lt_omega omega_dvd_Omega mod_add_of_omega_dvd limPart_add_of_omega_dvd limPart_le limPart_pos_of_omega_le from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)



open private local_small_grid_tail one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls




def ackExp (a : O) : O := a*a

theorem raw_ack_cube {a : O} (E : IsEps a) :
    let x := a*ackExp a
    relKappa a x=x ∧ relativeWallIndex a x=x+a*2 ∧ ReachWall (rel1 a) x (x+a*2) := by
  let x := a*ackExp a
  have ap := (one_lt_of_eps E).pos
  have A := addIndec_of_eps E
  have L := lt_nextEps a
  have N := nextEps_isEps a
  have X : x<nextEps a := (epsMult₁₉ N).1 L ((epsMult₁₉ N).1 L L)
  have F : x=a*(ω:O)^(a+a) := by rw [opow_add,show (ω:O)^a=a from E]; rfl
  have W0 : relativeWallIndex a a=a := by
    have J := relativeWall_add_base (x:=0) E (ap.trans L)
    simpa only [relativeWall_lt_base E ap,zero_add] using J
  have W1 : relativeWallIndex a (a+a)=a+a := by rw [relativeWall_add_base E L,W0]
  have W : relativeWallIndex a x=x+a*2 := by
    rw [F,relativeWall_principal_grid E (F.symm.trans_lt X),W1,Ordinal.mul_two]
  have K : relKappa a x=x := by
    rw [F]
    exact relKappa_mul_opow_eq A _ (belowRelEps_of_lt_nextEps A.pos (nextEps_spec a) (F.symm.trans_lt X))
  obtain ⟨_,B⟩ := has_below_nextEps A (nextEps_spec a) X
  have H := relLh_spec A.pos B
  change ReachWall (rel1 a) (relKappa a x) (relativeWallIndex a x) at H
  rw [K,W] at H
  exact ⟨K,W,H⟩

theorem diagonal_before_ack_exp {a : O} (E : IsEps a) : diagonalExp a<ackExp a := by
  have A := one_lt_of_eps E
  rw [diagonalExp,cutExp,show a*ω+a=a*(ω+1) from (mul_add_one _ _).symm]
  change a*(ω+1)<a*a
  exact (isNormal_mul_right A.pos).strictMono ((NativeMuFirstLevel.eps_limit E A.pos).add_one_lt
    ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E)))

theorem pre_ack_grid_wall_bound {a i : O} (E : IsEps a)
    (L : diagonalExp a ≤ i) (U : i < ackExp a) :
    ∀ z,rel1 a (a*i) z → z < a*(i+1+1) := by
  intro z Z
  have A := one_lt_of_eps E
  have U' : i < movingExp a a := U.trans_eq (moving_exp_self E).symm
  obtain ⟨c,CP,CA,r,RA,Eq⟩ := moving_split E L U'
  rcases eq_zero_or_pos r with rfl|P
  · rw [add_zero] at Eq
    have H := (raw_moving_grid E CP CA).2.2.2 (show rel1 a (movingGrid a c) z from by
      change rel1 a (a*movingExp a c) z
      rwa [←Eq])
    rw [movingGrid,←Eq] at H
    rw [mul_add_one,mul_add_one]
    exact H.trans_lt ((add_lt_add_iff_left _).2 ((Wilken2021.logend_le_self c).trans_lt CA))
  · have H := (moving_tail_reach E CA P RA).2 (Eq ▸ Z)
    rw [←Eq] at H
    rw [mul_add_one,mul_add_one,add_assoc]
    exact H.trans_lt ((add_lt_add_iff_left _).2
      (((Wilken2021.logend_le_self r).trans_lt RA).trans_le (le_self_add : a≤a+a)))

theorem grid_before_high {R : Rows} (hR : presents (·≤2) false R)
    {a ξ p i : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0≤muVal R a) (S : muVal R a<a^a) (Q : ξ≤muVal R a)
    (B : p∈blockJBar R a ξ) (P : p=nuVal R a ξ+kappaVal R a*i) :
    i < ackExp a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have A := one_lt_of_eps E
  obtain ⟨u,_,M⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have U := F.lt_iff_lt.1 (M.symm.trans_lt (S.trans_eq (high_power_eq E).symm))
  rcases lt_or_ge u (diagonalExp a) with L|L
  · have L' : muVal R a<(ω:O)^edge a 1 := by rw [edge_one]; exact M.trans_lt (F L)
    exact (before_edge hR AA E Cut L' Q B P).trans (by rw [edge_one]; exact diagonal_before_ack_exp E)
  · obtain ⟨c,CP,CA,r,RA,Eq⟩ := moving_split E L U
    have C1 := (NativeMuFirstLevel.eps_limit E A.pos).add_one_lt CA
    have V : u<movingExp a (c+1) := by
      rw [Eq,moving_exp_succ]
      exact (add_lt_add_iff_left _).2 RA
    have J := moving_grid_before_threshold hR AH E (one_le_iff_pos.2 (lt_add_one c).bot_lt)
      C1 Cut (M.trans_lt (F V)) Q B P
    rw [ackExp,←moving_exp_self E]
    exact J.trans_le (by
      rw [moving_exp_form,moving_exp_form]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right C1.le _))

def DoubleGrid (R : Rows) (x q : O) : Prop := LimitCarry R x q ∧ R 2 x q

theorem double_grid_support {R : Rows} {x q : O} (J : DoubleGrid R x q) :
    ∃ D : Finset O,x∈D ∧ q∈D ∧ (∀ u∈D,x≤u ∧ u≤q) ∧
      ∀ f : O→O,IsCovering R D f→ DoubleGrid R (f x) (f q) := by
  obtain ⟨D,X,Q,B,M⟩ := limit_carry_support J.1
  exact ⟨D,X,Q,B,fun f S=>⟨M f S,S.2.2 _ X _ Q J.2⟩⟩

theorem double_grid_read {R : Rows} (hR : presents (·≤2) false R)
    {a ξ q : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0≤muVal R a) (Q : ξ≤muVal R a)
    (J : DoubleGrid R (nuVal R a ξ) q) :
    HighHost R a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have VD := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  refine ⟨AH,E,le_of_not_gt fun Small=>?_⟩
  obtain ⟨⟨s,p,t,C,S,PT,TQ,RP,RT,RQ,_⟩,RZ⟩ := J
  let v := nuVal R a ξ
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RP
  have TB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
  have QB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RZ
  obtain ⟨i,I⟩ := on_grid KP VD PB.2 (in_bar_lower PB.1)
  obtain ⟨j,J⟩ := on_grid KP VD TB.2 (in_bar_lower TB.1)
  obtain ⟨k,Kq⟩ := on_grid KP VD QB.2 (in_bar_lower QB.1)
  obtain ⟨d,Dg,DI⟩ := chain_grid hR AA E Q C
  have DI' : d < i := (mul_lt_mul_iff_right₀ KP).1
    ((add_lt_add_iff_left _).1 (Dg.symm.trans_lt (S.trans_eq I)))
  have IJ : i < j := (mul_lt_mul_iff_right₀ KP).1
    ((add_lt_add_iff_left _).1 (I.symm.trans_lt (PT.trans_eq J)))
  have JK : j < k := (mul_lt_mul_iff_right₀ KP).1
    ((add_lt_add_iff_left _).1 (J.symm.trans_lt (TQ.trans_eq Kq)))
  have I0 : diagonalExp a ≤ i := by rw [←edge_one]; exact DI.le.trans DI'.le
  have I1 := grid_before_high hR AH E Cut Small Q PB.1 I
  have GB : v+kappaVal R a*k+kappaVal R 0∈blockJBar R a ξ := by
    rw [kappaVal_zero hR,add_zero,←Kq]
    exact QB.1
  have G := (native_grid_to_residual hR AA E Q (i:=i) (j:=k) DI'.bot_lt
    (kappaVal_strictMono hR a1.pos AA) GB).1.1
  rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero,←I,←Kq] at G
  have Z := pre_ack_grid_wall_bound E I0 I1 _ (G RQ)
  exact ((mul_le_mul_right ((add_le_add (add_one_le_of_lt IJ) (le_rfl : (1:O)≤1)).trans
    (add_one_le_of_lt JK)) a)).not_gt Z

theorem reflect_double_grid {R : Rows} (hR : presents (·≤2) false R)
    {a q L : O} (H : R 1 a L) (T : q<L) (P : ∃ x,0<x ∧ DoubleGrid R x q) :
    ∃ t<a,∃ x,0<x ∧ DoubleGrid R x t := by
  obtain ⟨x,X,F⟩ := P
  obtain ⟨D,DX,DQ,B,M⟩ := double_grid_support F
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
theorem double_grid_forces_high {R : Rows} (hR : presents (·≤2) false R)
    {x q : O} (QH : q<nativeChainIndex 1) (X : 0<x) (P : DoubleGrid R x q) :
    ∃ a<q,HighHost R a := by
  have P0 := P
  obtain ⟨⟨s,p,t,C,SP,PT,TQ,_,_,_,RX⟩,_⟩ := P
  obtain ⟨y,z,w,d,e,F,DE,ES,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR QH X (show GridFan R x y z w 0 d from F)
    ((DE.trans ES).le.trans (SP.trans (PT.trans TQ)).le) RX
  let a := W.a
  let k := W.shift
  let ξ := W.ξ
  let v := nuVal R a ξ
  let L := W.local_iso
  obtain ⟨AH,E,Cut⟩ := W.phase
  obtain ⟨D,DX,DT,Bounds,Map⟩ := double_grid_support P0
  have P' : DoubleGrid R v (q-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  exact ⟨a,W.base_lt,double_grid_read hR AH E Cut W.admitted P'⟩


#print axioms raw_ack_cube
#print axioms reflect_double_grid
#print axioms double_grid_forces_high
end
end LogicUnity.CrossRepo.DotWilkenAckermannEndpointRaw
