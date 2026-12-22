import LogicUnity.CrossRepo.DotWilkenCubeOuterSuffix
import LogicUnity.CrossRepo.DotWilkenCubeOuterRoom
import LogicUnity.CrossRepo.DotWilkenCubeOuterClosed
import LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalEndpoint
import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeRead
import LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower
import LogicUnity.CrossRepo.WilkenIntervalParameters
import LogicUnity.CrossRepo.DotWilkenNonweakAgreementComplete
import LogicUnity.CrossRepo.DotWilkenFiniteOuterReadbackCoverage
import LogicUnity.CrossRepo.WilkenIntervalGammaParameters
import LogicUnity.CrossRepo.WilkenIntervalBinaryRepair
import LogicUnity.CrossRepo.DotWilkenTernaryTerminalSquare
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterArithmetic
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



open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open private local_small_grid_tail one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls


open RnTernaryVeblen (tveb sec tveb_eq_V)
open DotWilkenNonweakPhaseGrid (lowExp lowGridExp lowMode lowGrid)
open DotWilkenBridgePolyPhase (phase_power)
open WilkenInterval (finite_parameters)
open DotWilkenThirdDiagonalRoom (modeExp_pos)
open DotWilkenFinitePlanesWall (logend_one_add)
open DotWilkenBinaryPhaseGrid (binGridExp binMode binGrid)
open DotWilkenBinaryPhaseComplete (binary binary_eq)


open FiniteArityVeblen (V V_normal base_fixes)
open DotWilkenQuaternaryCubeGeometry
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ackPeak)
open DotWilkenAckermannEndpointRepaired (cube_local)
open WilkenBridgeFiniteArityNativeLower (native_finite_arity_veblen_lower)
open private erased_tail_evaluates_globally from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd


open DotWilkenQuaternaryIntervalEndpoint (nextVertex nextVertex_eq nextVertex_lt nextVertex_eps nextQ nextPeak next_native_exact)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily cube_family_eps)
open RnTernaryVeblen (F F_normal F_pos)
open DotWilkenTernaryTerminalSquare (local_squares_all)
open DotWilkenThirdDiagonalRoom (modeExp_pos)


open DotWilkenCubeOuterRaw DotWilkenCubeOuterRoom DotWilkenCubeOuterCaps DotWilkenCubeOuterClosed
open DotWilkenCubeOuterCell (qArbResid_zero)
open DotWilkenCubeOuterSuffix (qArbResid_infinite)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily cube_family_normal cube_family_eps)
open FiniteArityVeblen (Sec sec_props sec_zero V_zeros)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointRepaired (cube_local)
open DotWilkenTernaryTerminalSquare (local_squares_all)

def qOuterPlane (c δ i : O) : O := V F [1,c,δ] i
def qOuterTower (c : O) : O→O := Sec 1 cubeFamily c

theorem cubeFamily_eq_sec : cubeFamily=Sec 2 F 1 := by
  funext i
  change V F (1::List.replicate 2 0) i=Sec 2 F 1 i
  have N := sec_props 2 F_normal F_pos 1
  rw [FiniteArityVeblen.V_cons,List.length_replicate,V_zeros N.1 N.2.1]

theorem qOuterPlane_fun (c δ : O) : qOuterPlane c δ=veblenWith (qOuterTower c) δ := by
  rw [qOuterTower,cubeFamily_eq_sec]
  rfl

theorem qOuterTower_normal (c : O) : IsNormal (qOuterTower c) :=
  (sec_props 1 cube_family_normal (one_lt_of_eps (cube_family_eps 0)).pos c).1

theorem qOuterTower_pos (c : O) : 0<qOuterTower c 0 :=
  (sec_props 1 cube_family_normal (one_lt_of_eps (cube_family_eps 0)).pos c).2.1

theorem qOuterPlane_normal (c δ : O) : IsNormal (qOuterPlane c δ) := by
  rw [qOuterPlane_fun]
  exact isNormal_veblenWith (qOuterTower_normal c) δ

theorem qOuterPlane_eps (c δ i : O) : IsEps (qOuterPlane c δ i) :=
  base_fixes F_normal F_pos one_pos [c,δ] i

theorem qLogend_zero_iff {c : O} (CP : 0<c) : logend c=0↔¬IsSuccLimit c := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit c with Z|⟨d,rfl⟩|L
  · exact (CP.ne' Z).elim
  · rw [Order.succ_eq_add_one,Wilken2021.logend_add_one]
    simp only [true_iff]
    intro X
    exact ((X.add_one_lt (lt_add_one d))).false
  · exact iff_of_false (DotWilkenCubeOuterCaps.logend_pos_of_limit L).ne' (fun X=>X L)

theorem q_outer_exp_formula (a c δ : O) (CP : 0<c) :
    polyAt a [1,c] (limPart δ)+(if δ<ω ∧ ¬IsSuccLimit c then 1 else 0)+δ%ω=qArbExp c a δ := by
  have P (x : O) : polyAt a [1,c] x=outerExp a c+x := by
    simp [polyAt,outerExp,ackExp,show (2:O)=1+1 by norm_num,opow_add,opow_one,add_assoc]
  rw [P,qArbExp,qAdmOffset]
  by_cases Z : logend c=0
  · rw [if_pos Z]
    rcases lt_or_ge δ ω with D|D
    · rw [if_pos ⟨D,(qLogend_zero_iff CP).1 Z⟩,limPart_eq_zero_of_lt_omega D,add_zero,
        Ordinal.mod_eq_of_lt D,add_assoc,one_add_eq_modeExp]
    · rw [if_neg (fun H=>D.not_gt H.1),add_zero,add_assoc,limPart_add_mod,modeExp,if_neg D.not_gt]
  · rw [if_neg Z,if_neg (fun H=>Z ((qLogend_zero_iff CP).2 H.2)),add_zero,add_assoc,limPart_add_mod]

theorem q_outer_admitted {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (CP : 0<c) (H : qOuterPlane c δ i≤nativeChainIndex 1)
    (C : c<qOuterPlane c δ i) (D : δ<qOuterPlane c δ i) :
    QArbHost c R δ (qOuterPlane c δ i) := by
  let a := qOuterPlane c δ i
  have E := qOuterPlane_eps c δ i
  have B : ∀ z∈([1,c]:List O),z<a := by
    intro z Z
    simp only [List.mem_cons,List.not_mem_nil,or_false] at Z
    rcases Z with rfl|rfl
    · exact one_lt_of_eps E
    · exact C
  have L := WilkenBridgeFiniteArityNativeLower.native_finite_arity_veblen_lower hR
    ([1,c]:List O) δ i (c:=c) (by simp [lastNonzero,CP.ne']) B D H
  change (ω:O)^(polyAt a [1,c] (limPart δ)+(if δ<ω∧¬IsSuccLimit c then 1 else 0)+δ%ω)≤muVal R a at L
  rw [q_outer_exp_formula a c δ CP] at L
  exact ⟨CP,C,D,H,E,L⟩

theorem q_outer_arithmetic {c δ i : O} (CP : 0<c) (H : qOuterPlane c δ i<towerID 1)
    (C : c<qOuterPlane c δ i) (D : δ<qOuterPlane c δ i) (I : i<qOuterPlane c δ i) :
    let a := qOuterPlane c δ i
    muBase 1 a=qArbMode c a δ ∧ lambdaOp stdΩ (baseΩ a) a=a*(outerExp a c+δ)+logend i := by
  let a := qOuterPlane c δ i
  have E := qOuterPlane_eps c δ i
  have A : a<oneInf stdΩ := by simpa only [infOp,baseΩ_one] using eps_first_sector_bho_inf H.le
  have B : ∀ z∈([1,c]:List O),z<a := by
    intro z Z
    simp only [List.mem_cons,List.not_mem_nil,or_false] at Z
    rcases Z with rfl|rfl
    · exact one_lt_of_eps E
    · exact C
  obtain ⟨⟨d,DP,M⟩,L⟩ := finite_parameters (d:=(1:O)) one_pos [c] δ i A B D I
  have F : d=c := by simpa [lastNonzero,CP.ne'] using DP.symm
  subst d
  refine ⟨?_,?_⟩
  · change muBase 1 a=(ω:O)^(polyAt a [1,c] (limPart δ)+
      ((if δ<ω∧¬IsSuccLimit c then (1:ℕ) else 0):O)+δ%ω) at M
    have Z : ((if δ<ω∧¬IsSuccLimit c then (1:ℕ) else 0):O)=(if δ<ω∧¬IsSuccLimit c then (1:O) else 0) := by
      split <;> simp [*]
    rw [Z,q_outer_exp_formula a c δ CP] at M
    exact M
  · change lambdaOp stdΩ (baseΩ a) a=polyAt a [1,c,δ] 0+logend i at L
    have T : polyAt a [1,c,δ] 0=a*(outerExp a c+δ) := by
      simp [polyAt,outerExp,ackExp,show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_assoc,mul_add,add_assoc]
    rwa [T] at L

theorem q_outer_local {a c δ r : O} (E : IsEps a) (H : a≤towerID 1)
    (CP : 0<c) (C : c<a) (D : δ<a) (R : r<a) :
    LocalValue a (a*(outerExp a c+δ)+r)
      (qArbGrid c a δ+(trackingPair [] (qArbResid c δ)).total+(trackingPair [] r).total) := by
  let x := a*δ+r
  let p := a*ackExp a
  let v := a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total
  have A := one_lt_of_eps E
  have Lim := NativeMuFirstLevel.eps_limit E A.pos
  have PP : (ω:O)^(a+(a+a))=p := by
    change (ω:O)^(a+(a+a))=a*ackExp a
    rw [opow_add,opow_add,E,ackExp]
  have X : x<a*a := by
    have Y : x<a*(δ+1) := by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 R
    exact Y.trans ((isNormal_mul_right A.pos).strictMono (Lim.add_one_lt D))
  have Z : x=0→v=0 := by
    intro J
    have B := add_eq_zero_iff.1 J
    have D0 := (mul_eq_zero.1 B.1).resolve_left A.pos.ne'
    change a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total=0
    rw [D0,B.2,mul_zero,show logend (0:O)=0 by simp [logend],empty_tracking_zero_total,add_zero,add_zero]
  have T := local_squares_all E H C CP X Z (local_small_grid_tail E H D R)
  have P : a*a*c+x<p := by
    have S : a*a*c+x<a*a*(c+1) := by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 X
    exact S.trans (((isNormal_mul_right (mul_pos A.pos A.pos)).strictMono (Lim.add_one_lt C)).trans_eq
      (by rw [mul_assoc]; rfl))
  have P0 (J : a*a*c+x=0) : a*a*c+a+(trackingPair [] (logend c)).total+v=0 :=
    ((mul_pos (mul_pos A.pos A.pos) CP).not_ge (le_self_add.trans_eq J)).elim
  have Y := LocalValue.add_small PP P (cube_local E H) P0 (fun _=>T)
  have Eq : a*(outerExp a c+δ)+r=p+(a*a*c+x) := by
    rw [outerExp,mul_add,mul_add a (ackExp a),mul_assoc,add_assoc,add_assoc]
  rw [Eq]
  have Abs : a*2+a*a*c=a*a*c := by
    obtain ⟨j,J⟩ := exists_add_of_le (one_le_iff_pos.2 CP)
    have B : a*2<a*a := (isNormal_mul_right A.pos).strictMono
      ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E))
    have AP : IsPrincipal (·+·) (a*a) := by
      rw [←show (ω:O)^(a+a)=a*a by rw [opow_add,E]]
      exact isPrincipal_add_omega0_opow _
    rw [J,mul_add,mul_one,←add_assoc,AP.add_eq_right B]
  have G : a*(ackExp a+2)+a*a*c=a*outerExp a c := by
    rw [mul_add,add_assoc,Abs,outerExp,mul_add,mul_assoc]
  have Grid : a*outerExp a c+a+a*δ=qArbGrid c a δ := by
    rw [qArbGrid,qArbGridExp,←one_add_eq_modeExp,mul_add,mul_add,mul_one,←add_assoc]
  have Eqv : a*(ackExp a+2)+(a*a*c+a+(trackingPair [] (logend c)).total+v)
      =qArbGrid c a δ+(trackingPair [] (qArbResid c δ)).total+(trackingPair [] r).total := by
    have R0 : qArbResid c δ=if δ=0 then logend c else logend δ := by
      rcases eq_zero_or_pos δ with rfl|P
      · rw [qArbResid_zero,if_pos rfl]
      · rw [if_neg P.ne']
        rcases lt_or_ge δ ω with T|T
        · unfold qArbResid qAdmOffset
          split
          · rw [modeExp,if_pos T,outerInnerResid,if_neg (show δ+1≠(0:O) from (lt_add_one δ).bot_lt.ne'),finite_logend_add_one]
            obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 T
            exact (finite_logend n).symm
          · rw [outerInnerResid,if_neg P.ne']
        · rw [qArbResid_infinite T]
    rw [R0]
    simp only [←add_assoc,G]
    rcases eq_zero_or_pos δ with J|J
    · rw [J] at Grid
      rw [J,if_pos rfl]
      have V : v=(trackingPair [] r).total := by
        change a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total=_
        rw [J,mul_zero,show logend (0:O)=0 by simp [logend],empty_tracking_zero_total,add_zero,zero_add]
      rw [mul_zero,add_zero] at Grid
      rw [V,Grid]
      simp only [Pair.total,add_assoc]
    · rw [if_neg J.ne']
      have L := trackingPair_empty_total_lt_eps_of_le_BHO E H _ ((Wilken2021.logend_le_self c).trans_lt C)
      have Abs : (trackingPair [] (logend c)).total+a*δ=a*δ := by
        obtain ⟨z,J⟩ := exists_add_of_le (one_le_iff_pos.2 J)
        rw [J,mul_add,mul_one,←add_assoc,(principal_of_eps E).add_eq_right L]
      calc
        _ = (a*outerExp a c+a+((trackingPair [] (logend c)).total+a*δ))+
            (trackingPair [] (logend δ)).total+(trackingPair [] r).total := by simp only [v,add_assoc]
        _ = _ := by rw [Abs,Grid]; simp only [Pair.total,add_assoc]
  exact Eqv ▸ Y

theorem q_outer_repaired_wall {c δ i : O} (CP : 0<c) (H : qOuterPlane c δ i<towerID 1)
    (C : c<qOuterPlane c δ i) (D : δ<qOuterPlane c δ i) (I : i<qOuterPlane c δ i) :
    let a := qOuterPlane c δ i
    muBase 1 a=qArbMode c a δ ∧
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+qArbGrid c a δ+
      (trackingPair [] (qArbResid c δ)).total+(trackingPair [] (logend i)).total := by
  let a := qOuterPlane c δ i
  have E := qOuterPlane_eps c δ i
  obtain ⟨M,L⟩ := q_outer_arithmetic CP H C D I
  have P : 1<muBase 1 a := by
    rw [M,qArbMode,qArbExp,outerExp]
    exact one_lt_opow.2 ⟨one_lt_omega0,((mul_pos (one_lt_of_eps E).pos CP).trans_le le_add_self |>.trans_le le_self_add).ne'⟩
  refine ⟨M,?_⟩
  change (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+qArbGrid c a δ+
    (trackingPair [] (qArbResid c δ)).total+(trackingPair [] (logend i)).total
  rw [add_assoc,add_assoc]
  apply wall_of_local E H P
  intro s S X
  simpa only [add_assoc] using q_outer_local E H.le CP C D ((Wilken2021.logend_le_self _).trans_lt I) s S (X.trans L)

#print axioms q_outer_admitted
#print axioms q_outer_arithmetic
#print axioms q_outer_repaired_wall
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterArithmetic
