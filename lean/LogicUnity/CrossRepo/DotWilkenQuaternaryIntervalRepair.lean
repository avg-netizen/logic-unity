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

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalRepair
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

def cubePhase (δ i : O) : O := V F [1,0,δ] i

theorem cubePhase_eq (δ i : O) : cubePhase δ i=veblenWith cubeFamily δ i := by
  change veblenWith (FiniteArityVeblen.Sec 1 (FiniteArityVeblen.Sec 2 F 1) 0) δ i=_
  have Eq : FiniteArityVeblen.Sec 1 (FiniteArityVeblen.Sec 2 F 1) 0=cubeFamily := by
    calc
      _ = veblenWith (FiniteArityVeblen.Sec 1 (FiniteArityVeblen.Sec 2 F 1) 0) 0 := by rw [veblenWith_zero]
      _ = _ := rfl
  rw [Eq]

theorem cubePhase_eps (δ i : O) : IsEps (cubePhase δ i) :=
  base_fixes F_normal F_pos one_pos [0,δ] i

def cubeMode (a δ : O) : O := (ω:O)^(ackExp a+modeExp δ)
def cubeGrid (a δ : O) : O := a*(ackExp a+2+δ)

theorem cubePhase_arithmetic {δ i : O} (B : cubePhase δ i<towerID 1)
    (D : δ<cubePhase δ i) (I : i<cubePhase δ i) :
    let a := cubePhase δ i
    muBase 1 a=cubeMode a δ ∧ lambdaOp stdΩ (baseΩ a) a=a*(ackExp a+δ)+logend i := by
  let a := cubePhase δ i
  have E := cubePhase_eps δ i
  have C : ∀ c∈([1,0]:List O),c<a := by
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl
    · exact one_lt_of_eps E
    · exact (one_lt_of_eps E).pos
  have H : a<oneInf stdΩ := by simpa only [infOp,baseΩ_one] using eps_first_sector_bho_inf B.le
  obtain ⟨⟨c,Cc,M⟩,L⟩ := finite_parameters (d:=(1:O)) one_pos [0] δ i H C D I
  have S : c=(1:O) := by simpa [lastNonzero] using Cc.symm
  subst c
  have NL : ¬IsSuccLimit (1:O) := fun Q=>one_lt_omega0.not_ge (omega0_le_of_isSuccLimit Q)
  have P (x : O) : polyAt a [1,0] x=ackExp a+x := by
    simp [polyAt,ackExp,opow_add_one,opow_one]
  refine ⟨?_,?_⟩
  · change muBase 1 a=(ω:O)^(polyAt a [1,0] (limPart δ)+
      ((if δ<ω ∧ ¬IsSuccLimit (1:O) then (1:ℕ) else 0):O)+δ%ω) at M
    rw [P] at M
    change muBase 1 a=cubeMode a δ
    rw [cubeMode]
    rcases lt_or_ge δ ω with L|L
    · rw [if_pos ⟨L,NL⟩,limPart_eq_zero_of_lt_omega L,add_zero,Nat.cast_one,
        Ordinal.mod_eq_of_lt L,add_assoc,one_add_eq_modeExp] at M
      exact M
    · rw [if_neg (fun X=>L.not_gt X.1),add_zero,add_assoc,limPart_add_mod] at M
      rw [modeExp,if_neg L.not_gt]
      exact M
  · change lambdaOp stdΩ (baseΩ a) a=polyAt a [1,0,δ] 0+logend i at L
    have T : polyAt a [1,0,δ] 0=a*(ackExp a+δ) := by
      simp [polyAt,ackExp,show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_assoc,mul_add]
    rwa [T] at L

theorem cubePhase_local {a δ r : O} (E : IsEps a) (H : a≤towerID 1) (D : δ<a) (R : r<a) :
    LocalValue a (a*(ackExp a+δ)+r)
      (cubeGrid a δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total) := by
  let x := a*δ+r
  let p := a*ackExp a
  let v := a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total
  have A := one_lt_of_eps E
  have PP : (ω:O)^(a+(a+a))=p := by
    change (ω:O)^(a+(a+a))=a*ackExp a
    rw [opow_add,opow_add,E,ackExp]
  have X : x<p := by
    have Y : x<a*(δ+1) := by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 R
    have J := (NativeMuFirstLevel.eps_limit E A.pos).add_one_lt D
    exact (Y.trans ((isNormal_mul_right A.pos).strictMono J)).trans_le
      (mul_le_mul_right (Ordinal.le_mul_left a A.pos) a)
  have Z : x=0→v=0 := by
    intro J
    have B := add_eq_zero_iff.1 J
    have D0 := (mul_eq_zero.1 B.1).resolve_left A.pos.ne'
    change a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total=0
    rw [D0,B.2,mul_zero,show logend (0:O)=0 by simp [logend],empty_tracking_zero_total,add_zero,add_zero]
  have Y := LocalValue.add_small PP X (cube_local E H) Z (local_small_grid_tail E H D R)
  have Eq : a*(ackExp a+δ)+r=p+x := by rw [mul_add,add_assoc]
  rw [Eq]
  change LocalValue a (p+x) (a*(ackExp a+2)+v) at Y
  have Q : a*(ackExp a+2)+a*δ=cubeGrid a δ := (mul_add a (ackExp a+2) δ).symm
  simp only [v,←add_assoc] at Y
  rw [Q] at Y
  simpa only [Pair.total,add_assoc] using Y

theorem cubePhase_wall {δ i : O} (B : cubePhase δ i<towerID 1)
    (D : δ<cubePhase δ i) (I : i<cubePhase δ i) :
    let a := cubePhase δ i
    muBase 1 a=cubeMode a δ ∧
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+cubeGrid a δ+
      (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total := by
  let a := cubePhase δ i
  have E := cubePhase_eps δ i
  obtain ⟨M,L⟩ := cubePhase_arithmetic B D I
  have P : 1<muBase 1 a := by
    rw [M,cubeMode]
    exact one_lt_opow.2 ⟨one_lt_omega0,((modeExp_pos δ).trans_le le_add_self).ne'⟩
  refine ⟨M,?_⟩
  change (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+cubeGrid a δ+
    (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total
  rw [add_assoc,add_assoc]
  apply wall_of_local E B P
  intro s S X
  simpa only [add_assoc] using cubePhase_local E B.le D ((Wilken2021.logend_le_self _).trans_lt I) s S (X.trans L)

theorem next_repaired_exact :
    muBase 1 nextVertex=nextQ nextVertex ∧
    (trackingPair [] nextVertex).total=fixedOps.nu [nextVertex] (muBase 1 nextVertex)+
      nextVertex*(ackExp nextVertex+3) := by
  have E := nextVertex_eps
  have B := nextVertex_lt.trans_eq HeightChainUpper.host
  have X : nextVertex=cubePhase 1 0 := nextVertex_eq
  obtain ⟨M,W⟩ := cubePhase_wall (δ:=(1:O)) (i:=(0:O)) (X ▸ B) (X ▸ one_lt_of_eps E) (X ▸ (one_lt_of_eps E).pos)
  rw [←X] at M W
  change muBase 1 nextVertex=cubeMode nextVertex 1 at M
  refine ⟨?_,?_⟩
  · simpa [cubeMode,nextQ,modeExp,one_lt_omega0,one_add_one_eq_two] using M
  · have Z : logend (1:O)=0 := by simpa using finite_logend 1
    rw [Z,show logend (0:O)=0 by simp [logend],empty_tracking_zero_total,add_zero,add_zero,
      cubeGrid,add_assoc,show (2:O)+1=3 by norm_num] at W
    exact W

theorem next_endpoint_agreement {R : Rows} (hR : presents (·≤2) false R) :
    Agreement R nextVertex := by
  obtain ⟨N,H⟩ := next_native_exact hR
  obtain ⟨M,W⟩ := next_repaired_exact
  have G := grid_of_cap hR nextVertex_lt nextVertex_eps (N.trans M.symm)
  have V := G.2.2 (nextQ nextVertex) N.ge
  refine ⟨G.1,G.2.1,G.2.2,?_⟩
  rw [H,W,nextPeak,V,M]

#print axioms cubePhase_arithmetic
#print axioms cubePhase_wall
#print axioms next_endpoint_agreement
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalRepair
