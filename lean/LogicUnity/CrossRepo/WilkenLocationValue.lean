import LogicUnity.CrossRepo.WilkenLocationSum

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.WilkenLocation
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
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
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

theorem edge_local {a x v : O} (E : IsEps a) (H : a≤towerID 1)
    (X : x<a*a) (Z : x=0→v=0) (Y : 0<x→LocalValue a x v) (n : ℕ) :
    LocalValue a (a*edge a (n+1)+x) (a*(edge a (n+1)+1)+v) := by
  let p := a*(a*ω)
  let q := a*a*((n:O)+1)
  have Q : IsPrincipal (·+·) (a*a) := (square_principal E) ▸ isPrincipal_add_omega0_opow (a+a)
  have Abs : a+1+q=q := by
    have J : (1:O)+(n:O)=(n:O)+1 := by exact_mod_cast (by omega : 1+n=n+1)
    unfold q
    rw [←J,mul_add,mul_one,←add_assoc,Q.add_eq_right (square_gap E)]
  have B : (ω:O)^(a+(a+1))=p := by rw [opow_add,opow_add_one,show (ω:O)^a=a from E]
  have L : LocalValue a p (p+(a+1)) :=
    fun s S A=>congrArg Pair.total (base_grid_pair E H s S A)
  have U : q+x<p := (repeated_short X n).trans_eq (mul_assoc a a ω)
  have P : 0<q+x := (mul_pos X.bot_lt (lt_add_one (n:O)).bot_lt).trans_le le_self_add
  have M := LocalValue.head B P (add_small_lt_omega_mul U) L (local_squares E H X Z Y n)
  have F : a*edge a (n+1)=p+q := by
    simp only [edge,cutExp,Nat.cast_succ,mul_add a (a*ω),p,q,mul_assoc]
  change LocalValue a (p+(q+x)) (p+(a+1)+(q+a+v)) at M
  rw [add_assoc p (a+1),←add_assoc (a+1) _ v,←add_assoc (a+1) _ a,Abs] at M
  rw [mul_add_one a (edge a (n+1)),F]
  simpa only [add_assoc] using M

theorem vertex_wall (n : ℕ) :
    let a := vertex (n+1)
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+a*(edge a (n+1)+1) := by
  intro a
  have E := vertex_eps (n+1)
  have H := (vertex_lt (n+1)).trans_eq HeightChainUpper.host
  have Lo : 1<muBase 1 a := by
    rw [vertex_cap]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one _).bot_lt.ne'⟩
  apply wall_of_local E H Lo
  have X : 0<a*a := mul_pos (one_lt_of_eps E).pos (one_lt_of_eps E).pos
  have L := edge_local E H.le X (fun _=>rfl : (0:O)=0→(0:O)=0)
    (fun h=>(lt_irrefl _ h).elim) n
  rw [add_zero,add_zero] at L
  exact fun s S Y=>L s S (Y.trans (vertex_lambda n))

#print axioms edge_local
#print axioms vertex_wall
end
end LogicUnity.CrossRepo.WilkenLocation
