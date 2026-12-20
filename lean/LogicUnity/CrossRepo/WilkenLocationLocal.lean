import LogicUnity.CrossRepo.WilkenLocationLambda

/-!
# Global tracking totals and the two residuals of a post-diagonal cap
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
noncomputable section
set_option maxHeartbeats 6000000

theorem wall_of_local {a r : O} (E : IsEps a) (H : a<towerID 1)
    (Lo : 1<muBase 1 a)
    (read : ∀ s : State primaryBlock, s.stack= .push .unit a →
      s.x=lambdaOp stdΩ (baseΩ a) a → (localCountableFix s).total=r) :
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+r := by
  have W0 := eps_first_sector_bho_inf H.le
  let T := singletonScope a E W0
  let l := lambdaOp stdΩ (baseΩ a) a
  have Cap : T.stack.cap=l := by rw [show T.stack.cap=lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a from rfl,
    DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
  have inside : l < infOp a := by
    simpa only [l,baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) W0
  let s : State primaryBlock := ⟨T.stack,l,T.legal,Cap.ge,inside⟩
  have F := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] l=localCountableFix s at F
  have R := read s rfl rfl
  have U := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H
  have V := repaired_principal_nu_next_epsilon E H.le (muBase_principal 1 a) Lo le_rfl
    U.le T (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E W0)
  have AB : a+a*muBase 1 a=a*muBase 1 a := by
    rw [←show a*(1+muBase 1 a)=a+a*muBase 1 a by rw [mul_add,mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  rw [global_epsilon_wall_formula E W0 Lo,first_sector_epsilon_grid_identity E H.le,V,
    ←add_assoc,AB,show lambdaOp stdΩ (baseΩ a) a=l from rfl,F,R]

theorem nat_log (n : ℕ) : logend (n:O)=0 := by
  cases n with
  | zero => simp [logend]
  | succ n =>
    rw [Nat.cast_succ,DotWilkenBridgeFiniteBranchWallsArithmetic.finite_logend_add_one]

theorem interior_local {a δ r : O} (E : IsEps a) (AH : a≤towerID 1)
    (D : δ<a) (RA : r<a)
    (s : State primaryBlock) (S : s.stack= .push .unit a)
    (X : s.x=a*(diagonalExp a+δ)+r) :
    (localCountableFix s).total=baseGrid a δ+(trackingPair [] (logend δ)).total+
      (trackingPair [] r).total := by
  rcases lt_or_ge δ ω with h|h
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
    rw [baseGrid,indexExp_finite,nat_log,empty_tracking_zero_total,add_zero]
    exact repaired_post_finite_grid_total E AH n RA s S X
  rw [baseGrid,indexExp,modeExp,if_neg h.not_gt]
  exact repaired_post_transfinite_grid_total_uncond E AH h D RA s S X

theorem interior_wall {δ i : O} (B : postBranch δ i<second) (I : i<postBranch δ i) :
    let a := postBranch δ i
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+baseGrid a δ+
      (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total := by
  intro a
  have D := interior_coeff B
  have E := post_eps δ i
  have H : a<towerID 1 := (B.trans second_bound).trans_eq HeightChainUpper.host
  have L : 1<muBase 1 a := by
    rw [repaired_post_branch ((B.trans second_svo).trans svo_lt_oneInf) D I,mode]
    exact one_lt_opow.2 ⟨one_lt_omega0,((one_lt_of_eps E).pos.trans_le
      ((show a≤diagonalExp a from le_add_self).trans le_self_add)).ne'⟩
  rw [add_assoc,add_assoc]
  apply wall_of_local E H L
  intro s S X
  rw [←add_assoc]
  exact interior_local E H.le D ((logend_le_self i).trans_lt I) s S
    (X.trans (interior_lambda B I))

#print axioms wall_of_local
#print axioms nat_log
#print axioms interior_local
#print axioms interior_wall
end
end LogicUnity.CrossRepo.WilkenLocation
