import LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower
import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeFull
import LogicUnity.CrossRepo.DotWilkenAckermannFirstArithmetic
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalPositive
open DotWilkenAckermannFirstArithmetic DotWilkenAckermannFirstForward DotWilkenAckermannFirstLocation
open DotWilkenThirdDiagonalLocation DotWilkenThirdDiagonalBoundary
open DotWilkenThirdDiagonalRoom
open DeepTermCompare7 (sec_limit_range)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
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



open private one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
open DotWilkenQuaternaryCubeLocation (all_diagonal_iff cubeFamily_eq_deriv)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily)
open DotWilkenAckermannFirstCoverage (finite_outer_mode tower_limit_membership highest_inner)

theorem native_diagonal_arith {R : Rows} (hR : presents (·≤2) false R)
    (b : O) (B : b≤nativeChainIndex 1) (H : b∈nativeThreshold R 0) :
    b∈Set.range (WilkenLocation.tower 1) := by
  rw [tower_one]
  exact (all_diagonal_iff hR B).1 (threshold_zero_iff.1 H)

theorem all_positive_forward {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (B : a≤nativeChainIndex 1) (H : ArbHost c R δ a) :
    a∈Set.range (ternaryPlane c δ) := by
  rcases lt_or_ge c ω with W|W
  · obtain ⟨n,rfl⟩ := lt_omega0.1 W
    cases n with
    | zero => exact (lt_irrefl _ (show (0:O) < (↑(0:ℕ):O) from H.1)).elim
    | succ n =>
      have M := H.2.2.2.2.2
      rw [finite_outer_mode] at M
      exact forward_bands hR (nativeChainIndex_lt_A 1)
        (native_diagonal_arith hR) n δ a B ⟨H.2.2.1,H.2.2.2.1,H.2.2.2.2.1,M⟩
  · exact all_ternary_modes_forward hR (nativeChainIndex_lt_A 1) (native_diagonal_arith hR) W B H

theorem exact_positive_ternary_coordinate {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (CP : 0<c) (B : ternaryPlane c δ i<nativeChainIndex 1)
    (C : c<ternaryPlane c δ i) (D : δ<ternaryPlane c δ i) (I : i<ternaryPlane c δ i) :
    let a := ternaryPlane c δ i
    GridAgreement R a ∧ muVal R a=arbMode c a δ := by
  let a := ternaryPlane c δ i
  have AH := B
  have E := ternaryPlane_eps c δ i
  have A0 : a<oneInf stdΩ := (B.trans_eq HeightChainUpper.host).trans (towerID_lt_W 1)
  have M := ternaryPlane_mu A0 CP C D I
  have L := M.symm.trans_le (muBase_le_muVal_of_lt_BHO hR (AH.trans_eq HeightChainUpper.host) E)
  have U : muVal R a≤arbMode c a δ := le_of_not_gt fun Bad=>by
    have Q := (arbMode_next hR (c:=c) (δ:=δ) AH.le E).2 Bad
    have D1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
    have H : ArbHost c R (δ+1) a := ⟨CP,C,D1,AH.le,E,Q⟩
    have Fix := (veblen_mode_next (ternary_tower_normal c) δ a).1
      (all_positive_forward hR B.le H)
    exact I.ne ((ternaryPlane_normal c δ).strictMono.injective Fix.symm)
  have Q := U.antisymm L
  exact ⟨grid_of_cap hR AH E (Q.trans M.symm),Q⟩


theorem all_positive_host_iff {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (B : a<nativeChainIndex 1) (CP : 0<c) (C : c<a) (D : δ<a) :
    ArbHost c R δ a ↔ a∈Set.range (ternaryPlane c δ) := by
  refine ⟨all_positive_forward hR B.le,?_⟩
  rintro ⟨i,rfl⟩
  have E := ternaryPlane_eps c δ i
  let a := ternaryPlane c δ i
  let d := ω+c
  have DA : d<a := ternaryPlane_coeff C
  have P : 0<d := omega0_pos.trans_le le_self_add
  have Eq : a=V (ω^·) ([d]++[δ]) i := ternaryPlane_V c δ i
  have L := WilkenBridgeFiniteArityNativeLower.native_finite_arity_veblen_lower hR [d] δ i
    (c:=d) (by simp [lastNonzero,P.ne'])
    (by intro x X; rcases List.mem_singleton.1 X with rfl; exact Eq ▸ DA)
    (Eq ▸ D) (Eq ▸ B.le)
  rw [←Eq] at L
  have Pa (x : O) : polyAt a [d] x=movingExp a c+x := by simp [polyAt,opow_one,movingExp,d]
  change (ω:O)^(polyAt a [d] (limPart δ)+
    (if δ<ω ∧ ¬IsSuccLimit d then 1 else 0)+δ%ω)≤muVal R a at L
  simp only [Pa,d,←logend_zero_iff_not_limit CP] at L
  refine ⟨CP,C,D,B.le,E,?_⟩
  change arbMode c a δ≤muVal R a
  rw [arbMode,arbExp,admOffset]
  by_cases Z : logend c=0
  · rw [if_pos Z]
    rcases lt_or_ge δ ω with X|X
    · rw [if_pos ⟨X,Z⟩,limPart_eq_zero_of_lt_omega X,Ordinal.mod_eq_of_lt X,add_zero,add_assoc,
        one_add_eq_modeExp] at L
      exact L
    · rw [if_neg (fun H=>X.not_gt H.1),add_zero,add_assoc,limPart_add_mod] at L
      rw [modeExp,if_neg X.not_gt]
      exact L
  · rw [if_neg Z]
    rw [if_neg (fun H=>Z H.2),add_zero,add_assoc,limPart_add_mod] at L
    exact L

theorem highest_outer_of_not_cube {a c : O} (B : a∉Set.range cubeFamily) (E : IsEps a) (C : c<a)
    (H : a∈Set.range (ternaryTower c)) :
    ∃ d,c≤d ∧ d<a ∧ a∈Set.range (ternaryTower d) ∧ a∉Set.range (ternaryTower (d+1)) := by
  have F : a∉Set.range (ternaryTower a) := by
    rintro ⟨j,J⟩
    have N := RnSmallVeblenOrdinal.sec_diag_normal 1 (isNormal_opow one_lt_omega0) (by simp)
    have AQ : (fun x : O=>Sec 1 (ω^·) x 0) a≤a := by
      have I := ((ternary_tower_normal a).monotone zero_le).trans_eq J
      rwa [ternaryTower,omega_add_eps E] at I
    have X := (mem_range_deriv N).2 (AQ.antisymm (N.strictMono.id_le _))
    exact B (cubeFamily_eq_deriv.symm ▸ X)
  let Z := {d : O | c≤d ∧ a∉Set.range (ternaryTower d)}
  let d := sInf Z
  have L : IsLeast Z d := isLeast_csInf ⟨a,C.le,F⟩
  have DA : d≤a := L.2 ⟨C.le,F⟩
  obtain ⟨CD,ND⟩ := L.1
  have JD : c<d := CD.lt_of_ne (fun Q=>ND (Q ▸ H))
  have J (e : O) (ED : e<d) (CE : c≤e) : a∈Set.range (ternaryTower e) :=
    Classical.byContradiction (fun F=>ED.not_ge (L.2 ⟨CE,F⟩))
  rcases Ordinal.zero_or_succ_or_isSuccLimit d with Z|⟨k,D⟩|Lim
  · exact (not_lt_zero (Z ▸ JD)).elim
  · have X : k<d := (Order.lt_succ k).trans_eq D
    have Y : c≤k := Order.lt_succ_iff.1 (JD.trans_eq D.symm)
    exact ⟨k,Y,X.trans_le DA,J k X Y,(show k+1=d by rwa [←Order.succ_eq_add_one]) ▸ ND⟩
  · exact (ND (tower_limit_membership Lim JD J)).elim


#print axioms all_positive_forward
#print axioms exact_positive_ternary_coordinate
#print axioms highest_outer_of_not_cube
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalPositive
