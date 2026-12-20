import LogicUnity.CrossRepo.WilkenLocationEndpoint

/-!
# The arithmetic sections at ω+n and their polynomial blocks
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

def tower (n : ℕ) := Sec 1 RnTernaryVeblen.F (ω+(n:O))

def plane (n : ℕ) (δ i : O) := veblenWith (tower n) δ i

def vertex (n : ℕ) := plane n 0 0

theorem tower_normal (n : ℕ) : IsNormal (tower n) :=
  (sec_props 1 (isNormal_opow one_lt_omega0) (by simp) (ω+(n:O))).1

theorem plane_normal (n : ℕ) (δ : O) : IsNormal (plane n δ) :=
  isNormal_veblenWith (tower_normal n) δ

theorem plane_V (n : ℕ) (δ i : O) : plane n δ i=V (ω^·) [ω+(n:O),δ] i := by
  simp [plane,tower,V,FiniteArityVeblen.sec_zero_len]

theorem plane_eps (n : ℕ) (δ i : O) : IsEps (plane n δ i) := by
  rw [plane_V]
  exact base_fixes (isNormal_opow one_lt_omega0) (by simp) (omega0_pos.trans_le le_self_add) [δ] i

theorem vertex_eps (n : ℕ) : IsEps (vertex n) := plane_eps n _ _

theorem vertex_second : vertex (1+1)=second := by
  rw [vertex,plane_V,Nat.cast_add,Nat.cast_one,←add_assoc,second]

theorem small_coeff {a : O} (E : IsEps a) (n : ℕ) : ω+(n:O)<a :=
  (principal_of_eps E) (omega_lt_epsilon E) ((natCast_lt_omega0 n).trans (omega_lt_epsilon E))

theorem vertex_svo (n : ℕ) : vertex n<smallVeblenOrdinal := by
  rw [vertex,plane_V]
  apply V_lt_svo
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact small_coeff svo_isEps n
    · exact omega0_pos.trans omega_lt_svo
  · exact omega0_pos.trans omega_lt_svo

theorem vertex_lt (n : ℕ) : vertex n<nativeChainIndex 1 := by
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact (vertex_svo n).trans (svo_lt_bigTheta_std_two_three_zero.trans
    bigTheta_std_two_three_zero_lt_thetaSup)

theorem plane_base (n : ℕ) (δ : O) : δ≤plane n δ 0 :=
  (isNormal_veblenWith_zero (tower_normal n)
    (sec_props 1 (isNormal_opow one_lt_omega0) (by simp) (ω+(n:O))).2.1).strictMono.id_le δ

def planeBlock (n : ℕ) (δ : O) (D : δ<Ω) : Block where
  coeffs := [ω+(n:O),δ]
  arg := Ω*(Ω*(ω+(n:O))+δ)
  f := plane n δ
  bound := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact (small_coeff svo_isEps n).trans (svo_lt_oneInf.trans (oneInf_lt stdLadder))
    · exact D
  nonzero := ⟨ω+(n:O),by simp,(omega0_pos.trans_le le_self_add).ne'⟩
  dvd := dvd_mul_right _ _
  eq_poly := by
    intro i
    simp [poly_cons,poly_allzero,opow_one,mul_assoc,mul_add,add_assoc]
  eq_V := plane_V n δ
  normal := plane_normal n δ
  eps := plane_eps n δ

theorem plane_data {n : ℕ} {δ i : O} (B : plane n δ i<Ω)
    (D : δ<plane n δ i) (I : i<plane n δ i) :
    let a := plane n δ i
    argD stdΩ a=Ω*(Ω*(ω+(n:O))+δ) ∧ zetaDeg stdΩ a=logend i := by
  refine (planeBlock n δ (D.trans B)).zeta_and_arg_above B ?_ ?_ I
  · change ∀ c∈([ω+(n:O),δ] : List O),c≤plane n δ 0
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact (small_coeff (plane_eps _ _ _) n).le
    · exact plane_base n _
  · change ∀ c∈([ω+(n:O),δ] : List O),c<plane n δ i
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact small_coeff (plane_eps _ _ _) n
    · exact D

#print axioms tower_normal
#print axioms plane_normal
#print axioms plane_V
#print axioms plane_eps
#print axioms vertex_eps
#print axioms vertex_second
#print axioms small_coeff
#print axioms vertex_svo
#print axioms vertex_lt
#print axioms plane_base
#print axioms plane_data
end
end LogicUnity.CrossRepo.WilkenLocation
