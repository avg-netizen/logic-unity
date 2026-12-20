import LogicUnity.CrossRepo.WilkenLocationLandmarks
import LogicUnity.CrossRepo.WilkenLocationInfinite
import LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu

/-!
# All first hosts before the next diagonal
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
noncomputable section
set_option maxHeartbeats 6000000

/-- The next derivative zero, φ(ω+2,0,0). -/
def second : O := V (ω^·) [ω+1+1,0] 0

theorem second_deriv : second = deriv (fun δ=>postBranch δ 0) 0 := by
  have H : Sec 1 RnTernaryVeblen.F (ω+1+1) = deriv (fun δ=>postBranch δ 0) := by
    rw [sec_eq_rangeHierarchy,LogicUnity.Lanes.AstraA6.rangeHierarchy_succ,←sec_eq_rangeHierarchy]
    rfl
  rw [←H]
  simp [second,V,FiniteArityVeblen.sec_zero_len,veblenWith_zero]

theorem second_fp : postBranch second 0=second := by
  rw [second_deriv]
  exact deriv_fp section_normal 0

theorem second_eps : IsEps second := by
  have J := post_eps second 0
  rwa [second_fp] at J

theorem eps_after_two {a : O} (E : IsEps a) : (ω:O)+1+1<a := by
  have L := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  exact L.add_one_lt (L.add_one_lt (omega_lt_epsilon E))

theorem second_svo : second < smallVeblenOrdinal := by
  apply V_lt_svo
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact eps_after_two svo_isEps
    · exact omega0_pos.trans omega_lt_svo
  · exact omega0_pos.trans omega_lt_svo

theorem second_bound : second<nativeChainIndex 1 := by
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact second_svo.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem proper {a : O} (B : a<second) : a<postBranch a 0 := by
  refine (section_normal.strictMono.id_le a).lt_of_ne fun J=>?_
  obtain ⟨i,I⟩ := (mem_range_deriv section_normal).2 (show postBranch a 0=a from J.symm)
  exact B.not_ge (second_deriv.trans_le (((isNormal_deriv _).monotone zero_le).trans_eq I))

theorem landmark_lt {δ : O} (D : δ<second) : postBranch δ 0<second :=
  (section_normal.strictMono D).trans_eq second_fp

theorem locate {R : Rows} (hR : presents (·≤2) false R) {δ : O} (D : δ<second) :
    IsLeast {a | Host R δ a} (postBranch δ 0) :=
  first_host hR (tested hR (D.trans (second_bound.trans (nativeChainIndex_lt_A 1))).le)
    ((landmark_lt D).trans second_bound) (fun _ B _ => proper (B.trans_lt (landmark_lt D)))

theorem transfinite_location {R : Rows} (hR : presents (·≤2) false R)
    {δ : O} (W : ω≤δ) (D : δ<second) :
    IsLeast {a | PostTransfiniteHost R δ a} (postTransfiniteLandmark δ) := by
  simpa only [Host,mode_infinite _ W,post_eq_V,postTransfiniteLandmark,PostTransfiniteHost]
    using locate hR D

theorem transfinite_exact {R : Rows} (hR : presents (·≤2) false R)
    {δ : O} (W : ω≤δ) (D : δ<second) :
    let a := postTransfiniteLandmark δ
    muVal R a=postMixedIndex a δ ∧ muVal R a=muBase 1 a ∧
      lhVal a=nuVal R a (postMixedIndex a δ)+a*postMixedExp a δ+lhVal (logend δ) := by
  obtain ⟨a,L,_,Q,U⟩ := post_transfinite_global_first_host_exact hR W (D.trans second_bound)
  have Z := L.unique (transfinite_location hR W D)
  rw [Z] at Q U
  refine ⟨Q,Q.trans ?_,U⟩
  have B := ((landmark_lt D).trans second_svo).trans svo_lt_oneInf
  have P := repaired_post_branch B (proper D) (one_lt_of_eps (post_eps δ 0)).pos
  rw [mode_infinite _ W,post_eq_V] at P
  exact P.symm

#print axioms second_deriv
#print axioms second_fp
#print axioms second_eps
#print axioms eps_after_two
#print axioms second_svo
#print axioms second_bound
#print axioms proper
#print axioms landmark_lt
#print axioms locate
#print axioms transfinite_location
#print axioms transfinite_exact
end
end LogicUnity.CrossRepo.WilkenLocation
