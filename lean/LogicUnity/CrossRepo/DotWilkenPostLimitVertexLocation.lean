import LogicUnity.CrossRepo.DotWilkenPostLimitVertexForward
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

namespace LogicUnity.CrossRepo.DotWilkenPostLimitVertexLocation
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




def postLimitVertex : O := V (ω^·) [ω+ω+1,0] 0
def limitTower : O→O := Sec 1 (ω^·) (ω+ω)

theorem limitTower_normal : IsNormal limitTower :=
  RnSmallVeblenOrdinal.sec_normal 1 (isNormal_opow one_lt_omega0) (by simp) _

theorem limitTower_zero : 0<limitTower 0 :=
  RnSmallVeblenOrdinal.sec_pos 1 (isNormal_opow one_lt_omega0) (by simp) _

theorem limitTower_at_succ :
    Sec 1 (ω^·) (ω+ω+1)=deriv (fun d=>veblenWith limitTower d 0) := by
  rw [RnSmallVeblenOrdinal.sec_succ_eq 0 (isNormal_opow one_lt_omega0) (by simp)]
  rfl

theorem postLimitVertex_eq : postLimitVertex=Sec 1 (ω^·) (ω+ω+1) 0 := by
  simp [postLimitVertex,V,sec_zero_len,veblenWith_zero]

theorem postLimitVertex_eps : IsEps postLimitVertex :=
  base_fixes (isNormal_opow one_lt_omega0) (by simp) (lt_add_one (ω+ω)).bot_lt [0] 0

theorem postLimitVertex_svo : postLimitVertex<smallVeblenOrdinal := by
  apply V_lt_svo
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact (NativeMuFirstLevel.eps_limit svo_isEps (one_lt_of_eps svo_isEps).pos).add_one_lt
        (double_omega_below_epsilon svo_isEps)
    · exact (one_lt_of_eps svo_isEps).pos
  · exact (one_lt_of_eps svo_isEps).pos

theorem postLimitVertex_lt : postLimitVertex<nativeChainIndex 1 := by
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact postLimitVertex_svo.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem postLimitVertex_mu : muBase 1 postLimitVertex=postLimitVertex^(ω+ω+1)*ω := by
  have E := postLimitVertex_eps
  have B := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt (double_omega_below_epsilon E)
  have L : ¬IsSuccLimit (ω+ω+1) := fun H=>((H.add_one_lt (lt_add_one (ω+ω))).not_ge le_rfl)
  simpa only [postLimitVertex,zero_add,opow_one] using
    ternary_veblen_wilken_mu_succ_finite (lt_add_one (ω+ω)).bot_lt L omega0_pos
      (postLimitVertex_svo.trans svo_lt_oneInf) B (one_lt_of_eps E).pos

theorem postLimitVertex_native {R : Rows} (hR : presents (·≤2) false R) :
    OuterHost (ω+1) R postLimitVertex := by
  have E := postLimitVertex_eps
  refine ⟨(lt_add_one ω).bot_lt,(NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt
    ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E)),postLimitVertex_lt.le,E,?_⟩
  rw [moving_threshold E,←add_assoc]
  exact (mul_one _).symm.le.trans ((mul_le_mul_right one_lt_omega0.le _).trans
    (postLimitVertex_mu.symm.trans_le (muBase_le_muVal_of_lt_BHO hR
      (postLimitVertex_lt.trans_eq HeightChainUpper.host) E)))

theorem moving_omega_eq_limit (a : O) : movingExp a ω=limitEdge a := rfl

theorem continue_before_post_limit {R : Rows} (hR : presents (·≤2) false R)
    {B : O} (BH : B<nativeChainIndex 1)
    (Small : ∀ b<B,IsEps b→muVal R b<(ω:O)^movingExp b (ω+1)) : Continue R B := by
  intro a AB E Q ι F FL FC FS
  have AH := AB.trans BH
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  rcases lt_or_ge (muVal R a) ((ω:O)^movingExp a ω) with L|L
  · obtain ⟨v,_,V⟩ := muVal_exists_opow hR AA E
    let F' := (isNormal_opow one_lt_omega0).strictMono
    obtain ⟨n,N⟩ := edges_cofinal_limit E (F'.lt_iff_lt.1 (V.symm.trans_lt L))
    obtain ⟨m,δ,D,M⟩ := classify_below_edge hR AA E ⟨AH.le,E,Q⟩ (V.trans_lt (F' N))
    obtain ⟨T⟩ := DotWilkenThirdDiagonalInfinity.all_band_markers hR m (D.trans AA)
    exact DotWilkenThirdDiagonalRecurrence.build_anchor hR T AH E D M FL FC FS
  · obtain ⟨v,_,V⟩ := muVal_exists_opow hR AA E
    let F' := (isNormal_opow one_lt_omega0).strictMono
    obtain ⟨δ,Z⟩ := exists_add_of_le (F'.le_iff_le.1 (L.trans_eq V))
    have D : δ<a := (add_lt_add_iff_left _).1 (Z.symm.trans_lt
      ((F'.lt_iff_lt.1 (V.symm.trans_lt (Small a AB E))).trans_eq (moving_exp_succ a ω)))
    have C := (le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E)
    have M : muVal R a=arbMode ω a δ := by rw [V,Z,arbMode,limit_arb_admission isSuccLimit_omega0]
    obtain ⟨T⟩ := all_limit_arb_markers hR isSuccLimit_omega0 (C.trans AA) (D.trans AA)
    exact DotWilkenLimitInnerAnchor.build_anchor hR T AH isSuccLimit_omega0 C E D M FL FC FS

theorem limit_outer_base {R : Rows} (hR : presents (·≤2) false R)
    {B : O} (BA : B<A)
    (Base : ∀ a≤B,a∈nativeThreshold R 0→a∈Set.range (WilkenLocation.tower 1)) :
    ∀ a≤B,OuterHost ω R a→a∈Set.range limitTower := by
  intro a AB H
  have nrm : IsNormal (fun x : O => (ω:O)^x) := isNormal_opow one_lt_omega0
  have f0 : 0<(ω:O)^(0:O) := by simp
  unfold limitTower
  rw [fin_sec_eq 1 nrm f0, Nat.cast_one]
  apply (sec_limit_range 1 nrm f0 (isSuccLimit_add ω isSuccLimit_omega0) a).2
  intro q Q
  have Co : ∃ n : ℕ,q<ω+((n+1:ℕ):O) := by
    rcases lt_or_ge q ω with L|L
    · exact ⟨0,L.trans_le le_self_add⟩
    · obtain ⟨r,E⟩ := exists_add_of_le L
      have R : r<ω := (add_lt_add_iff_left _).1 (E.symm.trans_lt Q)
      obtain ⟨n,rfl⟩ := lt_omega0.1 R
      exact ⟨n,by rw [E,Nat.cast_succ]; exact (add_lt_add_iff_left _).2 (lt_add_one _)⟩
  obtain ⟨n,N⟩ := Co
  obtain ⟨CP,CA,AH,E,M⟩ := H
  have Bn : a∈nativeThreshold R n := by
    refine ⟨AH,E,?_⟩
    have X : edge a (n+1)≤movingExp a ω := by
      rw [edge,cutExp,moving_exp_form]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right (natCast_lt_omega0 _).le _)
    exact ((isNormal_opow one_lt_omega0).monotone X).trans M
  have Rn : a∈Set.range (WilkenLocation.tower (n+1)) := by
    cases n with
    | zero => exact Base a AB Bn
    | succ n => exact threshold_step_range Bn (fun δ _ H=>forward_bands hR BA Base n δ a AB H)
  obtain ⟨i,Ei⟩ := Rn
  change Sec 1 (ω^·) (ω+((n+1:ℕ):O)) i=a at Ei
  rw [←(show Sec 1 (ω^·) q=TransfiniteVeblenCodeSem.Sec 1 (ω^·) q from by simpa only [Nat.cast_one] using fin_sec_eq 1 nrm f0 q),←Ei]
  exact RnSmallVeblenOrdinal.sec_fix_of_lt 1 nrm f0 N i

theorem first_post_limit_vertex {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {a : O | OuterHost (ω+1) R a} postLimitVertex := by
  have V := postLimitVertex_native hR
  let a := sInf {a : O | OuterHost (ω+1) R a}
  have H : IsLeast {a : O | OuterHost (ω+1) R a} a := isLeast_csInf ⟨_,V⟩
  have AV := H.2 V
  have AH := AV.trans_lt postLimitVertex_lt
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have Small (b : O) (U : b<a) (E : IsEps b) : muVal R b<(ω:O)^movingExp b (ω+1) := by
    by_contra! L
    have X : ω+1<b := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt
      ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E))
    exact U.not_ge (H.2 (show OuterHost (ω+1) R b from ⟨(lt_add_one ω).bot_lt,X,(U.trans AH).le,E,L⟩))
  have C : Continue R a := continue_before_post_limit hR AH Small
  have D : Diagonal R a := by
    obtain ⟨CP,CA,AH,E,Q⟩ := H.1
    refine ⟨AH,E,?_⟩
    rw [←diagonal_power_eq E]
    change (ω:O)^diagonalExp a≤_
    apply ((isNormal_opow one_lt_omega0).monotone ?_).trans Q
    rw [diagonalExp,cutExp,moving_exp_form]
    exact (add_le_add_iff_left _).2 ((mul_one _).symm.trans_le (mul_le_mul_right
      (one_le_iff_pos.2 CP) _))
  have Base (b : O) (BA : b≤a) (T : b∈nativeThreshold R 0) : b∈Set.range (WilkenLocation.tower 1) := by
    rw [tower_one]
    exact (diagonal_iff_of_continue hR AH D C b BA).1 (threshold_zero_iff.1 T)
  obtain ⟨i,I⟩ := outer_successor_forces_arithmetic hR isSuccLimit_omega0 AA (le_rfl : a≤a)
    limitTower_normal limitTower_zero (limit_outer_base hR AA Base) H.1
  rw [←limitTower_at_succ] at I
  have J : postLimitVertex≤a := postLimitVertex_eq.trans_le
    (((RnSmallVeblenOrdinal.sec_normal 1 (isNormal_opow one_lt_omega0) (by simp) _).monotone zero_le).trans_eq I)
  rwa [J.antisymm AV]

#print axioms postLimitVertex_mu
#print axioms first_post_limit_vertex
end
end LogicUnity.CrossRepo.DotWilkenPostLimitVertexLocation
