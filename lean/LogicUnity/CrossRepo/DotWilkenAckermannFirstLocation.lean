import LogicUnity.CrossRepo.DotWilkenAckermannFirstForward
import LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower
import LogicUnity.CrossRepo.DotWilkenPostLimitVertexLocation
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

namespace LogicUnity.CrossRepo.DotWilkenAckermannFirstLocation
open DotWilkenAckermannFirstForward
open RnSmallVeblenOrdinal (svoStep_eq_sec svoStep_succ_eq_deriv)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open FiniteArityVeblen (svoStep)
open FiniteArityVeblen (V_lt_svo base_fixes)
open HeightThetaSvo hiding O
open WilkenBridgeFiniteArityVeblenMu (svo_isEps ackermann_wilken_mu)
open WilkenBridgeFiniteArityNativeLower (ackermann_native_lower)
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
open DotWilkenPostLimitVertexForward DotWilkenPostLimitVertexLocation
open DotWilkenSuccessorOuterBadge DotWilkenSuccessorOuterRank
open DotWilkenThirdDiagonalBoundary DotWilkenThirdDiagonalLocation DotWilkenThirdDiagonalForward
open FiniteArityVeblen (V Sec)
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




def ackVertex : O := svoStep 2

theorem ackVertex_eq : ackVertex=V (ω^·) [1,0,0] 0 := rfl

theorem ackVertex_eps : IsEps ackVertex :=
  base_fixes (isNormal_opow one_lt_omega0) (by simp) one_pos [0,0] 0

theorem ackVertex_svo : ackVertex<smallVeblenOrdinal := by
  rw [ackVertex_eq]
  apply V_lt_svo
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro e (rfl|rfl|rfl)
    · exact one_lt_of_eps svo_isEps
    · exact (one_lt_of_eps svo_isEps).pos
    · exact (one_lt_of_eps svo_isEps).pos
  · exact (one_lt_of_eps svo_isEps).pos

theorem ackVertex_lt : ackVertex<nativeChainIndex 1 := by
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact ackVertex_svo.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem ackVertex_derived :
    ackVertex=deriv (fun ξ=>Sec 1 (ω^·) ξ 0) 0 :=
  svoStep_succ_eq_deriv 1

def HighHost (R : Rows) (a : O) : Prop :=
  a≤nativeChainIndex 1 ∧ IsEps a ∧ a^a≤muVal R a

theorem ackVertex_native {R : Rows} (hR : presents (·≤2) false R) :
    HighHost R ackVertex :=
  ⟨ackVertex_lt.le,ackVertex_eps,
    ((mul_one _).symm.trans_le (mul_le_mul_right one_lt_omega0.le _)).trans
      (ackermann_native_lower hR ackVertex_lt.le)⟩

theorem omega_add_eps {a : O} (E : IsEps a) : ω+a=a :=
  (principal_of_eps E).add_eq_right ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E))

theorem moving_exp_self {a : O} (E : IsEps a) : movingExp a a=a*a := by
  rw [movingExp,omega_add_eps E]

theorem high_power_eq {a : O} (E : IsEps a) : (ω:O)^movingExp a a=a^a := by
  rw [moving_threshold E,omega_add_eps E]

theorem below_high_classify {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (D : Diagonal R a) (U : muVal R a<a^a) :
    (∃ n : ℕ,∃ δ<a,muVal R a=bandMode n a δ) ∨
    (∃ c δ,ω≤c ∧ c<a ∧ δ<a ∧ muVal R a=arbMode c a δ) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have a1 := one_lt_of_eps E
  rcases lt_or_ge (muVal R a) ((ω:O)^movingExp a ω) with Low|Low
  · obtain ⟨v,_,V⟩ := muVal_exists_opow hR AA E
    let F := (isNormal_opow one_lt_omega0).strictMono
    obtain ⟨n,N⟩ := edges_cofinal_limit E (F.lt_iff_lt.1 (V.symm.trans_lt Low))
    exact Or.inl (classify_below_edge hR AA E D (V.trans_lt (F N)))
  · obtain ⟨v,_,V⟩ := muVal_exists_opow hR AA E
    let F := (isNormal_opow one_lt_omega0).strictMono
    have VL := F.le_iff_le.1 (Low.trans_eq V)
    have Um : v<movingExp a a := F.lt_iff_lt.1 (V.symm.trans_lt (U.trans_eq (high_power_eq E).symm))
    have DG : diagonalExp a≤movingExp a ω := by
      rw [diagonalExp,cutExp,moving_exp_form]
      exact (add_le_add_iff_left _).2 ((mul_one _).symm.trans_le (mul_le_mul_right one_lt_omega0.le _))
    obtain ⟨c,CP,CA,r,RA,Eq⟩ := moving_split E (DG.trans VL) Um
    have Cw : ω≤c := le_of_not_gt fun X=>by
      have H : movingExp a c+r<movingExp a (c+1) := by
        rw [moving_exp_succ]
        exact (add_lt_add_iff_left _).2 RA
      have J : movingExp a (c+1)≤movingExp a ω := by
        rw [moving_exp_form,moving_exp_form]
        exact (add_le_add_iff_left _).2 (mul_le_mul_right
          (isSuccLimit_omega0.add_one_lt X).le _)
      exact ((Eq.trans_lt H).trans_le J).not_ge VL
    have MU := V.trans (congrArg ((ω:O)^·) Eq)
    rcases eq_zero_or_pos (logend c) with Z|P
    · have RP : 0<r := by
        rcases eq_zero_or_pos r with rfl|RP
        · rw [add_zero] at MU
          exact (terminal_limit_no_successor_grid hR AA E (moving_exp_limit E c) MU.symm
            ⟨_,by rw [moving_base_raw_eq E CP CA,Z,add_zero]⟩).elim
        · exact RP
      obtain ⟨δ,J,M⟩ := positive_is_mode RP
      exact Or.inr ⟨c,δ,Cw,CA,J.trans_lt RA,by rw [MU,arbMode,arbExp,admOffset,if_pos Z,M]⟩
    · exact Or.inr ⟨c,r,Cw,CA,RA,by rw [MU,arbMode,arbExp,admOffset,if_neg P.ne']⟩

theorem continue_before_high {R : Rows} (hR : presents (·≤2) false R)
    {B : O} (BH : B<nativeChainIndex 1)
    (Small : ∀ b<B,IsEps b→muVal R b<b^b) : Continue R B := by
  intro a AB E Q ι F FL FC FS
  have AH := AB.trans BH
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  rcases below_high_classify hR AH.le E ⟨AH.le,E,Q⟩ (Small a AB E) with
    ⟨n,δ,H,M⟩|⟨c,δ,W,CA,H,M⟩
  · obtain ⟨T⟩ := DotWilkenThirdDiagonalInfinity.all_band_markers hR n (H.trans AA)
    exact DotWilkenThirdDiagonalRecurrence.build_anchor hR T AH E H M FL FC FS
  · obtain ⟨T⟩ := all_arb_markers hR W (CA.trans AA) (H.trans AA)
    exact arbitrary_build_anchor hR T AH (omega0_pos.trans_le W) CA E H M FL FC FS

theorem high_forces_ack_range {R : Rows} (hR : presents (·≤2) false R)
    {B a : O} (BA : B<A) (AB : a≤B)
    (Base : ∀ b≤B,b∈nativeThreshold R 0→b∈Set.range (WilkenLocation.tower 1))
    (H : HighHost R a) :
    a∈Set.range (deriv (fun ξ=>Sec 1 (ω^·) ξ 0)) := by
  obtain ⟨AH,E,Q⟩ := H
  have W := (le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E)
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have Ns := RnSmallVeblenOrdinal.sec_diag_normal 1 (isNormal_opow one_lt_omega0) (by simp)
  have L (q : O) (QA : q<a) : Sec 1 (ω^·) q 0≤a := by
    let c := max ω q
    have CA : c<a := max_lt W QA
    have CW : ω≤c := le_max_left _ _
    have U : movingExp a c≤movingExp a a := by
      rw [moving_exp_form,moving_exp_form]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right CA.le _)
    have T : OuterHost c R a := ⟨omega0_pos.trans_le CW,CA,AH,E,
      ((isNormal_opow one_lt_omega0).monotone U).trans ((high_power_eq E).trans_le Q)⟩
    obtain ⟨i,I⟩ := all_outer_forward hR BA Base c CW a AB T
    exact (Ns.monotone ((le_max_right ω q).trans le_add_self)).trans
      (((ternary_tower_normal c).monotone zero_le).trans_eq I)
  apply (mem_range_deriv Ns).2
  apply (Ns.strictMono.id_le a).antisymm'
  rw [Ns.apply_of_isSuccLimit Lim]
  exact Ordinal.iSup_le (fun i=>L i.1 i.2)

theorem first_ackermann {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {a : O | HighHost R a} ackVertex := by
  have V := ackVertex_native hR
  let a := sInf {a : O | HighHost R a}
  have H : IsLeast {a : O | HighHost R a} a := isLeast_csInf ⟨_,V⟩
  have AV := H.2 V
  have AH := AV.trans_lt ackVertex_lt
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have Small (b : O) (BA : b<a) (E : IsEps b) : muVal R b<b^b :=
    lt_of_not_ge fun P=>BA.not_ge (H.2 (show HighHost R b from ⟨(BA.trans AH).le,E,P⟩))
  have C : Continue R a := continue_before_high hR AH Small
  have D : Diagonal R a := by
    obtain ⟨AH,E,Q⟩ := H.1
    have W := (le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E)
    have U : diagonalExp a≤movingExp a a := by
      rw [diagonalExp,cutExp,moving_exp_form]
      exact (add_le_add_iff_left _).2 ((mul_one _).symm.trans_le
        (mul_le_mul_right (one_lt_omega0.le.trans W.le) _))
    refine ⟨AH,E,?_⟩
    rw [←diagonal_power_eq E]
    exact ((isNormal_opow one_lt_omega0).monotone U).trans ((high_power_eq E).trans_le Q)
  have Base (b : O) (BA : b≤a) (T : b∈nativeThreshold R 0) : b∈Set.range (WilkenLocation.tower 1) := by
    rw [tower_one]
    exact (diagonal_iff_of_continue hR AH D C b BA).1 (threshold_zero_iff.1 T)
  obtain ⟨i,I⟩ := high_forces_ack_range hR AA (le_rfl : a≤a) Base H.1
  have J : ackVertex≤a := ackVertex_derived.trans_le
    (((isNormal_deriv (fun ξ : O=>Sec 1 (ω^·) ξ 0)
      ).monotone zero_le).trans_eq I)
  rwa [J.antisymm AV]

theorem below_ackermann_small {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<ackVertex) (E : IsEps a) : muVal R a<a^a :=
  lt_of_not_ge fun Q=>B.not_ge ((first_ackermann hR).2
    (show HighHost R a from ⟨(B.trans ackVertex_lt).le,E,Q⟩))

theorem ternary_forward_to_ackermann {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (B : a≤ackVertex) (C : ω≤c) (H : ArbHost c R δ a) :
    a∈Set.range (veblenWith (ternaryTower c) δ) := by
  have W := ackVertex_lt.trans (nativeChainIndex_lt_A 1)
  have Continue0 : Continue R ackVertex := continue_before_high hR ackVertex_lt
    (fun b B E=>below_ackermann_small hR B E)
  have D : Diagonal R ackVertex := by
    have E := ackVertex_eps
    have W := (le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E)
    have U : ω+1≤ackVertex := (add_one_le_of_lt W)
    exact ⟨ackVertex_lt.le,E,((isNormal_opow (one_lt_of_eps E)).monotone U).trans (ackVertex_native hR).2.2⟩
  have Base (b : O) (BA : b≤ackVertex) (T : b∈nativeThreshold R 0) :
      b∈Set.range (WilkenLocation.tower 1) := by
    rw [tower_one]
    exact (diagonal_iff_of_continue hR ackVertex_lt D Continue0 b BA).1 (threshold_zero_iff.1 T)
  exact all_ternary_modes_forward hR W Base C B H

#print axioms continue_before_high
#print axioms first_ackermann
#print axioms ternary_forward_to_ackermann
end
end LogicUnity.CrossRepo.DotWilkenAckermannFirstLocation
