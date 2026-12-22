import LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalPositive
import LogicUnity.CrossRepo.DotWilkenTernaryTerminalRepaired
import LogicUnity.CrossRepo.DotWilkenFinitePlanesWall
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalWalls
open DotWilkenTernaryTerminalRepaired DotWilkenAckermannFirstCoverage DotWilkenAckermannFirstComplete
open DotWilkenThirdDiagonalRoom
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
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
open Wilken2021W22Witness hiding A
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


open DotWilkenQuaternaryIntervalPositive (all_positive_forward exact_positive_ternary_coordinate all_positive_host_iff)

theorem finite_outer_grid (a δ : O) (n : ℕ) :
    arbGrid ((n+1:ℕ):O) a δ=bandGrid n a δ := by
  rw [arbGrid,arbGridExp,bandGrid,bandExp,moving_exp_form,edge,cutExp]

theorem finite_outer_resid (δ : O) (n : ℕ) :
    arbResid ((n+1:ℕ):O) δ=logend δ := by
  rw [arbResid_eq]
  split
  · rw [Nat.cast_succ,finite_logend_add_one,‹δ=0›]
    exact (show logend (0:O)=0 from by simp [logend]).symm
  · rfl

theorem finite_outer_crest (R : Rows) (a δ : O) (n : ℕ) :
    arbCrest ((n+1:ℕ):O) R a δ=bandCrest n R a δ := by
  rw [arbCrest,bandCrest,finite_outer_mode,finite_outer_grid]

theorem finite_outer_room (R : Rows) (a δ r : O) (n : ℕ) :
    ArbRoom ((n+1:ℕ):O) R a δ r=bandRoom n R a δ r := by
  rw [ArbRoom,bandRoom,finite_outer_crest]

theorem markers_for_all_positive {R : Rows} (hR : presents (·≤2) false R)
    {c δ : O} (CP : 0<c) (CA : c<A) (D : δ<A) :
    Nonempty (ArbMarker c R δ) := by
  rcases lt_or_ge c ω with M|M
  · obtain ⟨n,rfl⟩ := lt_omega0.1 M
    cases n with
    | zero => simpa only [Nat.cast_zero,lt_irrefl] using CP
    | succ n =>
      obtain ⟨T⟩ := all_band_markers hR n D
      refine ⟨⟨T.test,T.bounds,T.support,?_,?_,?_⟩⟩
      · rintro a r ⟨CP,CA,D,AH,E,Q⟩ L W
        rw [finite_outer_resid] at L
        rw [finite_outer_room] at W
        rw [finite_outer_mode] at Q
        simpa only [finite_outer_mode,finite_outer_crest] using T.realize ⟨D,AH,E,Q⟩ L W
      · intro a ξ p t C D AH E Cut Q W F
        simpa only [finite_outer_mode,finite_outer_grid] using T.read D AH E Cut Q W F
      · rintro a ⟨CP,CA,D,AH,E,Q⟩
        rw [finite_outer_mode] at Q
        simpa only [finite_outer_room,finite_outer_resid] using T.baseline ⟨D,AH,E,Q⟩
  · exact all_arb_markers hR M CA D

theorem ternary_position_logend {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (B : ternaryPlane c δ i<nativeChainIndex 1)
    (H : ArbHost c R δ (ternaryPlane c δ i)) :
    let a := ternaryPlane c δ i
    let b : ArbCycleUpTo c R δ a := ⟨a,le_rfl,H⟩
    ∃ j : O,∃ e : ArbCycleUpTo c R δ a ≃o Set.Iio j, logend (e b).1=logend i := by
  intro a b
  let f := ternaryPlane c δ
  have F := (ternaryPlane_normal c δ).strictMono
  have D0 : δ≤f 0 :=
    (isNormal_veblenWith_zero (ternary_tower_normal c) (ternary_tower_zero c)).strictMono.id_le δ
  have C0 : c≤f 0 := by
    have N := RnSmallVeblenOrdinal.sec_diag_normal 1 (isNormal_opow one_lt_omega0) (by simp)
    have C1 : c≤ternaryTower c 0 := le_add_self.trans (N.strictMono.id_le (ω+c))
    rcases eq_zero_or_pos δ with rfl|P
    · change c≤veblenWith (ternaryTower c) 0 0
      rwa [veblenWith_zero]
    · have J := veblenWith_veblenWith_of_lt (ternary_tower_normal c) P 0
      rw [veblenWith_zero] at J
      exact C1.trans (((ternary_tower_normal c).monotone zero_le).trans_eq J)
  let s := max c δ
  have S0 : s≤f 0 := max_le C0 D0
  have SA : s<a := max_lt H.2.1 H.2.2.1
  have Modes (u : O) (U : u≤a) :
      ArbHost c R δ u ↔ s<u ∧ u∈Set.range f := by
    constructor
    · intro K
      exact ⟨max_lt K.2.1 K.2.2.1,all_positive_forward hR (U.trans B.le) K⟩
    · rintro ⟨L,N⟩
      exact (all_positive_host_iff hR (U.trans_lt B) H.1
        ((le_max_left c δ).trans_lt L) ((le_max_right c δ).trans_lt L)).2 N
  have Helper (g : O→O) (G : StrictMono g) (i' : O)
      (A : g i'=a) (Log : logend i'=logend i)
      (Rng : ∀ u≤a,ArbHost c R δ u↔u∈Set.range g) :
      ∃ j : O,∃ e : ArbCycleUpTo c R δ a ≃o Set.Iio j, logend (e b).1=logend i := by
    let e := prefixIso g G (i:=i') (ArbHost c R δ) (fun u U=>Rng u (U.trans_eq A))
    let e' : {x : O // x≤g i' ∧ ArbHost c R δ x} ≃o ArbCycleUpTo c R δ a :=
      {toEquiv := Equiv.subtypeEquivRight (fun x=>by rw [A]),
       map_rel_iff' := fun {_ _}=>Iff.rfl}
    let j : Set.Iio (i'+1) := ⟨i',show i' < i'+1 from lt_add_one _⟩
    have Eq : (e.trans e') j=b := Subtype.ext A
    refine ⟨i'+1,(e.trans e').symm,?_⟩
    rw [←Eq,OrderIso.symm_apply_apply]
    exact Log
  rcases S0.lt_or_eq with SL|SE
  · apply Helper f F i rfl rfl
    intro u U
    rw [Modes u U]
    exact ⟨fun J=>J.2,fun ⟨j,J⟩=>⟨SL.trans_le ((F.monotone zero_le).trans_eq J),j,J⟩⟩
  · have P : 0 < i := pos_iff_ne_zero.2 (fun Z=>SA.ne (SE.trans (congrArg f Z.symm)))
    obtain ⟨k,Hk⟩ := exists_add_of_le (one_le_iff_pos.2 P)
    let g := fun j : O=>f (1+j)
    have GM := F.comp (isNormal_add_right 1).strictMono
    apply Helper g GM k (congrArg f Hk.symm) (by rw [Hk,logend_one_add])
    intro u U
    rw [Modes u U]
    constructor
    · rintro ⟨L,j,J⟩
      have jp : 0<j := F.lt_iff_lt.1 (SE.symm.trans_lt (L.trans_eq J.symm))
      obtain ⟨j',E⟩ := exists_add_of_le (one_le_iff_pos.2 jp)
      exact ⟨j',(congrArg f E.symm).trans J⟩
    · rintro ⟨j,J⟩
      exact ⟨SE.trans_lt ((F (one_pos.trans_le le_self_add)).trans_eq J),1+j,J⟩

theorem ternary_native_wall {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (CP : 0<c) (B : ternaryPlane c δ i<nativeChainIndex 1)
    (C : c<ternaryPlane c δ i) (D : δ<ternaryPlane c δ i) (I : i<ternaryPlane c δ i) :
    let a := ternaryPlane c δ i
    lhVal a=nuVal R a (muVal R a)+arbGrid c a δ+lhVal (arbResid c δ)+lhVal (logend i) := by
  let a := ternaryPlane c δ i
  have AH := B
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have E := ternaryPlane_eps c δ i
  have M := (exact_positive_ternary_coordinate hR CP B C D I).2
  have H : ArbHost c R δ a := ⟨CP,C,D,AH.le,E,M.ge⟩
  obtain ⟨T⟩ := markers_for_all_positive hR CP (C.trans AA) (D.trans AA)
  obtain ⟨j,e,L⟩ := ternary_position_logend hR B H
  let b : ArbCycleUpTo c R δ a := ⟨a,le_rfl,H⟩
  have W := arbitrary_exact_terminal_wall_in_native_host_order hR CP T e b M
  change lhVal a=arbCrest c R a δ+lhVal (arbResid c δ+logend (e b).1) at W
  rw [L,lhVal_add ((arbResid_lt E C D).trans AA)
    ((Wilken2021.logend_le_self i).trans_lt (I.trans AA)),arbCrest,←M,←add_assoc] at W
  exact W

theorem ternary_agreement_iff_residuals {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (CP : 0<c) (B : ternaryPlane c δ i<nativeChainIndex 1)
    (C : c<ternaryPlane c δ i) (D : δ<ternaryPlane c δ i) (I : i<ternaryPlane c δ i) :
    let a := ternaryPlane c δ i
    Agreement R a ↔ lhVal (arbResid c δ)+lhVal (logend i)=
      (trackingPair [] (arbResid c δ)).total+(trackingPair [] (logend i)).total := by
  dsimp only
  obtain ⟨G,M⟩ := exact_positive_ternary_coordinate hR CP B C D I
  rw [wall_iff_grid G,ExactWall,ternary_native_wall hR CP B C D I,
    ternary_repaired_wall (B.trans_eq HeightChainUpper.host) CP C D I,
    ←G.2.1,←G.2.2 _ le_rfl]
  simp only [add_assoc]
  exact ⟨fun H=>(isNormal_add_right _).strictMono.injective ((isNormal_add_right _).strictMono.injective H),
    fun H=>by rw [H]⟩

#print axioms ternary_position_logend
#print axioms ternary_native_wall
#print axioms ternary_agreement_iff_residuals
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalWalls
