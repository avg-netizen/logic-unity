import LogicUnity.CrossRepo.DotWilkenAckermannFirstArithmetic
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenAckermannFirstCoverage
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


theorem native_diagonal_arith_at_ack {R : Rows} (hR : presents (·≤2) false R)
    (b : O) (B : b≤ackVertex) (H : b∈nativeThreshold R 0) :
    b∈Set.range (WilkenLocation.tower 1) := by
  have D : Diagonal R ackVertex := by
    have E := ackVertex_eps
    have W := (le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E)
    exact ⟨ackVertex_lt.le,E,((isNormal_opow (one_lt_of_eps E)).monotone
      (add_one_le_of_lt W)).trans (ackVertex_native hR).2.2⟩
  have C : Continue R ackVertex := continue_before_high hR ackVertex_lt
    (fun b B E=>below_ackermann_small hR B E)
  rw [tower_one]
  exact (diagonal_iff_of_continue hR ackVertex_lt D C b B).1 (threshold_zero_iff.1 H)

theorem finite_outer_mode (a δ : O) (n : ℕ) :
    arbMode ((n+1:ℕ):O) a δ=bandMode n a δ := by
  have Z : logend (((n+1:ℕ):O))=0 := by
    rw [Nat.cast_succ,logend_add_tail (zero_lt_one : (0:O)<1)]
    have H : logend ((ω:O)^(0:O))=0 := mu_log_pow 0
    simpa only [opow_zero] using H
  rw [arbMode,arbExp,admOffset,if_pos Z,bandMode,bandExp,moving_exp_form,edge,cutExp]

theorem all_positive_forward_to_ack {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (B : a≤ackVertex) (H : ArbHost c R δ a) :
    a∈Set.range (ternaryPlane c δ) := by
  rcases lt_or_ge c ω with W|W
  · obtain ⟨n,rfl⟩ := lt_omega0.1 W
    cases n with
    | zero => exact (lt_irrefl _ (show (0:O) < (↑(0:ℕ):O) from H.1)).elim
    | succ n =>
      have M := H.2.2.2.2.2
      rw [finite_outer_mode] at M
      exact forward_bands hR (ackVertex_lt.trans (nativeChainIndex_lt_A 1))
        (native_diagonal_arith_at_ack hR) n δ a B ⟨H.2.2.1,H.2.2.2.1,H.2.2.2.2.1,M⟩
  · exact ternary_forward_to_ackermann hR B W H

theorem exact_positive_ternary_coordinate {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (CP : 0<c) (B : ternaryPlane c δ i<ackVertex)
    (C : c<ternaryPlane c δ i) (D : δ<ternaryPlane c δ i) (I : i<ternaryPlane c δ i) :
    let a := ternaryPlane c δ i
    GridAgreement R a ∧ muVal R a=arbMode c a δ := by
  let a := ternaryPlane c δ i
  have AH := B.trans ackVertex_lt
  have E := ternaryPlane_eps c δ i
  have A0 : a<oneInf stdΩ := B.trans (ackVertex_svo.trans svo_lt_oneInf)
  have M := ternaryPlane_mu A0 CP C D I
  have L := M.symm.trans_le (muBase_le_muVal_of_lt_BHO hR (AH.trans_eq HeightChainUpper.host) E)
  have U : muVal R a≤arbMode c a δ := le_of_not_gt fun Bad=>by
    have Q := (arbMode_next hR (c:=c) (δ:=δ) AH.le E).2 Bad
    have D1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
    have H : ArbHost c R (δ+1) a := ⟨CP,C,D1,AH.le,E,Q⟩
    have Fix := (veblen_mode_next (ternary_tower_normal c) δ a).1
      (all_positive_forward_to_ack hR B.le H)
    exact I.ne ((ternaryPlane_normal c δ).strictMono.injective Fix.symm)
  have Q := U.antisymm L
  exact ⟨grid_of_cap hR AH E (Q.trans M.symm),Q⟩

theorem tower_limit_membership {a c d : O} (L : IsSuccLimit d) (C : c<d)
    (H : ∀ e<d,c≤e→a∈Set.range (ternaryTower e)) :
    a∈Set.range (ternaryTower d) := by
  have nrm : IsNormal (fun x : O => (ω:O)^x) := isNormal_opow one_lt_omega0
  have f0 : 0<(ω:O)^(0:O) := by simp
  rw [ternaryTower,fin_sec_eq 1 nrm f0,Nat.cast_one]
  apply (sec_limit_range 1 nrm f0 (isSuccLimit_add ω L) a).2
  intro q Q
  rw [(isNormal_add_right ω).apply_of_isSuccLimit L] at Q
  obtain ⟨u,U⟩ := Ordinal.lt_iSup_iff.1 Q
  have UB : max u.1 c<d := max_lt u.2 C
  have N : q<ω+max u.1 c := U.trans_le ((add_le_add_iff_left _).2 (le_max_left _ _))
  obtain ⟨i,I⟩ := H _ UB (le_max_right _ _)
  have S : Sec 1 (ω^·) q=TransfiniteVeblenCodeSem.Sec 1 (ω^·) q := by
    simpa only [Nat.cast_one] using fin_sec_eq 1 nrm f0 q
  rw [←S,←I]
  exact RnSmallVeblenOrdinal.sec_fix_of_lt 1 nrm f0 N i

theorem highest_outer {a c : O} (B : a<ackVertex) (E : IsEps a) (C : c<a)
    (H : a∈Set.range (ternaryTower c)) :
    ∃ d,c≤d ∧ d<a ∧ a∈Set.range (ternaryTower d) ∧ a∉Set.range (ternaryTower (d+1)) := by
  have F : a∉Set.range (ternaryTower a) := by
    rintro ⟨j,J⟩
    have N := RnSmallVeblenOrdinal.sec_diag_normal 1 (isNormal_opow one_lt_omega0) (by simp)
    have AQ : (fun x : O=>Sec 1 (ω^·) x 0) a≤a := by
      have I := ((ternary_tower_normal a).monotone zero_le).trans_eq J
      rwa [ternaryTower,omega_add_eps E] at I
    have X := (mem_range_deriv N).2 (AQ.antisymm (N.strictMono.id_le _))
    obtain ⟨k,K⟩ := X
    exact B.not_ge (ackVertex_derived.trans_le
      (((isNormal_deriv (fun x : O=>Sec 1 (ω^·) x 0)).monotone zero_le).trans_eq K))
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

theorem highest_inner {a c δ : O} (E : IsEps a)
    (D : δ<a) (H : a∈Set.range (ternaryPlane c δ))
    (N : a∉Set.range (ternaryTower (c+1))) :
    ∃ m i,δ≤m ∧ m<a ∧ i<a ∧ ternaryPlane c m i=a := by
  have F : a∉Set.range (ternaryPlane c a) := by
    rintro ⟨i,I⟩
    have H := isNormal_veblenWith_zero (ternary_tower_normal c) (ternary_tower_zero c)
    have Q : veblenWith (ternaryTower c) a 0=a :=
      (((ternaryPlane_normal c a).monotone zero_le).trans_eq I).antisymm (H.strictMono.id_le _)
    rw [ternary_tower_succ] at N
    exact N ((mem_range_deriv H).2 Q)
  let Z := {d : O | δ≤d ∧ a∉Set.range (ternaryPlane c d)}
  let d := sInf Z
  have L : IsLeast Z d := isLeast_csInf ⟨a,D.le,F⟩
  have DA : d≤a := L.2 ⟨D.le,F⟩
  obtain ⟨DD,ND⟩ := L.1
  have JD : δ<d := DD.lt_of_ne (fun Q=>ND (Q ▸ H))
  have J (e : O) (ED : e<d) (CE : δ≤e) : a∈Set.range (ternaryPlane c e) :=
    Classical.byContradiction (fun F=>ED.not_ge (L.2 ⟨CE,F⟩))
  rcases Ordinal.zero_or_succ_or_isSuccLimit d with Z|⟨k,C⟩|Lim
  · exact (not_lt_zero (Z ▸ JD)).elim
  · have X : k<d := (Order.lt_succ k).trans_eq C
    have Y : δ≤k := Order.lt_succ_iff.1 (JD.trans_eq C.symm)
    obtain ⟨i,I⟩ := J k X Y
    have Ia : i≤a := ((ternaryPlane_normal c k).strictMono.id_le i).trans_eq I
    refine ⟨k,i,Y,X.trans_le DA,Ia.lt_of_ne fun Eq=>?_,I⟩
    apply ND
    change a∈Set.range (veblenWith (ternaryTower c) d)
    rw [←C,Order.succ_eq_add_one]
    exact (veblen_mode_next (ternary_tower_normal c) k a).2 (Eq ▸ I)
  · apply False.elim
    apply ND
    apply (mem_range_veblenWith (ternary_tower_normal c) Lim.pos.ne').2
    intro q Q
    have U : max q δ+1<d := Lim.add_one_lt (max_lt Q JD)
    have F := J _ U ((le_max_right q δ).trans le_self_add)
    have W := (veblen_mode_next (ternary_tower_normal c) (max q δ) a).1 F
    rcases (le_max_left q δ).lt_or_eq with T|T
    · exact (mem_range_veblenWith (ternary_tower_normal c) (T.bot_lt.ne')).1
        (show a∈Set.range (veblenWith (ternaryTower c) (max q δ)) from ⟨a,W⟩) q T
    · exact T.symm ▸ W

theorem exact_grid_all_ternary_hosts {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (B : a<ackVertex) (H : ArbHost c R δ a) : GridAgreement R a := by
  obtain ⟨CP,CA,D,AH,E,Q⟩ := H
  have C : a∈Set.range (ternaryPlane c δ) := all_positive_forward_to_ack hR B.le ⟨CP,CA,D,AH,E,Q⟩
  have T : a∈Set.range (ternaryTower c) := by
    rcases eq_zero_or_pos δ with rfl|L
    · change a∈Set.range (veblenWith (ternaryTower c) 0) at C; rwa [veblenWith_zero] at C
    · exact ⟨a,by simpa only [veblenWith_zero] using (mem_range_veblenWith (ternary_tower_normal c) L.ne').1 C 0 L⟩
  obtain ⟨d,CD,DA,Dr,DN⟩ := highest_outer B E CA T
  obtain ⟨m,i,_,MA,IA,X⟩ := highest_inner E (one_lt_of_eps E).pos
    (show a∈Set.range (ternaryPlane d 0) from by change a∈Set.range (veblenWith (ternaryTower d) 0); rwa [veblenWith_zero]) DN
  have R := (exact_positive_ternary_coordinate hR (CP.trans_le CD) (X.trans_lt B)
    (DA.trans_eq X.symm) (MA.trans_eq X.symm) (IA.trans_eq X.symm)).1
  rwa [X] at R

#print axioms highest_outer
#print axioms highest_inner
#print axioms exact_grid_all_ternary_hosts
end
end LogicUnity.CrossRepo.DotWilkenAckermannFirstCoverage
