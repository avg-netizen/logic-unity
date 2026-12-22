import LogicUnity.CrossRepo.DotWilkenAckermannFirstLocation
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenAckermannFirstArithmetic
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

def ternaryPlane (c δ i : O) : O := veblenWith (ternaryTower c) δ i

theorem ternaryPlane_V (c δ i : O) : ternaryPlane c δ i=V (ω^·) [ω+c,δ] i := by
  simp [ternaryPlane,ternaryTower,V,FiniteArityVeblen.sec_zero_len]

theorem ternaryPlane_eps (c δ i : O) : IsEps (ternaryPlane c δ i) := by
  rw [ternaryPlane_V]
  exact base_fixes (isNormal_opow one_lt_omega0) (by simp) (omega0_pos.trans_le le_self_add) [δ] i

theorem ternaryPlane_normal (c δ : O) : IsNormal (ternaryPlane c δ) :=
  isNormal_veblenWith (ternary_tower_normal c) δ

theorem ternaryPlane_coeff {c δ i : O} (C : c<ternaryPlane c δ i) :
    ω+c<ternaryPlane c δ i :=
  (principal_of_eps (ternaryPlane_eps c δ i))
    ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon (ternaryPlane_eps c δ i))) C

def ternaryBlock (c δ : O) (CO : ω+c<Ω) (D : δ<Ω) : WilkenLocation.Block where
  coeffs := [ω+c,δ]
  arg := Ω*(Ω*(ω+c)+δ)
  f := ternaryPlane c δ
  bound := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro u (rfl|rfl)
    · exact CO
    · exact D
  nonzero := ⟨ω+c,by simp,(omega0_pos.trans_le le_self_add).ne'⟩
  dvd := dvd_mul_right _ _
  eq_poly := by
    intro i
    simp [poly_cons,poly_allzero,opow_one,mul_assoc,mul_add,add_assoc]
  eq_V := ternaryPlane_V c δ
  normal := ternaryPlane_normal c δ
  eps := ternaryPlane_eps c δ

theorem ternaryPlane_data {c δ i : O} (B : ternaryPlane c δ i<Ω)
    (C : c<ternaryPlane c δ i) (D : δ<ternaryPlane c δ i) (I : i<ternaryPlane c δ i) :
    let a := ternaryPlane c δ i
    argD stdΩ a=Ω*(Ω*(ω+c)+δ) ∧ zetaDeg stdΩ a=logend i := by
  have E0 := ternaryPlane_eps c δ 0
  have CN : ω+c≤ternaryPlane c δ 0 := by
    have P : (fun x : O=>Sec 1 (ω^·) x 0) (ω+c)≤ternaryPlane c δ 0 := by
      change ternaryTower c 0≤veblenWith (ternaryTower c) δ 0
      rcases eq_zero_or_pos δ with rfl|P
      · rw [veblenWith_zero]
      · have J := veblenWith_veblenWith_of_lt (ternary_tower_normal c) P 0
        rw [veblenWith_zero] at J
        exact ((ternary_tower_normal c).monotone zero_le).trans_eq J
    exact ((RnSmallVeblenOrdinal.sec_diag_normal 1 (isNormal_opow one_lt_omega0) (by simp)).strictMono.id_le _).trans P
  have DN : δ≤ternaryPlane c δ 0 := (isNormal_veblenWith_zero (ternary_tower_normal c)
    (ternary_tower_zero c)).strictMono.id_le δ
  refine (ternaryBlock c δ ((ternaryPlane_coeff C).trans B) (D.trans B)).zeta_and_arg_above B ?_ ?_ I
  · change ∀ x∈([ω+c,δ] : List O),x≤ternaryPlane c δ 0
    simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using And.intro CN DN
  · change ∀ x∈([ω+c,δ] : List O),x<ternaryPlane c δ i
    simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using And.intro (ternaryPlane_coeff C) D

theorem logend_zero_iff_not_limit {c : O} (CP : 0<c) :
    logend c=0 ↔ ¬IsSuccLimit (ω+c) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit c with Z|⟨b,rfl⟩|L
  · exact (CP.ne' Z).elim
  · rw [Order.succ_eq_add_one,←add_assoc,logend_add_tail (zero_lt_one : (0:O)<1)]
    have H : logend ((ω:O)^(0:O))=0 := mu_log_pow 0
    have J : logend 1=0 := by simpa only [opow_zero] using H
    exact ⟨fun _ Q=>((Q.add_one_lt (lt_add_one (ω+b))).not_ge le_rfl),fun _=>J⟩
  · exact ⟨fun Z=>((logend_pos_of_limit L).ne' Z).elim,fun H=>(H (isSuccLimit_add ω L)).elim⟩

theorem ternaryPlane_mu {c δ i : O} (B : ternaryPlane c δ i<oneInf stdΩ)
    (CP : 0<c) (C : c<ternaryPlane c δ i) (D : δ<ternaryPlane c δ i) (I : i<ternaryPlane c δ i) :
    let a := ternaryPlane c δ i
    muBase 1 a=arbMode c a δ := by
  let a := ternaryPlane c δ i
  let d := ω+c
  have E := ternaryPlane_eps c δ i
  have N : 0<d := omega0_pos.trans_le le_self_add
  have DA : d<a := ternaryPlane_coeff C
  obtain ⟨AD,_⟩ := ternaryPlane_data (B.trans (oneInf_lt stdLadder)) C D I
  have harg : argD stdΩ a=poly [d,δ] 0 := by
    rw [AD]
    simp [poly_cons,poly_allzero,opow_one,mul_assoc,mul_add,add_assoc,d]
  have hdiv : argD stdΩ a / Ω = poly [d] δ := by
    rw [harg]
    exact poly_append_singleton_div_Omega [d] δ
  have hω : (ω:O)∣poly [d] 0 := by
    rw [←polyAt_Omega]
    exact omega_dvd_Omega.trans (polyAt_zero_dvd Ω [d])
  have hpoly : poly [d] δ=poly [d] 0+δ := by
    rw [←polyAt_Omega,polyAt_add_tail,polyAt_Omega]
  have hmod : (argD stdΩ a / Ω) % ω=δ%ω := by
    rw [hdiv,hpoly,mod_add_of_omega_dvd hω]
  have hlim : limPart (argD stdΩ a / Ω)=poly [d] (limPart δ) := by
    rw [hdiv,hpoly,limPart_add_of_omega_dvd hω,←polyAt_Omega,←polyAt_add_tail,polyAt_Omega]
  have hlt := (limPart_le δ).trans_lt D
  have hcoeff : ∀ x∈([d] : List O),x<a := by
    simpa only [List.mem_singleton,forall_eq] using DA
  obtain ⟨n,hIT⟩ := IT_poly E B N [] hcoeff hlt
  have hi : iotaT stdΩ (baseΩ a) (limPart (argD stdΩ a/Ω))=polyAt a [d] (limPart δ) := by
    rw [hlim]
    exact iotaT_eq stdLadder (baseLadder (.inr E)) B hIT
  have hx : lastNonzero ([d] : List O)=some d := by simp [lastNonzero,N.ne']
  have hc : chi (baseΩ a) (polyAt a [d] (limPart δ)) =
      if δ<ω ∧ logend c=0 then 1 else 0 := by
    rcases lt_or_ge δ ω with L|L
    · rw [limPart_eq_zero_of_lt_omega L,chi_polyAt_zero E B hx hcoeff]
      simp only [L,true_and,logend_zero_iff_not_limit CP,d]
      by_cases X : IsSuccLimit (ω+c) <;> simp [X]
    · rw [chi_polyAt_pos E [d] (limPart_pos_of_omega_le L) hlt,if_neg (fun H=>L.not_gt H.1)]
  change muBase 1 a=arbMode c a δ
  unfold muBase
  rw [baseΩ_one,muOp,hi,hc,hmod]
  have pa (x : O) : polyAt a [d] x=movingExp a c+x := by
    simp [polyAt,opow_one,movingExp,d]
  rw [pa,arbMode,arbExp,admOffset]
  by_cases Z : logend c=0
  · rw [if_pos Z]
    rcases lt_or_ge δ ω with L|L
    · rw [if_pos ⟨L,Z⟩,limPart_eq_zero_of_lt_omega L,Ordinal.mod_eq_of_lt L,modeExp,if_pos L,Nat.cast_one,add_zero,add_assoc]
      obtain ⟨n,rfl⟩ := lt_omega0.1 L
      exact congrArg ((ω:O)^·) (congrArg (movingExp a c+·) (by exact_mod_cast Nat.add_comm 1 n))
    · rw [if_neg (fun H=>L.not_gt H.1),modeExp,if_neg L.not_gt,Nat.cast_zero,add_zero,add_assoc,limPart_add_mod]
  · rw [if_neg Z,if_neg (fun H=>Z H.2),Nat.cast_zero,add_zero,add_assoc,limPart_add_mod]

theorem exact_ternary_plane_coordinate {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (Cw : ω≤c) (B : ternaryPlane c δ i<ackVertex)
    (C : c<ternaryPlane c δ i) (D : δ<ternaryPlane c δ i) (I : i<ternaryPlane c δ i) :
    let a := ternaryPlane c δ i
    GridAgreement R a ∧ muVal R a=arbMode c a δ := by
  let a := ternaryPlane c δ i
  have AH := B.trans ackVertex_lt
  have E := ternaryPlane_eps c δ i
  have A0 : a<oneInf stdΩ := B.trans (ackVertex_svo.trans svo_lt_oneInf)
  have M := ternaryPlane_mu A0 (omega0_pos.trans_le Cw) C D I
  have L := M.symm.trans_le (muBase_le_muVal_of_lt_BHO hR (AH.trans_eq HeightChainUpper.host) E)
  have U : muVal R a≤arbMode c a δ := le_of_not_gt fun Bad=>by
    have Q := (arbMode_next hR (c:=c) (δ:=δ) AH.le E).2 Bad
    have D1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
    have H : ArbHost c R (δ+1) a := ⟨omega0_pos.trans_le Cw,C,D1,AH.le,E,Q⟩
    have Fix := (veblen_mode_next (ternary_tower_normal c) δ a).1
      (ternary_forward_to_ackermann hR B.le Cw H)
    exact I.ne ((ternaryPlane_normal c δ).strictMono.injective Fix.symm)
  have Q := U.antisymm L
  exact ⟨grid_of_cap hR AH E (Q.trans M.symm),Q⟩

#print axioms ternaryPlane_data
#print axioms ternaryPlane_mu
#print axioms exact_ternary_plane_coordinate
end
end LogicUnity.CrossRepo.DotWilkenAckermannFirstArithmetic
