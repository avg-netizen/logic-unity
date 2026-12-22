import LogicUnity.CrossRepo.DotWilkenAckermannEndpointExact
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenAckermannEndpointRepaired
open DotWilkenAckermannEndpointExact DotWilkenAckermannEndpointRaw DotWilkenAckermannFirstLocation
open WilkenBridgeFiniteArityVeblenMu (ackermann_wilken_mu)
open FiniteArityVeblen (svoStep)
open NativeMuFirstLevel (nextEps_spec)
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



def ackBlock : WilkenLocation.Block where
  coeffs := [1,0,0]
  arg := poly [1,0,0] 0
  f := V (ω^·) [1,0,0]
  bound := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro u (rfl|rfl|rfl)
    · exact one_lt_Ω₁
    · exact Ω₁_pos
    · exact Ω₁_pos
  nonzero := ⟨1,by simp,one_ne_zero⟩
  dvd := by rw [←polyAt_Omega]; exact polyAt_zero_dvd _ _
  eq_poly := by
    intro i
    simpa only [polyAt_Omega] using (polyAt_add_tail Ω [1,0,0] i).symm
  eq_V := fun _=>rfl
  normal := FiniteArityVeblen.V_normal (isNormal_opow one_lt_omega0) (by simp) _
  eps := base_fixes (isNormal_opow one_lt_omega0) (by simp) one_pos [0,0]

theorem ack_zeta : zetaDeg stdΩ ackVertex=0 := by
  have B : ackVertex<Ω := ackVertex_svo.trans (svo_lt_oneInf.trans (oneInf_lt stdLadder))
  have A := one_lt_of_eps ackVertex_eps
  rw [ackVertex_eq] at B A ⊢
  have P := ackBlock.zeta_and_arg (i:=0) B (by
    change ∀ c∈([1,0,0] : List O),c<V (ω^·) [1,0,0] 0
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl|rfl)
    · exact A
    · exact A.pos
    · exact A.pos) A.pos
  exact P.2.trans (by simp [logend])

theorem ack_arith_cap : muBase 1 ackVertex=ackQ ackVertex :=
  ackermann_wilken_mu.2.2.trans (ackQ_eq ackVertex_eps).symm

theorem ack_lambda : lambdaOp stdΩ (baseΩ ackVertex) ackVertex=ackVertex*ackExp ackVertex := by
  let a := ackVertex
  have E := ackVertex_eps
  have A := one_lt_of_eps E
  have B : a<oneInf stdΩ := ackVertex_svo.trans svo_lt_oneInf
  have AI : a < infOp 1 := by rwa [infOp_one]
  have N : argD stdΩ a≠0 := by
    change argD stdΩ (svoStep 2)≠0
    rw [ackermann_wilken_mu.1]
    exact opow_ne_zero _ Ω₁_pos.ne'
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) A.le AI
  have MU : muOp stdΩ (baseΩ a) a=(ω:O)^(ackExp a+1) := by
    simpa only [muBase,baseΩ_one,ackQ] using ack_arith_cap
  have V : (ω:O)∣a := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (principal_of_eps E) A.pos.ne' (omega0_le_of_opow_self E)
  have W : (ω:O)∣ackExp a := dvd_mul_of_dvd_left V _
  have Chi : chi (baseΩ a) (ackExp a)=1 := by
    have R : lastNonzero ([1,0] : List O)=some 1 := by simp [lastNonzero]
    have C : ∀ y∈([1,0] : List O),y<a := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro y (rfl|rfl)
      · exact A
      · exact A.pos
    have H := chi_polyAt_zero E B R C
    have F : polyAt a [1,0] 0=ackExp a := by simp [polyAt,ackExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one]
    have L : ¬ IsSuccLimit (1:O) := fun J=>by simpa only [zero_add,lt_irrefl] using J.add_one_lt (zero_lt_one : (0:O)<1)
    rwa [F,if_neg L] at H
  change lambdaOp stdΩ (baseΩ a) a=a*ackExp a
  rw [(lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) T N).2,ack_zeta,add_zero,MU,
    rhoOp_eq (k:=1) W (by rw [mu_log_pow,Nat.cast_one]),Chi,Nat.sub_self,Nat.cast_zero,add_zero,baseΩ_zero]

theorem cube_local {a : O} (E : IsEps a) (AH : a≤towerID 1) :
    LocalValue a (a*ackExp a) (a*(ackExp a+2)) := by
  intro s S X
  let p := a*ackExp a
  have base : s.stack.base=a := by rw [S]; rfl
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have P0 : (ω:O)^(a+(a+a))=p := by
    rw [opow_add,opow_add,show (ω:O)^a=a from E]; rfl
  have P : IsAddPrincipal s.x := by
    rw [X,show a*ackExp a=p from rfl,←P0]
    exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have A2 : 1<a*a := a1.trans_le ((mul_one a).symm.trans_le (mul_le_mul_right a1.le a))
  have upper : a<p := (mul_one a).symm.trans_lt ((isNormal_mul_right ap).strictMono A2)
  have PN : p<nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a)
    ((epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (lt_nextEps a))
  have N : ¬IsEps s.x := by
    intro F
    change (ω:O)^s.x=s.x at F
    rw [X] at F
    exact PN.not_ge (nextEps_le_of_lt_eps upper F)
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal)
    (by rw [base,X]; exact upper) s.inside P N
  let t := cutCall s _ J.1 J.2
  have TX : t.dst.x=a*2+0 := by
    change log ω (s.x/s.stack.base)=a*2+0
    rw [X,base,Ordinal.mul_div_cancel _ ap.ne',ackExp,←square_principal E,
      log_opow one_lt_omega0,Ordinal.mul_two,add_zero]
  have D2 : (2:O)<a := (show (2:O)<ω by exact_mod_cast natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)
  have G := repaired_singleton_grid_and_small_tail_uncond E AH 2 D2 0 ap
    (by norm_num : (0:O)<2) t.dst S TX
  have Z : logend (2:O)=0 := by simpa only [Nat.cast_two] using finite_logend 2
  rw [Z,empty_tracking_zero_total,add_zero,add_zero] at G
  have k := epsilon_scope_local_principal_before_next (C:=primaryBlock) (s:=s)
    rfl rfl S E AH P (X.symm ▸ upper) (X.symm ▸ PN)
  have D := congrArg Prod.snd (fixed_log (fun y h=>(globalFix y (h.trans primaryBlock.small)).2)
    s P (by rw [base,X]; exact upper) N)
  change (localCountableFix s).2=(localCountableFix t.dst).total at D
  rw [G] at D
  rw [Pair.total,k,D,X,←mul_add]

theorem ack_repaired_wall :
    (trackingPair [] ackVertex).total=fixedOps.nu [ackVertex] (muBase 1 ackVertex)+
      ackVertex*(ackExp ackVertex+2) := by
  have E := ackVertex_eps
  have H := ackVertex_lt.trans_eq HeightChainUpper.host
  have L : 1<muBase 1 ackVertex := by
    rw [ack_arith_cap,ackQ]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one _).bot_lt.ne'⟩
  exact wall_of_local E H L (fun s S X=>cube_local E H.le s S (X.trans ack_lambda))

theorem ack_endpoint_agreement {R : Rows} (hR : presents (·≤2) false R) :
    Agreement R ackVertex := by
  obtain ⟨M,W⟩ := ack_native_exact hR
  have G := grid_of_cap hR ackVertex_lt ackVertex_eps (M.trans ack_arith_cap.symm)
  rw [wall_iff_grid G,ExactWall,W,ackPeak,ack_repaired_wall,ack_arith_cap,←G.2.2 _ (M.symm ▸ le_rfl)]

#print axioms ack_lambda
#print axioms cube_local
#print axioms ack_endpoint_agreement
end
end LogicUnity.CrossRepo.DotWilkenAckermannEndpointRepaired
