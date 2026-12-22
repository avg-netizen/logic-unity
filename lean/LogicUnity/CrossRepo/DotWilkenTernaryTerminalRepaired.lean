import LogicUnity.CrossRepo.DotWilkenTernaryTerminalSquare
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenTernaryTerminalRepaired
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



open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open private local_small_grid_tail one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls

theorem ternaryPlane_lambda {c δ i : O} (B : ternaryPlane c δ i < oneInf stdΩ)
    (CP : 0<c) (C : c<ternaryPlane c δ i) (D : δ<ternaryPlane c δ i) (I : i<ternaryPlane c δ i) :
    let a := ternaryPlane c δ i
    lambdaOp stdΩ (baseΩ a) a=a*(movingExp a c+δ)+logend i := by
  let a := ternaryPlane c δ i
  let g := movingExp a c
  have E := ternaryPlane_eps c δ i
  have P := (one_lt_of_eps E).pos
  have AI : a < infOp 1 := by rwa [infOp_one]
  obtain ⟨AD,Z⟩ := ternaryPlane_data (B.trans (oneInf_lt stdLadder)) C D I
  have N : argD stdΩ a≠0 := by
    rw [AD]
    exact (mul_pos Ω₁_pos ((mul_pos Ω₁_pos (omega0_pos.trans_le le_self_add)).trans_le le_self_add)).ne'
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have MU : muOp stdΩ (baseΩ a) a=(ω:O)^(g+admOffset c δ) := by
    simpa only [muBase,baseΩ_one,arbMode,arbExp] using ternaryPlane_mu B CP C D I
  have av : (ω:O)∣a := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (principal_of_eps E) P.ne' (omega0_le_of_opow_self E)
  have gD : (ω:O)∣g := dvd_mul_of_dvd_left av _
  have Chi : chi (baseΩ a) g=if logend c=0 then 1 else 0 := by
    have L : lastNonzero ([ω+c] : List O)=some (ω+c) := by
      simp [lastNonzero,(omega0_pos.trans_le (le_self_add : ω≤ω+c)).ne']
    have C0 : ω+c<a := ternaryPlane_coeff C
    have C1 : ∀ u∈([ω+c] : List O),u<a := by simpa only [List.mem_singleton,forall_eq] using C0
    have J := chi_polyAt_zero E B L C1
    have E0 : polyAt a [ω+c] 0=g := by simp [polyAt,opow_one,movingExp,g]
    rw [E0] at J
    rw [J]
    simp only [logend_zero_iff_not_limit CP]
    by_cases Q : IsSuccLimit (ω+c) <;> simp [Q]
  change lambdaOp stdΩ (baseΩ a) a=a*(g+δ)+logend i
  rw [(lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) T N).2,Z,MU]
  rcases lt_or_ge δ ω with F|G
  · obtain ⟨m,rfl⟩ := lt_omega0.1 F
    by_cases Z : logend c=0
    · rw [admOffset,if_pos Z,modeExp,if_pos (natCast_lt_omega0 m),←Nat.cast_succ,
      rhoOp_eq (k:=m+1) gD (by rw [mu_log_pow]),Chi,if_pos Z,Nat.add_sub_cancel,baseΩ_zero]
    · rw [admOffset,if_neg Z,rhoOp_eq (k:=m) gD (by rw [mu_log_pow]),Chi,if_neg Z,Nat.sub_zero,baseΩ_zero]
  · have Eq : admOffset c δ=δ := by unfold admOffset; split <;> simp only [modeExp,if_neg G.not_gt]
    have hω : (ω:O)∣limPart δ := dvd_mul_right ω (δ/ω)
    have W : (ω:O)∣g+limPart δ := dvd_add gD hω
    have L := (limPart_le δ).trans_lt D
    have LP := limPart_pos_of_omega_le G
    have Hi : chi (baseΩ a) (g+limPart δ)=0 := by
      rw [chi_add (baseLadder (.inr E)) _ LP.ne']
      exact chi_of_lt (by simpa only [baseΩ_zero] using L)
    obtain ⟨k,hk⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt δ omega0_ne_zero)
    have T : δ=limPart δ+(k:O) := by rw [←hk,limPart_add_mod]
    have X : g+admOffset c δ=g+limPart δ+(k:O) := by rw [add_assoc]; exact congrArg (g+·) (Eq.trans T)
    rw [X,rhoOp_eq (k:=k) W (by rw [mu_log_pow]),Hi,Nat.sub_zero,baseΩ_zero,add_assoc,←T]

theorem arbResid_eq {c δ : O} :
    arbResid c δ=if δ=0 then logend c else logend δ := by
  rcases eq_zero_or_pos δ with rfl|D
  · rw [arbResid_zero,if_pos rfl]
  · rw [if_neg D.ne']
    rcases lt_or_ge δ ω with L|L
    · unfold arbResid admOffset
      split
      · rw [modeExp,if_pos L,innerResid,if_neg (show δ+1≠(0:O) from (lt_add_one δ).bot_lt.ne'),
          finite_logend_add_one]
        obtain ⟨n,rfl⟩ := lt_omega0.1 L
        exact (finite_logend n).symm
      · rw [innerResid,if_neg D.ne']
    · rw [DotWilkenSuccessorOuterSuffix.arbResid_infinite L]

theorem ternary_repaired_local {a c δ i : O} (E : IsEps a) (AH : a≤towerID 1)
    (CP : 0<c) (C : c<a) (D : δ<a) (I : i<a) :
    LocalValue a (a*(movingExp a c+δ)+logend i)
      (arbGrid c a δ+(trackingPair [] (arbResid c δ)).total+(trackingPair [] (logend i)).total) := by
  have a1 := one_lt_of_eps E
  have qA : ω+c<a := (principal_of_eps E)
    ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E)) C
  have R := (Wilken2021.logend_le_self i).trans_lt I
  let r := logend i
  let x := a*δ+r
  let v := a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total
  have X : x<a*a := by
    have L : x<a*(δ+1) := by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 R
    exact L.trans ((isNormal_mul_right a1.pos).strictMono ((NativeMuFirstLevel.eps_limit E a1.pos).add_one_lt D))
  have Z : x=0→v=0 := by
    intro Z0
    have J := add_eq_zero_iff.1 Z0
    have δ0 : δ=0 := (mul_eq_zero.1 J.1).resolve_left a1.pos.ne'
    have L0 : logend (0:O)=0 := by simp [logend]
    change a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total=0
    rw [δ0,J.2,mul_zero,L0,empty_tracking_zero_total,add_zero,add_zero]
  have V := local_small_grid_tail E AH D R
  have W := local_squares_all E AH qA (omega0_pos.trans_le le_self_add) X Z V
  rw [logend_add_tail CP] at W
  have J : a*(movingExp a c+δ)+logend i=a*a*(ω+c)+x := by
    rw [mul_add,movingExp,mul_assoc,add_assoc]
  rw [J]
  have G0 : a*a*(ω+c)+a+a*δ=arbGrid c a δ := by
    rw [arbGrid,arbGridExp,←one_add_eq_modeExp,mul_assoc a a (ω+c),←mul_add_one,←mul_add,add_assoc,movingExp]
  have Eq : (a*a*(ω+c)+a+(trackingPair [] (logend c)).total+v)
      =arbGrid c a δ+(trackingPair [] (arbResid c δ)).total+(trackingPair [] r).total := by
    rw [arbResid_eq]
    rcases eq_zero_or_pos δ with Z|P
    · have L0 : logend (0:O)=0 := by simp [logend]
      have V0 : v=(trackingPair [] r).total := by
        change a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total=_
        rw [Z,L0,mul_zero,empty_tracking_zero_total,add_zero,zero_add]
      rw [Z,mul_zero,add_zero] at G0
      rw [V0,Z,if_pos rfl,←G0]
    · rw [if_neg P.ne']
      have L := trackingPair_empty_total_lt_eps_of_le_BHO E AH _ ((Wilken2021.logend_le_self c).trans_lt C)
      have Abs : (trackingPair [] (logend c)).total+a*δ=a*δ := by
        obtain ⟨z,J⟩ := exists_add_of_le (one_le_iff_pos.2 P)
        rw [J,mul_add,mul_one,←add_assoc,(principal_of_eps E).add_eq_right L]
      calc
        _ = (a*a*(ω+c)+a+((trackingPair [] (logend c)).total+a*δ))+
            (trackingPair [] (logend δ)).total+(trackingPair [] r).total := by
          simp only [v,add_assoc]
        _ = _ := by rw [Abs,G0]
  exact Eq ▸ W

theorem ternary_repaired_wall {c δ i : O} (B : ternaryPlane c δ i<towerID 1)
    (CP : 0<c) (C : c<ternaryPlane c δ i) (D : δ<ternaryPlane c δ i) (I : i<ternaryPlane c δ i) :
    let a := ternaryPlane c δ i
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+arbGrid c a δ+
      (trackingPair [] (arbResid c δ)).total+(trackingPair [] (logend i)).total := by
  let a := ternaryPlane c δ i
  have A := B.trans (towerID_lt_W 1)
  have E := ternaryPlane_eps c δ i
  have L : 1<muBase 1 a := by
    rw [ternaryPlane_mu A CP C D I,arbMode,arbExp]
    exact one_lt_opow.2 ⟨one_lt_omega0,
      ((mul_pos (one_lt_of_eps E).pos (omega0_pos.trans_le le_self_add)).trans_le le_self_add).ne'⟩
  change (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+arbGrid c a δ+
    (trackingPair [] (arbResid c δ)).total+(trackingPair [] (logend i)).total
  rw [add_assoc,add_assoc]
  apply wall_of_local E B L
  intro s S X
  simpa only [add_assoc] using ternary_repaired_local E B.le CP C D I s S
    (X.trans (ternaryPlane_lambda A CP C D I))

#print axioms ternaryPlane_lambda
#print axioms ternary_repaired_local
#print axioms ternary_repaired_wall
end
end LogicUnity.CrossRepo.DotWilkenTernaryTerminalRepaired
