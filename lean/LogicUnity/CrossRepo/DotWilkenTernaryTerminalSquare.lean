import LogicUnity.CrossRepo.DotWilkenAckermannFirstComplete
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenTernaryTerminalSquare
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


theorem square_head_total {a η : O} (E : IsEps a) (AH : a≤towerID 1) (EA : η<a) :
    LocalValue a (a*a*(ω:O)^η)
      (a*a*(ω:O)^η+a+(trackingPair [] η).total) := by
  intro s S X
  let p := a*a*(ω:O)^η
  have base : s.stack.base=a := by rw [S]; rfl
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have P0 : (ω:O)^(a+a+η)=p := by
    rw [opow_add,opow_add,show (ω:O)^a=a from E]
  have P : IsAddPrincipal s.x := by
    rw [X,show a*a*(ω:O)^η=p from rfl,←P0]
    exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have ap : 0<a := a1.pos
  have PA : a*a≤p := (mul_one _).symm.trans_le (mul_le_mul_right
    (one_le_iff_pos.2 (opow_pos _ omega0_pos)) _)
  have upper : a<p := ((mul_one a).symm.trans_lt
    ((isNormal_mul_right ap).strictMono a1)).trans_le PA
  have PN : p<nextEps a := by
    have L := lt_nextEps a
    have Ep := nextEps_isEps a
    have B : (ω:O)^η<nextEps a := by
      have X := (isNormal_opow one_lt_omega0).strictMono (EA.trans L)
      exact X.trans_eq Ep
    exact (epsMult₁₉ Ep).1 ((epsMult₁₉ Ep).1 L L) B
  have N : ¬IsEps s.x := by
    intro F
    change (ω:O)^s.x=s.x at F
    rw [X] at F
    exact PN.not_ge (nextEps_le_of_lt_eps upper F)
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal)
    (by rw [base,X]; exact upper) s.inside P N
  let t := cutCall s _ J.1 J.2
  have T : t.dst.x=a+η := by
    change log ω (s.x/s.stack.base)=a+η
    rw [X,base,mul_assoc,Ordinal.mul_div_cancel _ ap.ne',
      ←show (ω:O)^(a+η)=a*(ω:O)^η from by rw [opow_add,show (ω:O)^a=a from E],
      log_opow one_lt_omega0]
  have G := repaired_singleton_grid_and_small_tail_uncond E AH 1 a1 η EA one_pos t.dst S
    (by simpa only [mul_one] using T)
  have Z : logend (1:O)=0 := by
    have H : logend ((ω:O)^(0:O))=0 := mu_log_pow 0
    simpa only [opow_zero] using H
  rw [mul_one,Z,empty_tracking_zero_total,add_zero] at G
  have k := epsilon_scope_local_principal_before_next (C:=primaryBlock) (s:=s)
    rfl rfl S E AH P (X.symm ▸ upper) (X.symm ▸ PN)
  have D := congrArg Prod.snd (fixed_log (fun y h=>(globalFix y (h.trans primaryBlock.small)).2)
    s P (by rw [base,X]; exact upper) N)
  change (localCountableFix s).2=(localCountableFix t.dst).total at D
  rw [G] at D
  rw [Pair.total,k,D,X,add_assoc]

theorem expValue_le_repeat {w : List O} {η : O} (B : ∀ z∈w,z≤η) :
    expValue w≤(ω:O)^η*(w.length:O) := by
  induction w with
  | nil => simp [expValue]
  | cons u w IH =>
    have U := (isNormal_opow one_lt_omega0).monotone (B u List.mem_cons_self)
    have T := IH (fun z J=>B z (List.mem_cons_of_mem _ J))
    calc
      _ ≤ (ω:O)^η+(ω:O)^η*(w.length:O) := add_le_add U T
      _ = _ := by
        rw [List.length_cons,Nat.cast_succ,show (w.length:O)+1=1+(w.length:O) by
          exact_mod_cast Nat.add_comm w.length 1,mul_add,mul_one]

theorem expValue_pos {w : List O} (N : w≠[]) : 0<expValue w := by
  cases w with
  | nil => exact (N rfl).elim
  | cons u w => exact (opow_pos u omega0_pos).trans_le le_self_add

theorem local_square_word {a x v : O} (E : IsEps a) (AH : a≤towerID 1)
    (X : x<a*a) (Z : x=0→v=0) (V : 0<x→LocalValue a x v)
    {w : List O} (N : w≠[]) (Desc : w.Pairwise (fun u v=>v≤u)) (C : expValue w<a) :
    LocalValue a (a*a*expValue w+x) (a*a*expValue w+a+(trackingPair [] (logend (expValue w))).total+v) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have A2 : (ω:O)^(a+a)=a*a := square_principal E
  have SP : 0<a*a := mul_pos a1.pos a1.pos
  have Prior := trackingPair_empty_total_lt_eps_of_le_BHO E AH
  induction w with
  | nil => exact (N rfl).elim
  | cons u w IH =>
    let p := a*a*(ω:O)^u
    have PX : a*a≤p := (mul_one _).symm.trans_le
      (mul_le_mul_right (one_le_iff_pos.2 (opow_pos _ omega0_pos)) _)
    have PP : (ω:O)^(a+a+u)=p := by rw [opow_add,A2]
    have U : u<a := ((Ordinal.right_le_opow u one_lt_omega0).trans le_self_add).trans_lt C
    have Hp := square_head_total E AH U
    cases w with
    | nil =>
      simp only [expValue,add_zero,mu_log_pow]
      exact LocalValue.add_small PP (X.trans_le PX) Hp Z V
    | cons b w =>
      have Tail : expValue (b::w)<a := le_add_self.trans_lt C
      have D := List.pairwise_cons.1 Desc
      have HT := IH (List.cons_ne_nil _ _) D.2 Tail
      let t := expValue (b::w)
      have TP : 0<t := expValue_pos (List.cons_ne_nil _ _)
      have XT : 0<a*a*t+x := (mul_pos SP TP).trans_le le_self_add
      have G : a*a*expValue (u::b::w)≤p*((u::b::w).length:O) := by
        have A (z : O) (J : z∈u::b::w) : z≤u := by
          rcases List.mem_cons.1 J with rfl|J
          · exact le_rfl
          · exact D.1 z J
        exact (mul_le_mul_right (expValue_le_repeat A) _).trans_eq (mul_assoc _ _ _).symm
      have Bound : p+(a*a*t+x)<p*ω := by
        rw [←add_assoc,←mul_add]
        change a*a*expValue (u::b::w)+x<p*ω
        exact (add_le_add G (le_rfl : x≤x)).trans_lt (by
          have H := repeated_short (X.trans_le PX) (b::w).length
          simpa only [List.length_cons,Nat.cast_succ] using H)
      have Out := LocalValue.head PP XT Bound Hp HT
      have Pb : (ω:O)^(a+a+b)=a*a*(ω:O)^b := by rw [opow_add,A2]
      have Z1 : a+(trackingPair [] u).total<a*a*(ω:O)^b := by
        have L : a+(trackingPair [] u).total<a+a := (add_lt_add_iff_left _).2 (Prior u U)
        have Q : a+a≤a*a := by
          rw [←Ordinal.mul_two]
          exact mul_le_mul_right ((show (2:O)<ω from by exact_mod_cast natCast_lt_omega0 2).le.trans
            (omega0_le_of_opow_self E)) _
        exact L.trans_le (Q.trans ((mul_one _).symm.trans_le
          (mul_le_mul_right (one_le_iff_pos.2 (opow_pos _ omega0_pos)) _)))
      have Abs : a+(trackingPair [] u).total+a*a*t=a*a*t := by
        have T : a*a*t=a*a*(ω:O)^b+a*a*expValue w := by
          change a*a*((ω:O)^b+expValue w)=_
          rw [mul_add]
        rw [T,←add_assoc]
        exact congrArg (·+a*a*expValue w) ((Pb ▸ isPrincipal_add_omega0_opow (a+a+b)).add_eq_right Z1)
      change LocalValue a (p+(a*a*t+x))
        (p+a+(trackingPair [] u).total+(a*a*t+a+(trackingPair [] (logend t)).total+v)) at Out
      have Y : p+(a*a*t+x)=a*a*expValue (u::b::w)+x := by
        rw [←add_assoc,←mul_add]; rfl
      rw [Y] at Out
      have R : p+a+(trackingPair [] u).total+(a*a*t+a+(trackingPair [] (logend t)).total+v)
        =a*a*expValue (u::b::w)+a+(trackingPair [] (logend (expValue (u::b::w)))).total+v := by
        have H : logend (expValue (u::b::w))=logend t :=
          logend_add_tail TP
        rw [H,show a*a*expValue (u::b::w)=p+a*a*t by change a*a*((ω:O)^u+t)=_; rw [mul_add]]
        calc
          _ = p+(a+(trackingPair [] u).total+a*a*t)+a+(trackingPair [] (logend t)).total+v := by
            simp only [add_assoc]
          _ = _ := by rw [Abs]
      exact R ▸ Out

theorem local_squares_all {a c x v : O} (E : IsEps a) (AH : a≤towerID 1)
    (C : c<a) (P : 0<c) (X : x<a*a) (Z : x=0→v=0) (V : 0<x→LocalValue a x v) :
    LocalValue a (a*a*c+x) (a*a*c+a+(trackingPair [] (logend c)).total+v) := by
  obtain ⟨w,Desc,Eq⟩ := canon_expWord c
  have N : w≠[] := by rintro rfl; exact P.ne' Eq.symm
  rw [←Eq]
  exact local_square_word E AH X Z V N Desc (Eq.trans_lt C)

#print axioms square_head_total
#print axioms local_squares_all
end
end LogicUnity.CrossRepo.DotWilkenTernaryTerminalSquare
