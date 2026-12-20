import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakLowOrder
import LogicUnity.CrossRepo.WilkenLocationLowOrder

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenOrdinaryWeak
open WilkenLocation DotWilkenLimitDiagonal DotWilkenLimitDiagonalAgreement DotWilkenFinitePlanesRanges DotWilkenFinitePlanesMu DotWilkenFinitePlanesComplete
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomClassification
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeWeakCycleRoomOrder DotWilkenBridgeTransfiniteWeakOrder
open DotWilkenBridgeHighStarts
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeLimitWeakSolved
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartComparison
open DotWilkenBridgeUniformRestartReduction
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeWeakDiagonalConsequences
open DotWilkenBridgeMixedBranchArgument DotWilkenBridgeMixedBranchMu DotWilkenBridgeMixedBranchWall
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapExact DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomReduction DotWilkenBridgeMixedRoomOrder
open DotWilkenBridgeTransfiniteStrictWall DotWilkenBridgeNextCycleFull
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeFiniteBranchWallsTracking
open DotWilkenBridgeOrdinaryWallLogEnd
open DotWilkenBridgeSecondTowerTheta (Ω)
open HeightThetaSvo hiding O
open Wilken2021W22Witness
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead
open WilkenBridgeBelowBHOPriorElimination
open private omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomRank DotWilkenBridgeMixedRoomWall
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
noncomputable section
set_option maxHeartbeats 5500000

theorem exact_ordinary_native_wall_through_lower_section {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (I : G i<limitVertex) (P : i<G i) :
    let a := G i
    let d := RnWilken2006Veblen.logend i
    muVal R a=a^ω ∧ d<a ∧ lhVal a=a^ω+a*(a*ω+1)+(1+lhVal d) := by
  let a := G i
  let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  let e := prefixIso G G_normal.strictMono (WeakCycle R)
    (fun b B=>(weak_order_to_limit hR) b (B.trans I.le))
  let b := e j
  have BE : b.1=a := rfl
  have EI : (e.symm b).1=i := by dsimp only [b]; rw [e.symm_apply_apply]
  let d := RnWilken2006Veblen.logend i
  obtain ⟨BH,E,T⟩ := (weak_order_to_limit hR) a I.le
    |>.2 ⟨i,rfl⟩
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have M := (le_of_not_gt fun X=>by
    have Z := (weak_cycle_strict_iff_position_eq_base hR e.symm b).1 X
    exact P.ne (EI.symm.trans (Z.trans BE))).antisymm T
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  have D : d<a := (RnWilken2006Veblen.logend_le_self i).trans_lt P
  have b1 := one_lt_of_eps E
  have Lim := NativeMuFirstLevel.eps_limit E b1.pos
  have D0 : 1+d<a := (principal_of_eps E) b1 D
  have D1 : 1+(d+1)<a := by rw [←add_assoc]; exact Lim.add_one_lt D0
  have iff (η : O) (L : 1+η<a) : DotWilkenBridgeNativeCycleLimitRoom.Room R a (kappaVal R (1+η)) ↔ η≤d := by
    change DotWilkenBridgeNativeCycleLimitRoom.Room R b.1 (kappaVal R (1+η)) ↔ η≤d
    rw [weak_cycle_room_iff_position_divisibility hR e.symm η b L,EI,
      RnWilken2006Veblen.le_logend_iff]
    rcases eq_zero_or_pos η with rfl|L
    · simp
    · simp only [L.ne',false_or]
      exact ⟨fun ⟨Q,W⟩=>⟨W,fun _=>Q⟩,fun ⟨W,Q⟩=>⟨Q L,W⟩⟩
  have Lo := (weak_cycle_room_at_root_iff_room_at_wall hR BH E T
    (zero_lt_one.trans_le le_self_add) D0).1 ((iff d D0).2 le_rfl)
  have Hi : lhVal a≤DotWilkenBridgeNativeCycleLimitRoom.crest R a+lhVal (1+d) := le_of_not_gt fun N=>by
    have P0 : DotWilkenBridgeNativeCycleLimitRoom.crest R a+(lhVal (1+d)+1)≤lhVal a := by
      rw [←add_assoc]; exact add_one_le_of_lt N
    have X : (1:O)+(d+1)=(1+d)+1 := by rw [add_assoc]
    have E0 := kappaVal_succ hR ((X.symm.trans_lt D1).trans bA)
    have Q : DotWilkenBridgeNativeCycleLimitRoom.Room R a (kappaVal R (1+(d+1))) := by
      refine ⟨(kappaVal_strictMono hR D1 bA).trans_eq K,?_⟩
      rw [X,E0]
      simpa only [DotWilkenBridgeNativeCycleLimitRoom.crest,DotWilkenBridgeNativeCycleLimitRoom.offset,add_zero,add_assoc] using P0
    exact (lt_add_one d).not_ge ((iff (d+1) D1).1 Q)
  have W : lhVal a=DotWilkenBridgeNativeCycleLimitRoom.crest R a+lhVal (1+d) :=
    Hi.antisymm (by simpa only [DotWilkenBridgeNativeCycleLimitRoom.crest,DotWilkenBridgeNativeCycleLimitRoom.offset,add_zero,add_assoc] using Lo.2)
  have Pow := idx_power E
  have Nu := nuVal_power_exact_through_first_cycles hR bA E
    (le_rfl : a*ω≤a*ω) (mul_pos b1.pos omega0_pos) (Pow.trans_le T)
  change (ω:O)^(a*ω)=a^ω at Pow
  rw [K,Pow] at Nu
  have Abs : a*a^ω=a^ω := by
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
  have Eq : nuVal R a (idx a)=a^ω := by rw [idx_power E]; exact Nu.trans Abs
  rw [DotWilkenBridgeNativeCycleLimitRoom.crest,DotWilkenBridgeNativeCycleLimitRoom.offset,add_zero,Eq,lhVal_add (b1.trans bA) (D.trans bA),lhVal_one] at W
  exact ⟨M,D,W⟩

theorem exact_positive_native_wall_through_lower_section {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {i : O} (B : branch (n+1) i<limitVertex) (P : i<branch (n+1) i) :
    let a := branch (n+1) i
    let d := RnWilken2006Veblen.logend i
    muVal R a=phaseIndex a n ∧ d<a ∧ lhVal a=phaseCrest R a n+lhVal d := by
  let a := branch (n+1) i
  let e := prefixIso (branch (n+1)) (branch_normal _).strictMono (PhaseCycle R n)
    (fun b J=>finite_native_phase_exactly_arithmetic_if_weak_order_exact hR
      limitVertex_lt.le (weak_order_to_limit hR) n b (J.trans B.le))
  let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  let b := e j
  have BE : b.1=a := rfl
  have EI : (e.symm b).1=i := by dsimp only [b]; rw [e.symm_apply_apply]
  have Low := (finite_native_phase_exactly_arithmetic_if_weak_order_exact hR limitVertex_lt.le
    (weak_order_to_limit hR) n a B.le).2 ⟨i,rfl⟩
  have M : muVal R a=phaseIndex a n := by
    apply le_antisymm _ Low.2.2
    by_contra! N
    have X := (phase_cycle_overshoot_iff_position_eq_base hR e.symm b).1 N
    exact P.ne (EI.symm.trans (X.trans BE))
  have W := phase_wall_exact_residual hR e.symm b (show muVal R b.1=phaseIndex b.1 n from M)
  dsimp only at W
  rw [EI,BE] at W
  exact ⟨M,W⟩

theorem ordinary_branch_comparison_through_lower_section {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (B : G i < limitVertex) (P : i < G i) :
    let a := G i
    let r := logend i
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j ≤ muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧ r < a ∧
      (lhVal a=(trackingPair [] a).total ↔ lhVal r=(trackingPair [] r).total) := by
  let a := G i
  have AH := B.trans limitVertex_lt
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have AB := (B.trans limitVertex_lt).trans_eq HeightChainUpper.host
  have E := G_eps i
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Z : phaseB 0 i=a := by simp [phaseB,veblenWith_zero,a]
  have B' := Z.trans_lt B
  have P' := P.trans_eq Z.symm
  obtain ⟨MR,Lam⟩ := low_mu_lambda (one_lt_of_eps (phaseB_eps _ _)).pos B' P'
  have W : muBase 1 a=a^ω := by simpa only [Z,mixedIndex,cutExp,add_zero,opow_mul,show (ω:O)^a=a from E] using MR
  obtain ⟨M,L,N⟩ := exact_ordinary_native_wall_through_lower_section hR B P
  rw [two_logend_definitions_agree] at L N
  simp only [Z,cutExp,add_zero] at Lam
  have T := exact_cycle_wall_with_given_tail_below_BHO E AB.le L W Lam
  refine ⟨K.trans (first_sector_epsilon_grid_identity E AB.le).symm,M.trans W.symm,?_,L,?_⟩
  · intro j J
    exact native_repaired_nu_entire_common_domain hR aA E AB.le K j J (J.trans_eq (M.trans W.symm))
  · rw [N,T]
    exact ⟨fun H=>add_left_cancel (add_left_cancel H),fun H=>by rw [H]⟩

#print axioms exact_ordinary_native_wall_through_lower_section
#print axioms exact_positive_native_wall_through_lower_section
#print axioms ordinary_branch_comparison_through_lower_section
end
end LogicUnity.CrossRepo.DotWilkenOrdinaryWeak
