import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWall
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakOrder
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNativeWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak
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
noncomputable section
set_option maxHeartbeats 5500000

theorem exact_ordinary_native_wall_before_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (I : G i<secOmegaSuccZero) (P : i<G i) :
    let a := G i
    let d := RnWilken2006Veblen.logend i
    muVal R a=a^ω ∧ d<a ∧ lhVal a=a^ω+a*(a*ω+1)+(1+lhVal d) := by
  let a := G i
  let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  let e := prefixIso G G_normal.strictMono (WeakCycle R)
    (fun b B=>(actual_weak_order_through_first_diagonal hR).2 b (B.trans I.le))
  let b := e j
  have BE : b.1=a := rfl
  have EI : (e.symm b).1=i := by dsimp only [b]; rw [e.symm_apply_apply]
  let d := RnWilken2006Veblen.logend i
  obtain ⟨BH,E,T⟩ := (actual_weak_order_through_first_diagonal hR).2 a I.le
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
  have iff (η : O) (L : 1+η<a) : Room R a (kappaVal R (1+η)) ↔ η≤d := by
    change Room R b.1 (kappaVal R (1+η)) ↔ η≤d
    rw [weak_cycle_room_iff_position_divisibility hR e.symm η b L,EI,
      RnWilken2006Veblen.le_logend_iff]
    rcases eq_zero_or_pos η with rfl|L
    · simp
    · simp only [L.ne',false_or]
      exact ⟨fun ⟨Q,W⟩=>⟨W,fun _=>Q⟩,fun ⟨W,Q⟩=>⟨Q L,W⟩⟩
  have Lo := (weak_cycle_room_at_root_iff_room_at_wall hR BH E T
    (zero_lt_one.trans_le le_self_add) D0).1 ((iff d D0).2 le_rfl)
  have Hi : lhVal a≤crest R a+lhVal (1+d) := le_of_not_gt fun N=>by
    have P0 : crest R a+(lhVal (1+d)+1)≤lhVal a := by
      rw [←add_assoc]; exact add_one_le_of_lt N
    have X : (1:O)+(d+1)=(1+d)+1 := by rw [add_assoc]
    have E0 := kappaVal_succ hR ((X.symm.trans_lt D1).trans bA)
    have Q : Room R a (kappaVal R (1+(d+1))) := by
      refine ⟨(kappaVal_strictMono hR D1 bA).trans_eq K,?_⟩
      rw [X,E0]
      simpa only [crest,offset,add_zero,add_assoc] using P0
    exact (lt_add_one d).not_ge ((iff (d+1) D1).1 Q)
  have W : lhVal a=crest R a+lhVal (1+d) :=
    Hi.antisymm (by simpa only [crest,offset,add_zero,add_assoc] using Lo.2)
  have Pow := idx_power E
  have Nu := nuVal_power_exact_through_first_cycles hR bA E
    (le_rfl : a*ω≤a*ω) (mul_pos b1.pos omega0_pos) (Pow.trans_le T)
  change (ω:O)^(a*ω)=a^ω at Pow
  rw [K,Pow] at Nu
  have Abs : a*a^ω=a^ω := by
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
  have Eq : nuVal R a (idx a)=a^ω := by rw [idx_power E]; exact Nu.trans Abs
  rw [crest,offset,add_zero,Eq,lhVal_add (b1.trans bA) (D.trans bA),lhVal_one] at W
  exact ⟨M,D,W⟩

theorem exact_positive_native_wall_before_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {i : O} (B : branch (n+1) i<secOmegaSuccZero) (P : i<branch (n+1) i) :
    let a := branch (n+1) i
    let d := RnWilken2006Veblen.logend i
    muVal R a=phaseIndex a n ∧ d<a ∧ lhVal a=phaseCrest R a n+lhVal d := by
  let a := branch (n+1) i
  let e := prefixIso (branch (n+1)) (branch_normal _).strictMono (PhaseCycle R n)
    (fun b J=>finite_native_phase_exactly_arithmetic_if_weak_order_exact hR
      arithmetic_diagonal_below_native_host.le (actual_weak_order_through_first_diagonal hR).2 n b (J.trans B.le))
  let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  let b := e j
  have BE : b.1=a := rfl
  have EI : (e.symm b).1=i := by dsimp only [b]; rw [e.symm_apply_apply]
  have AH := B.trans arithmetic_diagonal_below_native_host
  have E := branch_eps (n+1) i
  have Low := (finite_native_phase_exactly_arithmetic_if_weak_order_exact hR arithmetic_diagonal_below_native_host.le
    (actual_weak_order_through_first_diagonal hR).2 n a B.le).2 ⟨i,rfl⟩
  have M : muVal R a=phaseIndex a n := by
    apply le_antisymm _ Low.2.2
    by_contra! N
    have X := (phase_cycle_overshoot_iff_position_eq_base hR e.symm b).1 N
    exact P.ne (EI.symm.trans (X.trans BE))
  have W := phase_wall_exact_residual hR e.symm b (show muVal R b.1=phaseIndex b.1 n from M)
  dsimp only at W
  rw [EI,BE] at W
  exact ⟨M,W⟩

theorem repaired_positive_finite_branch_wall_before_diagonal {n : ℕ} {i : O}
    (B : branch (n+1) i < secOmegaSuccZero) (P : i < branch (n+1) i) :
    let a := branch (n+1) i
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+a*(phaseExp a n+1)+
      (trackingPair [] (logend i)).total := by
  let a := branch (n+1) i
  have E : IsEps a := branch_eps (n+1) i
  have H := (B.trans arithmetic_diagonal_below_native_host).trans_eq HeightChainUpper.host
  have I := eps_first_sector_bho_inf H.le
  let T := singletonScope a E I
  let l := lambdaOp stdΩ (baseΩ a) a
  have Cap : T.stack.cap=l := by rw [show T.stack.cap=lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a from rfl,
    DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
  have inside : l < infOp a := by
    simpa only [l,baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) I
  let s : State primaryBlock := ⟨T.stack,l,T.legal,Cap.ge,inside⟩
  have F := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] l=localCountableFix s at F
  have RA : logend i < a := (logend_le_self i).trans_lt P
  have D : ((n+1:ℕ):O)<secOmegaSuccZero :=
    (natCast_lt_omega0 (n+1)).trans_le (omega0_le_of_opow_self arithmetic_diagonal_eps)
  have AR : phaseB ((n+1:ℕ):O) i=a := rfl
  obtain ⟨M,Lambda⟩ := repaired_mixed_branch_mu_lambda D (AR.trans_lt B) (P.trans_eq AR.symm)
  change muBase 1 a=mixedIndex a ((n+1:ℕ):O) at M
  change lambdaOp stdΩ (baseΩ a) a=a*(a*ω+((n+1:ℕ):O))+logend i at Lambda
  have L := finite_cap_with_residual_total E H.le RA s rfl Lambda
  have Lo : 1 < muBase 1 a := by
    rw [M,mixedIndex,cutExp]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos n)).bot_lt.ne'⟩
  have U := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H
  have V := repaired_principal_nu_next_epsilon E H.le (muBase_principal 1 a) Lo le_rfl
    U.le T (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have AB : a+a*muBase 1 a=a*muBase 1 a := by
    rw [←show a*(1+muBase 1 a)=a+a*muBase 1 a by rw [mul_add,mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  change (trackingPair [] a).total=_
  rw [global_epsilon_wall_formula E I Lo,first_sector_epsilon_grid_identity E H.le,V,
    ←add_assoc,AB,show lambdaOp stdΩ (baseΩ a) a=l from rfl,F,L,←add_assoc]
  simp only [phaseExp,Nat.cast_add,Nat.cast_one,←add_assoc,a]

theorem positive_finite_branch_comparison_before_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {i : O} (B : branch (n+1) i < secOmegaSuccZero) (P : i < branch (n+1) i) :
    let a := branch (n+1) i
    let r := logend i
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j ≤ muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧ r < a ∧
      (lhVal a=(trackingPair [] a).total ↔ lhVal r=(trackingPair [] r).total) := by
  let a := branch (n+1) i
  have E := branch_eps (n+1) i
  have AH := B.trans arithmetic_diagonal_below_native_host
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have HB := ((B.trans arithmetic_diagonal_below_native_host).trans_eq HeightChainUpper.host).le
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨N,RA,W⟩ := exact_positive_native_wall_before_diagonal hR B P
  have D : ((n+1:ℕ):O)<secOmegaSuccZero :=
    (natCast_lt_omega0 (n+1)).trans_le (omega0_le_of_opow_self arithmetic_diagonal_eps)
  have AR : phaseB ((n+1:ℕ):O) i=a := rfl
  have J := (repaired_mixed_branch_mu_lambda D (AR.trans_lt B) (P.trans_eq AR.symm)).1
  have L : muBase 1 a=phaseIndex a n := by
    rw [AR] at J
    simpa only [mixedIndex,cutExp,phaseIndex,phaseExp,Nat.cast_add,Nat.cast_one,add_assoc] using J
  have M := N.trans L.symm
  have Nu (j : O) (J : j ≤ muVal R a) :=
    native_repaired_nu_entire_common_domain hR aA E HB K j J (J.trans_eq M)
  have U := repaired_positive_finite_branch_wall_before_diagonal B P
  dsimp only at U
  rw [←M,←Nu _ le_rfl,N] at U
  rw [two_logend_definitions_agree] at RA W
  refine ⟨K.trans (first_sector_epsilon_grid_identity E HB).symm,M,Nu,RA,?_⟩
  rw [W,U,phaseCrest,phaseSpan]
  exact ⟨fun Q=>add_left_cancel Q,fun Q=>by rw [Q]⟩

theorem ordinary_branch_comparison_before_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (B : G i < secOmegaSuccZero) (P : i < G i) :
    let a := G i
    let r := logend i
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j ≤ muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧ r < a ∧
      (lhVal a=(trackingPair [] a).total ↔ lhVal r=(trackingPair [] r).total) := by
  let a := G i
  have AH := B.trans arithmetic_diagonal_below_native_host
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have AB := (B.trans arithmetic_diagonal_below_native_host).trans_eq HeightChainUpper.host
  have E := G_eps i
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Z : phaseB 0 i=a := by simp [phaseB,veblenWith_zero,a]
  have B' := Z.trans_lt B
  have P' := P.trans_eq Z.symm
  obtain ⟨MR,Lam⟩ := repaired_mixed_branch_mu_lambda (one_lt_of_eps arithmetic_diagonal_eps).pos B' P'
  have W : muBase 1 a=a^ω := by simpa only [Z,mixedIndex,cutExp,add_zero,opow_mul,show (ω:O)^a=a from E] using MR
  obtain ⟨M,L,N⟩ := exact_ordinary_native_wall_before_diagonal hR B P
  rw [two_logend_definitions_agree] at L N
  simp only [Z,cutExp,add_zero] at Lam
  have T := exact_cycle_wall_with_given_tail_below_BHO E AB.le L W Lam
  refine ⟨K.trans (first_sector_epsilon_grid_identity E AB.le).symm,M.trans W.symm,?_,L,?_⟩
  · intro j J
    exact native_repaired_nu_entire_common_domain hR aA E AB.le K j J (J.trans_eq (M.trans W.symm))
  · rw [N,T]
    exact ⟨fun H=>add_left_cancel (add_left_cancel H),fun H=>by rw [H]⟩

theorem weak_before_diagonal_is_an_arithmetic_terminal_branch {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<secOmegaSuccZero) (W : WeakCycle R a) :
    ∃ δ<a,∃ i<a,phaseB δ i=a ∧ muVal R a=mixedIndex a δ := by
  obtain ⟨AH,E,Q⟩ := W
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have N : muVal R a<a^(ω+1) := lt_of_not_ge
    (fun H=>B.not_ge ((actual_weak_order_through_first_diagonal hR).1.2 ⟨AH,E,H⟩))
  obtain ⟨u,_,MU⟩ := muVal_exists_opow hR AA E
  have OP : (ω:O)^(a*ω+a)=a^(ω+1) := by
    rw [←mul_add_one,opow_mul,show (ω:O)^a=a from E]
  have U : a*ω≤u := (isNormal_opow one_lt_omega0).strictMono.le_iff_le.1
    ((idx_power E).trans_le (Q.trans_eq MU))
  have V : u<a*ω+a := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1
    (MU.symm.trans_lt (N.trans_eq OP.symm))
  obtain ⟨δ,Eq⟩ := exists_add_of_le U
  have D : δ<a := (add_lt_add_iff_left _).1 (Eq.symm.trans_lt V)
  have L : muVal R a=mixedIndex a δ := MU.trans (congrArg ((ω:O)^·) Eq)
  have Host : MixedHost R δ a := ⟨D,AH,E,L.ge⟩
  obtain ⟨i,I⟩ := (exact_mixed_host_sets_through_first_diagonal hR (D.trans B) B.le).1 Host
  have F : i<a := ((phaseB_normal δ).strictMono.le_apply.trans_eq I).lt_of_ne fun J=>by
    have Fix : veblenWith G δ a=a := J ▸ I
    have X := (exact_mixed_host_sets_through_first_diagonal hR
      (((NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D).trans B) B.le).2
      ((mixed_veblen_range_succ_iff_fixed δ a).2 Fix)
    exact L.not_gt ((mixed_next_iff_strict hR AH E).1 X.2.2.2)
  exact ⟨δ,D,i,F,I,L⟩

theorem actual_weak_comparison_below_first_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<secOmegaSuccZero) (W : WeakCycle R a) :
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧
      ((∀ b<a,lhVal b=(trackingPair [] b).total)→lhVal a=(trackingPair [] a).total) := by
  obtain ⟨δ,D,i,I,Eq,_⟩ := weak_before_diagonal_is_an_arithmetic_terminal_branch hR B W
  subst a
  rcases lt_or_ge δ ω with Fin|Wide
  · obtain ⟨n,DN⟩ := lt_omega0.1 Fin
    cases n with
    | zero =>
      have Z : δ=0 := by simpa only [Nat.cast_zero] using DN
      have X : phaseB δ i=G i := by simp [Z,phaseB,veblenWith_zero]
      rw [X] at B I ⊢
      obtain ⟨K,M,N,r,F⟩ := ordinary_branch_comparison_before_diagonal hR B I
      exact ⟨K,M,N,fun H=>F.2 (H _ r)⟩
    | succ n =>
      have X : phaseB δ i=branch (n+1) i := by rw [DN]; rfl
      rw [X] at B I ⊢
      obtain ⟨K,M,N,r,F⟩ := positive_finite_branch_comparison_before_diagonal hR B I
      exact ⟨K,M,N,fun H=>F.2 (H _ r)⟩
  · have M := full_mixed_branch_mu_agreement_before_diagonal hR Wide (D.trans B) B I
    have AH := B.trans arithmetic_diagonal_below_native_host
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le (phaseB_eps δ i)
    have H : phaseB δ i≤towerID 1 := (AH.trans_eq HeightChainUpper.host).le
    exact ⟨K.trans (first_sector_epsilon_grid_identity (phaseB_eps δ i) H).symm,M.1,
      fun j J=>native_repaired_nu_entire_common_domain hR (AH.trans (nativeChainIndex_lt_A 1))
        (phaseB_eps δ i) H K j J (J.trans_eq M.1),
      fun Prior=>(mixed_branch_full_agreement_of_earlier_wall_agreement hR Wide B D I Prior).2.2.2⟩

theorem no_first_wall_mismatch_at_weak_below_first_diagonal {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (B : a<secOmegaSuccZero) (W : WeakCycle R a)
    (Prior : ∀ b<a,lhVal b=(trackingPair [] b).total) : lhVal a=(trackingPair [] a).total :=
  (actual_weak_comparison_below_first_diagonal hR B W).2.2.2 Prior

#print axioms weak_before_diagonal_is_an_arithmetic_terminal_branch
#print axioms actual_weak_comparison_below_first_diagonal
#print axioms no_first_wall_mismatch_at_weak_below_first_diagonal
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak
