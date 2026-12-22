import LogicUnity.CrossRepo.DotWilkenAckermannEndpointRepaired
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenAckermannWeak
open DotWilkenAckermannFirstLocation DotWilkenAckermannEndpointRepaired
open DotWilkenTernaryTerminalComplete DotWilkenAckermannFirstComplete
open DotWilkenOrdinaryWeak (lowBlock)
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
noncomputable section
set_option maxHeartbeats 5500000

open DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomRank DotWilkenBridgeMixedRoomWall
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)

theorem low_argument {δ i : O} (D : δ<phaseB δ i) (B : phaseB δ i<ackVertex)
    (I : i<phaseB δ i) :
    argD stdΩ (phaseB δ i)=phaseArg δ ∧ zetaDeg stdΩ (phaseB δ i)=logend i := by
  have bound : phaseB δ i<Ω :=
    ((B.trans ackVertex_svo).trans svo_lt_oneInf).trans (oneInf_lt stdLadder)
  have base : δ≤phaseB δ 0 :=
    (isNormal_veblenWith_zero G_normal (one_lt_of_eps (G_eps 0)).pos).strictMono.id_le δ
  refine (DotWilkenOrdinaryWeak.lowBlock δ (D.trans bound)).zeta_and_arg_above bound ?_ ?_ I
  · change ∀ c∈([ω,δ] : List O),c≤phaseB δ 0
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact (omega_lt_epsilon (phaseB_eps _ _)).le
    · exact base
  · change ∀ c∈([ω,δ] : List O),c<phaseB δ i
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact omega_lt_epsilon (phaseB_eps _ _)
    · exact D

theorem low_mu_lambda {δ i : O}
    (D0 : δ<phaseB δ i) (B : phaseB δ i<ackVertex) (I : i<phaseB δ i) :
    let a := phaseB δ i
    muBase 1 a=mixedIndex a δ ∧
      lambdaOp stdΩ (baseΩ a) a=a*cutExp a δ+logend i := by
  let a := phaseB δ i
  have E := phaseB_eps δ i
  have aI := (B.trans ackVertex_svo).trans svo_lt_oneInf
  obtain ⟨AD,Z⟩ := low_argument D0 B I
  have Mu := repaired_mu_of_mixed_branch_argument E D0 aI AD
  refine ⟨Mu,?_⟩
  let L := stdLadder
  let M := baseLadder (.inr E)
  have AI : a < infOp 1 := by rwa [infOp_one]
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have Nz : argD stdΩ a≠0 := AD.trans_ne (mul_pos Ω₁_pos
    ((mul_pos Ω₁_pos omega0_pos).trans_le le_self_add)).ne'
  have P : muOp stdΩ (baseΩ a) a=mixedIndex a δ := by
    simpa only [muBase,baseΩ_one] using Mu
  rw [(lemma_3_14a L M (baseΩ_zero a) T Nz).2,P,repaired_mixed_branch_rho E D0,Z]


theorem weak_order_to_ackermann {R : Rows} (hR : presents (·≤2) false R) :
    ∀ b≤ackVertex,WeakCycle R b↔b∈Set.range G := by
  have E := ackVertex_eps
  have W := (le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E)
  have D : Diagonal R ackVertex :=
    ⟨ackVertex_lt.le,E,((isNormal_opow (one_lt_of_eps E)).monotone
      (add_one_le_of_lt W)).trans (ackVertex_native hR).2.2⟩
  have C : Continue R ackVertex := continue_before_high hR ackVertex_lt
    (fun a A E=>below_ackermann_small hR A E)
  exact weak_order_of_continue hR ackVertex_lt (diagonal_weak D) C

theorem low_coordinates {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<ackVertex) (W : WeakCycle R a) (nD : ¬Diagonal R a) :
    ∃ δ<a,∃ i<a,phaseB δ i=a ∧ muVal R a=mixedIndex a δ := by
  obtain ⟨AH,E,Q⟩ := W
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have N : muVal R a<a^(ω+1) := lt_of_not_ge
    (fun H=>nD ⟨AH,E,H⟩)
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
  have H := mixed_iff_above_coefficient hR ackVertex_lt.le (weak_order_to_ackermann hR)
  obtain ⟨_,i,I⟩ := (H δ _ B.le).1 Host
  have F : i<a := ((phaseB_normal δ).strictMono.le_apply.trans_eq I).lt_of_ne fun J=>by
    have Fix : veblenWith G δ a=a := J ▸ I
    have X := (H (δ+1) _ B.le).2
      ⟨(NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D,
        (mixed_veblen_range_succ_iff_fixed δ a).2 Fix⟩
    exact L.not_gt ((mixed_next_iff_strict hR AH E).1 X.2.2.2)
  exact ⟨δ,D,i,F,I,L⟩

theorem weak_grid {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<ackVertex) (W : WeakCycle R a) : GridAgreement R a := by
  by_cases D : Diagonal R a
  · exact all_diagonal_grid_below_ackermann hR B D
  obtain ⟨δ,d,i,I,rfl,L⟩ := low_coordinates hR B W D
  exact grid_of_cap hR (B.trans ackVertex_lt) W.2.1 (L.trans (low_mu_lambda d B I).1.symm)

theorem skip_end (δ j : O) : logend (skip δ+j)=logend j := by
  rcases eq_zero_or_pos j with rfl|h
  · rw [add_zero]
    unfold skip
    split
    · rfl
    · simpa only [zero_add,Nat.cast_zero,Nat.cast_one,nat_log] using
        (nat_log 1).trans (nat_log 0).symm
  exact logend_add_tail h

theorem mixed_wall_position {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (W : ω≤δ) (D : δ<phaseB δ i) (B : phaseB δ i<ackVertex)
    (M : muVal R (phaseB δ i)=mixedIndex (phaseB δ i) δ) :
    let a := phaseB δ i
    lhVal a=mixedGrid R a δ+lhVal (logend δ+logend i) := by
  have S : skip δ≤ i := by
    unfold skip
    split
    · exact zero_le
    · next q => exact one_le_iff_pos.2 (pos_of_ne_zero (fun hi=>q (hi ▸ D)))
  obtain ⟨k,rfl⟩ := exists_add_of_le S
  let f := aboveBranch δ
  let e := prefixIso f (above_strict δ) (MixedHost R δ)
    (fun b A=>(mixed_iff_above_coefficient hR ackVertex_lt.le (weak_order_to_ackermann hR)
      δ b (A.trans B.le)).trans (above_range δ b).symm)
  let j : Set.Iio (k+1) := ⟨k,lt_add_one k⟩
  have Wall := exact_mixed_terminal_wall_in_native_host_order hR W e.symm (e j) M
  rw [e.symm_apply_apply] at Wall
  dsimp only
  rw [skip_end]
  exact Wall


theorem exact_ordinary_native_wall_through_lower_section {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (I : G i<ackVertex) (P : i<G i) :
    let a := G i
    let d := RnWilken2006Veblen.logend i
    muVal R a=a^ω ∧ d<a ∧ lhVal a=a^ω+a*(a*ω+1)+(1+lhVal d) := by
  let a := G i
  let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  let e := prefixIso G G_normal.strictMono (WeakCycle R)
    (fun b B=>(weak_order_to_ackermann hR) b (B.trans I.le))
  let b := e j
  have BE : b.1=a := rfl
  have EI : (e.symm b).1=i := by dsimp only [b]; rw [e.symm_apply_apply]
  let d := RnWilken2006Veblen.logend i
  obtain ⟨BH,E,T⟩ := (weak_order_to_ackermann hR) a I.le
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
    {n : ℕ} {i : O} (B : branch (n+1) i<ackVertex) (P : i<branch (n+1) i) :
    let a := branch (n+1) i
    let d := RnWilken2006Veblen.logend i
    muVal R a=phaseIndex a n ∧ d<a ∧ lhVal a=phaseCrest R a n+lhVal d := by
  let a := branch (n+1) i
  let e := prefixIso (branch (n+1)) (branch_normal _).strictMono (PhaseCycle R n)
    (fun b J=>finite_native_phase_exactly_arithmetic_if_weak_order_exact hR
      ackVertex_lt.le (weak_order_to_ackermann hR) n b (J.trans B.le))
  let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  let b := e j
  have BE : b.1=a := rfl
  have EI : (e.symm b).1=i := by dsimp only [b]; rw [e.symm_apply_apply]
  have Low := (finite_native_phase_exactly_arithmetic_if_weak_order_exact hR ackVertex_lt.le
    (weak_order_to_ackermann hR) n a B.le).2 ⟨i,rfl⟩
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
    {i : O} (B : G i < ackVertex) (P : i < G i) :
    let a := G i
    let r := logend i
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j ≤ muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧ r < a ∧
      (lhVal a=(trackingPair [] a).total ↔ lhVal r=(trackingPair [] r).total) := by
  let a := G i
  have AH := B.trans ackVertex_lt
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have AB := (B.trans ackVertex_lt).trans_eq HeightChainUpper.host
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


theorem low_positive_wall {δ i : O} (D : δ<phaseB δ i) (B : phaseB δ i<ackVertex)
    (I : i<phaseB δ i) (P : 0<δ) :
    let a := phaseB δ i
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+
      (a*(if δ<ω then cutExp a δ+1 else cutExp a δ)+
        (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total) := by
  intro a
  have E := phaseB_eps δ i
  have H : a<towerID 1 := (B.trans ackVertex_lt).trans_eq HeightChainUpper.host
  obtain ⟨M,Lam⟩ := low_mu_lambda D B I
  have L : 1<muBase 1 a := by
    rw [M,mixedIndex,cutExp]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_of_pos_right _ P).bot_lt.ne'⟩
  apply wall_of_local E H L
  intro s S X
  have RA := (logend_le_self i).trans_lt I
  rw [Lam] at X
  split
  · next h =>
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
    cases n with
    | zero => simp at P
    | succ n =>
      rw [nat_log,show (trackingPair [] 0).total=0 from zero_wall.symm.trans lhVal_zero,add_zero]
      exact finite_cap_with_residual_total E H.le RA s S X
  · next h =>
    exact repaired_mixed_cap_with_residual_total_uncond E H.le (le_of_not_gt h) D RA s S X

theorem low_positive_native {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (D : δ<phaseB δ i) (B : phaseB δ i<ackVertex)
    (I : i<phaseB δ i) (P : 0<δ) (M : muVal R (phaseB δ i)=mixedIndex (phaseB δ i) δ) :
    let a := phaseB δ i
    lhVal a=nuVal R a (muVal R a)+
      (a*(if δ<ω then cutExp a δ+1 else cutExp a δ)+lhVal (logend δ)+lhVal (logend i)) := by
  dsimp only
  split
  · next h =>
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
    cases n with
    | zero => simp at P
    | succ n =>
      obtain ⟨N,_,W⟩ := exact_positive_native_wall_through_lower_section hR (n:=n) (i:=i) B I
      change muVal R (phaseB _ i)=_ at N
      rw [nat_log,lhVal_zero,add_zero,N]
      rw [two_logend_definitions_agree] at W
      simpa only [branch,phaseB,phaseCrest,phaseSpan,phaseExp,cutExp,Nat.cast_succ,add_assoc] using W
  · next h =>
    have A0 := B.trans (ackVertex_lt.trans (nativeChainIndex_lt_A 1))
    have Y := lhVal_add ((logend_le_self δ).trans_lt (D.trans A0))
      ((logend_le_self i).trans_lt (I.trans A0))
    rw [mixed_wall_position hR (le_of_not_gt h) D B M,M,mixedGrid,cutGrid,Y,add_assoc,add_assoc]

theorem low_positive_iff {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (D : δ<phaseB δ i) (B : phaseB δ i<ackVertex)
    (I : i<phaseB δ i) (P : 0<δ) (M : muVal R (phaseB δ i)=mixedIndex (phaseB δ i) δ) :
    Agreement R (phaseB δ i) ↔
      lhVal (logend δ)+lhVal (logend i)=
        (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total := by
  have G := grid_of_cap hR (B.trans ackVertex_lt) (phaseB_eps _ _)
    (M.trans (low_mu_lambda D B I).1.symm)
  rw [wall_iff_grid G,ExactWall,low_positive_native hR D B I P M,low_positive_wall D B I P,
    ←G.2.1,←G.2.2 _ le_rfl,add_right_inj,add_assoc,add_assoc,add_right_inj]



#print axioms weak_order_to_ackermann
#print axioms weak_grid
#print axioms ordinary_branch_comparison_through_lower_section
#print axioms low_positive_iff
end
end LogicUnity.CrossRepo.DotWilkenAckermannWeak
