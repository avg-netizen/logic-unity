import LogicUnity.CrossRepo.DotWilkenBridgeTernaryFinite
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteFanMin
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryClosure

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryArithMinimal
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeTernaryFinite
open Wilken2021W22Witness
open Wilken2021W26PrincipalComponents (nu_fiber)
open Wilken2021W37FullLocalNu (fullNu fullNu_principal)
open Wilken2021W54TrackingEvaluation
open Wilken2021W26PrincipalComponents hiding O
open Wilken2021W45FirstSegmentKappaDepth
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W69LocalMultipleKappa (local_finite_multiples)
open Wilken2021W37FullLocalNu (fullNu_successor depthOffset queried dualAt)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeHighStarts
open HeightThetaGammaZero (theta_std_two_one_Omega1)
open HeightStopsTernaryVeblen (theta_std_two_zero_opow_two_mul_nat)
open HeightThetaSvo (omega0_lt_Ω₁ bigTheta_std_two_three_one)
open RnTernaryVeblen (sec_lt_phiOmega00)

private theorem argClosed (n : ℕ) : UpperClosed stdΩ 0 (arg n) := by
  have B : stdΩ 1<dom stdΩ 2 1 := by
    rw [dom,if_neg (by decide : ¬ 1+1<(2:ℕ))]
    exact stdLadder.lt_succ 1
  have K := (thetaLim_eq_of_lt_dom stdLadder (by decide : (1:ℕ)<2) B).trans
    theta_std_two_one_Omega1
  have C : UpperClosed stdΩ 0 (Ω*Ω) := by
    change UpperClosed stdΩ 0 (stdΩ 1*stdΩ 1)
    rw [←K]
    exact .theta (by decide) ((stdLadder.lt_succ 1).trans (Omega_lt_thetaLimSup stdLadder 1))
      (UpperClosed.omega stdLadder (by decide))
  have M (m : ℕ) : UpperClosed stdΩ 0 ((Ω*Ω)*(m:O)) := by
    induction m with
    | zero => rw [Nat.cast_zero,mul_zero]; exact .small zero_le
    | succ m IH => rw [Nat.cast_succ,mul_add_one]; exact .sum IH C
  simpa only [arg,mul_assoc] using M (n+1)

private theorem argTheta (n : ℕ) : thetaLim stdΩ 0 (arg n)=α n ∧ arg n<thetaLimSup stdΩ 1 := by
  have E : arg n=Ω^((2:O))*((n+1:ℕ):O) := by
    change Ω*(Ω*((n+1:ℕ):O))=Ω^((2:O))*((n+1:ℕ):O)
    rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_assoc]
  have dB : arg n<Ω^Ω := by
    rw [E]
    have h : (2:O)+1<Ω := (natCast_lt_omega0 3).trans omega0_lt_Ω₁
    have B : Ω^(2:O)*((n+1:ℕ):O)<Ω^((2:O)+1) := by
      rw [opow_add_one]
      exact (Ordinal.isNormal_mul_right (opow_pos _ (stdLadder.pos 1))).strictMono
        ((natCast_lt_omega0 (n+1)).trans omega0_lt_Ω₁)
    exact B.trans ((opow_lt_opow_iff_right (stdLadder.one_lt 0)).2 h)
  have H : arg n<thetaSup stdΩ 2 1 :=
    dB.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  exact ⟨by rw [thetaLim_eq stdLadder (by decide) H,E]; exact theta_std_two_zero_opow_two_mul_nat n,
    H.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)⟩


private theorem arg_lt_anchor (n : ℕ) {b : O} (be : IsEps b) (ba : b<α n) :
    argD stdΩ b<arg n := by
  let L := stdLadder
  have ai : α n < infOp 1 := by rw [infOp_one]; exact (finite_ternary_arg n).2
  have b1 := one_lt_of_eps be
  have H : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ be) b1.le (ba.trans ai)
  obtain ⟨bd,bt,bv⟩ := H.spec L
  obtain ⟨av,ad⟩ := argTheta n
  have T := (argClosed n).tlimZero L
  have star := UpperClosed.star_le L (argClosed n) (TLim_mono L T 1 (by decide))
  have C := (thetaLim_lt_thetaLim_iff L bd ad).1 (bv.trans_lt (ba.trans_eq av.symm))
  have ld := (C.resolve_right (fun X=>b1.not_ge (bv.symm.trans_le (X.trans star)))).1
  exact (le_self_add.trans (argD_add_argE b).le).trans_lt ld

private theorem iota_anchor_arg {b : O} (be : IsEps b) (bi : b<oneInf stdΩ) (n : ℕ) :
    TRestr stdΩ b (arg n) ∧ iotaT stdΩ (baseΩ b) (arg n)=b*b*((n+1:ℕ):O) := by
  let L := stdLadder
  let M := baseLadder (.inr be)
  have b1 := one_lt_of_eps be
  have bp := zero_lt_one.trans b1
  have B : Ω<dom stdΩ 2 1 := by
    rw [dom,if_neg (by decide : ¬ 1+1<(2:ℕ))]
    exact L.lt_succ 1
  have V := (thetaLim_eq_of_lt_dom L (by decide : (1:ℕ)<2) B).trans theta_std_two_one_Omega1
  have T : IT stdΩ (baseΩ b) 1 Ω b := by
    simpa only [baseΩ_zero] using IT_Omega_shift L M 0
  have D := IT.theta (k:=0) ((L.lt_succ 1).trans (Omega_lt_thetaLimSup L 1)) T
  have bv : thetaLim (baseΩ b) 0 b=b*b := by
    have rb : b<(baseΩ b) 1 := by rw [←baseΩ_zero b]; exact M.lt_succ 0
    have log : log ω b=b := (congrArg (log ω) be.symm).trans (log_opow one_lt_omega0 b)
    have no : ¬EpsTail ((ω:O)^b) b := by
      rw [be]
      rintro ⟨c,j,ec,bc,h⟩
      exact bc.not_ge (h.symm ▸ le_self_add)
    rw [thetaLim_zero_eq_opow M b rb,baseΩ_zero,log,expoT_of_not_tail no,opow_add,be]
  rw [V,bv] at D
  have F (m : ℕ) : ∃ k, IT stdΩ (baseΩ b) k ((Ω*Ω)*((m+1:ℕ):O)) ((b*b)*((m+1:ℕ):O)) := by
    induction m with
    | zero => exact ⟨_,by simpa only [Nat.zero_add,Nat.cast_one,mul_one] using D⟩
    | succ m IH =>
      obtain ⟨k,P⟩ := IH
      obtain ⟨j,U⟩ : ∃ j, IT stdΩ (baseΩ b) j (Ω*Ω) (b*b) := ⟨_,D⟩
      have hi : b≤(Ω*Ω)*((m+1:ℕ):O)+Ω*Ω := by
        have H : b≤Ω := (bi.trans (oneInf_lt L)).le
        have C : Ω≤Ω*Ω := Ordinal.le_mul_left _ (L.pos 1)
        exact (H.trans C).trans le_add_self
      have X := IT.add_dom L M bi (Ω*Ω) P U
      simpa only [Nat.cast_succ,mul_add_one] using X
  obtain ⟨k,G⟩ := F n
  have tr := G.tsub L M bi
  have eq := iotaT_eq L M bi G
  exact ⟨by simpa only [arg,mul_assoc,baseΩ_zero] using tr,
    by simpa only [arg,mul_assoc] using eq⟩

/-- At every earlier epsilon, the arithmetic μ fails the named anchor's
carry threshold. The proof compares translated ordinal arguments, so
the statement covers all earlier epsilons, not just sampled anchors. -/
theorem wilken_mu_below_earlier_finite_carry_threshold (n : ℕ) {b : O} (be : IsEps b)
    (ba : b<α n) : muBase 1 b < (ω:O)^(b*((n+1:ℕ):O)) := by
  let L := stdLadder
  let M := baseLadder (.inr be)
  have b1 := one_lt_of_eps be
  have bp := zero_lt_one.trans b1
  have bi : b<oneInf stdΩ := ba.trans (finite_ternary_arg n).2
  have bt : b < infOp 1 := by rwa [infOp_one]
  have H : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ be) b1.le bt
  have arg0 := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) be b1
    (by simpa only [baseΩ_one] using H)
  rw [baseΩ_one] at arg0
  have tr := argD_mem_TRestr L H
  obtain ⟨T,eq⟩ := iota_anchor_arg be bi n
  have D := (iotaT_lt_iff L M (hα:=by rwa [baseΩ_zero]) (hτα:=by rw [baseΩ_zero]; exact b1.le)
    (β:=argD stdΩ b) (γ:=arg n) (by simpa only [baseΩ_zero] using tr)
    (by simpa only [baseΩ_zero] using T)).2 (arg_lt_anchor n be ba)
  rw [eq] at D
  obtain ⟨x,k,_,_,I,U⟩ := mu_normal L M (baseΩ_zero b) H arg0
  rw [I,mul_assoc] at D
  have Y : x+(k:O)<b*((n+1:ℕ):O) := (mul_lt_mul_iff_right₀ bp).1 D
  have lim : Order.IsSuccLimit (b*((n+1:ℕ):O)) :=
    isSuccLimit_mul_left (RnCarlsonRecurrence.isSuccLimit_omega0_opow bp |> (be ▸ ·)) (by exact_mod_cast Nat.succ_pos n)
  have Q : x+((k+chi (baseΩ b) x:ℕ):O)<b*((n+1:ℕ):O) := by
    rw [Nat.cast_add,←add_assoc]
    have D : (↑(chi (baseΩ b) x):O)≤1 := by exact_mod_cast chi_le_one (Ω:=baseΩ b) x
    exact (add_le_add_right D _).trans_lt (lim.add_one_lt Y)
  rw [muBase,baseΩ_one,U]
  exact (opow_lt_opow_iff_right one_lt_omega0).2 Q

theorem wilken_first_epsilon_at_each_finite_carry_threshold (n : ℕ) :
    IsLeast {b : O | IsEps b ∧ (ω:O)^(b*((n+1:ℕ):O))≤muBase 1 b} (α n) := by
  refine ⟨⟨finite_ternary_fixed n,(finite_ternary_wilken_carry_count n (n+1)).2 le_rfl⟩,?_⟩
  intro b H
  by_contra! L
  exact (wilken_mu_below_earlier_finite_carry_threshold n H.1 L).not_ge H.2

set_option pp.fullNames true in
#print axioms wilken_mu_below_earlier_finite_carry_threshold
set_option pp.fullNames true in
#print axioms wilken_first_epsilon_at_each_finite_carry_threshold


/-- The first named arithmetic cycle-limit host is exact, since every
earlier epsilon lies below some finite anchor and fails that finite gate. -/
theorem wilken_first_epsilon_at_cycle_limit :
    IsLeast {b : O | IsEps b ∧ (ω:O)^(b*ω)≤muBase 1 b} RnTernaryVeblen.phiOmega00 := by
  let a := RnTernaryVeblen.phiOmega00
  have e := RnTernaryVeblen.omega0_opow_phiOmega00
  have E : (ω:O)^(a*ω)=a^ω := by rw [opow_mul,e]
  refine ⟨⟨e,E.trans_le DotWilkenBridgeTernaryLimit.ternary_limit_wilken_mu.ge⟩,?_⟩
  intro b H
  by_contra! L
  have J : b<⨆ n : ℕ, RnTernaryVeblen.sec n 0 := RnTernaryVeblen.phiOmega00_eq_iSup ▸ L
  obtain ⟨m,h⟩ := Ordinal.lt_iSup_iff.1 J
  cases m with
  | zero =>
    rw [RnTernaryVeblen.sec_zero_eq,RnTernaryVeblen.F,opow_zero] at h
    exact ((one_lt_of_eps H.1).trans h).false.elim
  | succ m =>
    have T := wilken_mu_below_earlier_finite_carry_threshold m H.1 h
    have bp := zero_lt_one.trans (one_lt_of_eps H.1)
    have P : b*((m+1:ℕ):O)<b*ω :=
      (Ordinal.isNormal_mul_right bp).strictMono (natCast_lt_omega0 _)
    exact (T.trans ((opow_lt_opow_iff_right one_lt_omega0).2 P)).not_ge H.2

set_option pp.fullNames true in
#print axioms wilken_first_epsilon_at_cycle_limit

/-- If the two first hosts differ, their smaller host is already an
exact witness of a strict native/Wilken disagreement. -/
theorem earlier_finite_host_disagreement {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) {b : O} (F : DotWilkenBridgeFiniteFanMin.FanHost R (n+1) b) :
    (b<α n → muBase 1 b<muVal R b) ∧
    (α n<b → muVal R (α n)<muBase 1 (α n)) := by
  have N := DotWilkenBridgeFiniteFanMin.fanHost_first_admitted_power hR (Nat.succ_pos n) F
  have W := wilken_first_epsilon_at_each_finite_carry_threshold n
  refine ⟨fun L=> (wilken_mu_below_earlier_finite_carry_threshold n N.1.2.1 L).trans_le N.1.2.2,?_⟩
  intro L
  have aA := RnTernaryVeblen.sec_lt_phiOmega00 (n+1) |>.trans
    RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
  have Q : muVal R (α n)<(ω:O)^((α n)*((n+1:ℕ):O)) := by
    by_contra! H
    exact L.not_ge (N.2 ⟨aA,finite_ternary_fixed n,H⟩)
  exact Q.trans_le W.1.2

set_option pp.fullNames true in
#print axioms earlier_finite_host_disagreement


theorem earlier_limit_host_disagreement {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (H : IsLeast {b | DotWilkenBridgePureLimitTail.TailHost R b} b) :
    (b<RnTernaryVeblen.phiOmega00 → muBase 1 b<muVal R b) ∧
    (RnTernaryVeblen.phiOmega00<b → muVal R RnTernaryVeblen.phiOmega00<
      muBase 1 RnTernaryVeblen.phiOmega00) := by
  let a := RnTernaryVeblen.phiOmega00
  have W := wilken_first_epsilon_at_cycle_limit
  have N := (DotWilkenBridgePureLimitTail.grid_root_pure_limit_tail_gate hR H.1.1 H.1.2.1).2 H.1.2.2
  constructor
  · intro L
    have B : muBase 1 b<(ω:O)^(b*ω) := by
      by_contra! Q
      exact L.not_ge (W.2 ⟨H.1.2.1,Q⟩)
    exact B.trans_le N
  · intro L
    have B : muVal R a<(ω:O)^(a*ω) := by
      by_contra! Q
      have aA := RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
      have e := RnTernaryVeblen.omega0_opow_phiOmega00
      have T := (DotWilkenBridgePureLimitTail.grid_root_pure_limit_tail_gate hR aA e).1 Q
      exact L.not_ge (H.2 ⟨aA,e,T⟩)
    exact B.trans_le W.1.2

set_option pp.fullNames true in
#print axioms earlier_limit_host_disagreement
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryArithMinimal
