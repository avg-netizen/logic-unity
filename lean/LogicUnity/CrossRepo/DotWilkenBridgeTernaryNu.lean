import LogicUnity.CrossRepo.DotWilkenBridgeTernaryFinite
import LogicUnity.CrossRepo.DotWilkenBridgeGammaDepth

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryNu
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

variable (n : ℕ)
local notation "a" => α n
private theorem aI : a < infOp 1 := by
  rw [infOp_one]; exact (finite_ternary_arg n).2
private theorem aE : IsEps a := finite_ternary_fixed n
private theorem aP : IsAddPrincipal a := epsP₁₉ (aE n)
private theorem a1 : (1:O)<a := one_lt_of_eps (aE n)
private theorem aμ : a*ω≤muBase 1 a := by
  rw [finite_ternary_wilken_mu]
  apply mul_le_mul_left
  conv_lhs => rw [←opow_one a]
  exact opow_le_opow_right (zero_lt_one.trans (a1 n)) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))

theorem ternary_ts_base : tsBase 1 a=[a] := by
  obtain ⟨V,dd⟩ := argTheta n
  have T := (argClosed n).tlimZero stdLadder
  have H := (theta0_data stdLadder dd T).1
  rw [V] at H
  have gt : stdΩ 0<a := a1 n
  have len : locLen stdΩ a=1 := by
    apply locLen_one_of_next stdLadder H gt
    apply locNext_max stdLadder H gt H.self_mem gt
    intro b hb bl
    rw [←V] at hb
    rcases theta_closed_cases stdLadder (argClosed n) dd hb.1 hb.2.1 hb.2.2.2 with e|e
    · rw [e,V]
    · exact (bl.not_ge e).elim
  rw [tsBase_mult (.inl rfl) (epsMult₁₉ (aE n)) (a1 n) (aI n)]
  exact tsMult_of_locLen_one (by rwa [baseΩ_one])
private theorem prod_room {x : O} (H : x< infOp 1) : a*x< infOp 1 :=
  (epsMult₁₉ (opow_infOp (.inl rfl))).1 (aI n) H

private theorem log_eq_base : log ω a=a := by
  exact (congrArg (log ω) (aE n).symm).trans (log_opow one_lt_omega0 a)

theorem ternary_square_ts_base : tsBase 1 (a*a)=[a,a] := by
  have H := tsBase_mul_factor (.inl rfl : IsE1 (1:O)) (aP n) (a1 n) (aP n).1 (aP n).2
    (by rw [log_eq_base n]) (by rw [(aE n)]; exact prod_room n (aI n))
  rw [(aE n),ternary_ts_base n] at H
  rw [H]
  exact tsJoin_pos (r:=[]) rfl ⟨(aE n),(a1 n),by
    exact (Ordinal.le_mul_left _ omega0_pos).trans (aμ n)⟩

theorem ternary_square_omega_ts_base : tsBase 1 (a*(a*ω))=[a,a*ω] := by
  have E : ω^(a+a)=a*a := by rw [opow_add,(aE n)]
  have P : IsAddPrincipal (a*a) :=
    ⟨E ▸ isPrincipal_add_omega0_opow _,(E ▸ opow_pos _ omega0_pos).ne'⟩
  have ωI : (ω:O)< infOp 1 := (omega0_lt_epsilon 0).trans
    (Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le)
  have H := tsBase_mul_factor (.inl rfl : IsE1 (1:O)) P ((a1 n).trans_le
      (Ordinal.le_mul_left _ (zero_lt_one.trans (a1 n)))) isPrincipal_add_one one_ne_zero
    (one_dvd _) (by rw [opow_one,mul_assoc]; exact prod_room n (prod_room n ωI))
  rw [opow_one,mul_assoc,ternary_square_ts_base n] at H
  rw [H,tsJoin_neg (r:=[a]) rfl (by simp only [List.headD_cons,lt_irrefl,false_and,and_false,not_false_eq_true]),tsInsertRev]
  simp [tsCandidate,aμ n,not_lt_of_ge (omega0_le_of_opow_self (aE n))]

private theorem aωI : a*ω< infOp 1 :=
  prod_room n ((omega0_lt_epsilon 0).trans (Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le))

theorem ternary_fullNu_principal_landmarks (κ dp : O → O) :
    fullNu [a] a κ dp a=a*a ∧ fullNu [a] a κ dp (a*ω)=a*(a*ω) := by
  have E : ω^(a+1)=a*ω := by rw [opow_add,opow_one,(aE n)]
  have P : IsAddPrincipal (a*ω) :=
    ⟨E ▸ isPrincipal_add_omega0_opow _,(E ▸ opow_pos _ omega0_pos).ne'⟩
  have eq {x : O} (p : IsAddPrincipal x) (x1 : 1<x) (xI : x< infOp 1)
      (T : tsBase 1 (a*x)=[a,x]) : fullNu [a] a κ dp x=a*x := by
    have z := upsilonSeg_eq_zero_iff.2 ((prod_room n xI).trans_eq upsilon_one.symm)
    have ext : tsExt (a*x)=tsBase 1 (a*x) := by
      simpa [segPrefix,upsilon_zero] using tsExt_eq_base z (Or.inl rfl)
    rw [fullNu_principal _ _ _ _ p x1]
    exact ((nu_fiber (eval_mul_principal (aP n) p)).1 (ext.trans T)).2.symm
  exact ⟨eq (aP n) (a1 n) (aI n) (ternary_square_ts_base n),
    eq P ((a1 n).trans_le (Ordinal.le_mul_left _ omega0_pos)) (aωI n) (ternary_square_omega_ts_base n)⟩

set_option pp.fullNames true in
#print axioms ternary_ts_base
set_option pp.fullNames true in
#print axioms ternary_fullNu_principal_landmarks

/-- Both landmarks are inside the two actual μ-domains, even
when the top native and Wilken μ at the named host may differ. -/
theorem ternary_native_wilken_nu_landmarks {R : Rows} (hR : presents (·≤2) false R) :
    (nuVal R a a=a*a ∧ coreOps.nu [a] a=a*a) ∧
      (nuVal R a (a*ω)=a*(a*ω) ∧ coreOps.nu [a] (a*ω)=a*(a*ω)) := by
  have lt := (sec_lt_phiOmega00 (n+1)).trans_le RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  have aA : a<DotAnswerCoreWall.A := lt.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR lt.le (aE n)
  have p := zero_lt_one.trans (a1 n)
  have ac : a≤a*ω := Ordinal.le_mul_left _ omega0_pos
  have bc : a+1≤a*ω := by
    have G : a+1≤a*2 := by rw [Ordinal.mul_two]; exact add_le_add_right (a1 n).le _
    exact G.trans ((Ordinal.isNormal_mul_right p).monotone (natCast_lt_omega0 2).le)
  have M := (native_finite_ternary_bracket hR n).1
  have L := nuVal_power_exact_through_first_cycles hR aA (aE n) ac p (by
    rw [(aE n)]; exact ac.trans M)
  have T := nuVal_power_exact_through_first_cycles hR aA (aE n) bc (zero_le.trans_lt (lt_add_one a))
    (by rw [opow_add,opow_one,(aE n)]; exact M)
  rw [(aE n),K] at L
  rw [opow_add,opow_one,(aE n),K] at T
  have ar := ternary_fullNu_principal_landmarks n (fun y => (corePair [a] y).1)
    (fun y => (corePair [a] y).2)
  have Legal : (Wilken2021W54TrackingEvaluation.stackOf [a]).Legal :=
    ⟨trivial,aE n,a1 n,aI n,(aI n).le,(aI n).le⟩
  have S₀ : Wilken2021W54TrackingEvaluation.CoreNuScope [a] a :=
    ⟨by simp,Legal,by change a≤muBase 1 a; exact ac.trans (aμ n)⟩
  have S₁ : Wilken2021W54TrackingEvaluation.CoreNuScope [a] (a*ω) :=
    ⟨by simp,Legal,by change a*ω≤muBase 1 a; exact aμ n⟩
  refine ⟨⟨L,?_⟩,T,?_⟩
  · change (if Wilken2021W54TrackingEvaluation.CoreNuScope [a] a
      then fullNu [a] a (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2) a
      else 0)=_
    rw [if_pos S₀,ar.1]
  · change (if Wilken2021W54TrackingEvaluation.CoreNuScope [a] (a*ω)
      then fullNu [a] a (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2) (a*ω)
      else 0)=_
    rw [if_pos S₁,ar.2]

set_option pp.fullNames true in
#print axioms ternary_native_wilken_nu_landmarks
theorem ternary_lambda_exact : lambdaOp stdΩ (baseΩ a) a=a*(a*((n+1:ℕ):O)) := by
  obtain ⟨V,dd⟩ := argTheta n
  have H := (theta0_data stdLadder dd ((argClosed n).tlimZero stdLadder)).1
  rw [V] at H
  have zarg : arg0 stdΩ a%stdΩ 1=0 := by
    rw [←V,arg0_thetaLim stdLadder dd]
    exact (Ordinal.dvd_iff_mod_eq_zero).1 (dvd_mul_right _ _)
  have nz : argD stdΩ a≠0 := by
    rw [(finite_ternary_arg n).1]
    exact (mul_pos (stdLadder.pos 1)
      (mul_pos (stdLadder.pos 1) (by exact_mod_cast Nat.succ_pos n))).ne'
  have z : zetaDeg stdΩ a=0 := zetaDeg_eq_zero_iff.2 (.inr (.inl zarg))
  let L := baseLadder (.inr (aE n))
  rw [(lemma_3_14a stdLadder L (baseΩ_zero a) H nz).2,z,add_zero]
  have M : muOp stdΩ (baseΩ a) a=a^((n+1:ℕ):O)*ω := by
    simpa only [muBase,baseΩ_one] using finite_ternary_wilken_mu n
  rw [M]
  have E : ω^(a*((n+1:ℕ):O)+1)=a^((n+1:ℕ):O)*ω := by
    rw [opow_add_one,opow_mul,(aE n)]
  have end' : logend (a^((n+1:ℕ):O)*ω)=a*((n+1:ℕ):O)+1 := by rw [←E,mu_log_pow]
  have T := wilken_rho_cycle_ordinal (aE n) n (a1 n) end'
  simpa only [Ordinal.sub_self,add_zero] using T

private theorem ternary_eval_singleton : eval [a]=a := by
  have z := upsilonSeg_eq_zero_iff.2 ((aI n).trans_eq upsilon_one.symm)
  have T : tsExt a=tsBase 1 a := by
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base z (Or.inl rfl)
  exact (T.trans (ternary_ts_base n)) ▸
    (Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ (aP n)

theorem ternary_square_arithmetic_pair : corePair [a] (a*a)=(a*a,a) := by
  have Legal : (stackOf [a]).Legal := ⟨trivial,(aE n),(a1 n),(aI n),(aI n).le,(aI n).le⟩
  have cap : a*a≤(stackOf [a]).cap := by
    change a*a≤lambdaOp (baseΩ 1) (baseΩ a) a
    rw [baseΩ_one,ternary_lambda_exact n,←mul_assoc]
    exact Ordinal.le_mul_left _ (by exact_mod_cast Nat.succ_pos n)
  have a2I : a*a< infOp (stackOf [a]).base :=
    ((epsMult₁₉ (opow_infOp (.inl rfl))).1 (aI n) (aI n)).trans_eq (Stack.shared_inf Legal).symm
  have S : CoreKappaScope [a] (a*a) := ⟨Legal,cap,a2I⟩
  rw [corePair,dif_pos S]
  let s : State := ⟨stackOf [a],a*a,Legal,S.2.1,a2I⟩
  change kappaDepth s=(a*a,a)
  have t : s.stack.base=a := rfl
  have X : s.x=a*a := rfl
  have E : ω^(a+a)=a*a := by rw [opow_add,(aE n)]
  have P : IsAddPrincipal s.x := ⟨(E.trans X.symm) ▸ isPrincipal_add_omega0_opow _,
    ((E.trans X.symm) ▸ opow_pos _ omega0_pos).ne'⟩
  have ap := zero_lt_one.trans (a1 n)
  have l : s.stack.base<s.x := by
    rw [t,X]
    simpa only [mul_one] using (Ordinal.isNormal_mul_right ap).strictMono (a1 n)
  have N : ¬ IsEps s.x := by
    intro ep
    have J : a+a=a*a := (isNormal_opow one_lt_omega0).strictMono.injective
      (E.trans (show ω^(a*a)=a*a from ep).symm)
    have T : a+a<a*a := by
      rw [←Ordinal.mul_two]
      exact (Ordinal.isNormal_mul_right ap).strictMono
        ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self (aE n)))
    exact T.ne J
  have C : log ω (s.x/s.stack.base)=a := by
    rw [X,t,Ordinal.mul_div_cancel _ ap.ne']
    exact (congrArg (log ω) (aE n).symm).trans (log_opow one_lt_omega0 a)
  have H := kappaDepth_log s P l N
  dsimp only at H
  rw [H]
  have V : (kappaDepth (s.cut _ (current_quotient_guard
      (reference_policy s.stack.bases (s.stack.bases_E s.legal)) (s.stack.baseE s.legal)
      (s.stack.countable_base s.legal) l s.inside P N).1)).total=a := by
    have G := local_finite_multiples (aE n) (ternary_eval_singleton n) 1
      (s.cut _ (current_quotient_guard
        (reference_policy s.stack.bases (s.stack.bases_E s.legal)) (s.stack.baseE s.legal)
        (s.stack.countable_base s.legal) l s.inside P N).1) rfl
      (by change log ω (s.x/s.stack.base)=a*(1:ℕ); simpa using C)
    rw [G]
    simp [Pair.total]
  rw [V]
  have KK : principalκ s=a*a := by
    change localKappaPrincipal 0 0 [a] (a*a)=_
    have cut : kappaCut 0 0 [a] (a*a)=[a] := by
      have G : a<a*a := by simpa only [t,X] using l
      simp [kappaCut,segPrefix,evalLast,G]
    have m : mnfFactors (a*a)=[a,a] := by
      apply mnf_unique (mnf_normal _)
      · refine ⟨by simp,?_⟩
        intro x hx
        have e : x=a := by simpa using hx
        rw [e]
        exact ⟨epsMult₁₉ (aE n),(aP n)⟩
      · simpa using mnf_prod (show IsAddPrincipal (a*a) from P)
    unfold localKappaPrincipal
    rw [cut]
    simp [mnfHead,mnfTail,m,evalLast,ternary_eval_singleton n]
  rw [KK]

theorem ternary_next_native_arithmetic_nu {R : Rows} (hR : presents (·≤2) false R) :
    nuVal R a (a+1)=coreOps.nu [a] (a+1) := by
  have lt := (sec_lt_phiOmega00 (n+1)).trans_le RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  have aA := lt.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR lt.le (aE n)
  have ap := zero_lt_one.trans (a1 n)
  have s : a+1<a*ω := by
    have T : a+1<a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 (a1 n)
    exact T.trans ((Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 2))
  have M := (native_finite_ternary_bracket hR n).1
  have L : logend a=a := (isNormal_opow one_lt_omega0).strictMono.injective
    ((opow_logend_of_principal (aP n).1 (aP n).2).trans (aE n).symm)
  have X : a<(ω:O)^(a*ω) := by
    conv_lhs => rw [←(aE n)]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 ((lt_add_one a).trans s)
  have W := native_lh2_before_cycle_limit hR aA (aE n) ap ((lt_add_one a).trans (s.trans_le M)) X
  have ⟨aGt,ai⟩ := DotAnswerCoreWall.admissible_epsilon (aE n)
  have Ar := ternary_fullNu_principal_landmarks n
    (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2)
  have N := (ternary_native_wilken_nu_landmarks n hR).1.1
  have Legal : (stackOf [a]).Legal := ⟨trivial,aE n,a1 n,aI n,(aI n).le,(aI n).le⟩
  have S : CoreNuScope [a] (a+1) := ⟨by simp,Legal,by
    change a+1≤muBase 1 a; exact s.le.trans (aμ n)⟩
  change nuVal R a (a+1)=(if CoreNuScope [a] (a+1) then fullNu [a] a
    (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2) (a+1) else 0)
  rw [if_pos S,fullNu_successor]
  have cut : a≠oneInf (baseΩ a) := (lt_infOp (.inr (aE n))).ne
  have Q : queried a a=a*a := by
    rw [queried,rhoExt_of_ne cut,wilken_rho_at_low_exponent (aE n) L.le,L]
  have D : dualAt a a=0 := by
    have F : chi (baseΩ a) a=1 := (baseΩ_zero a) ▸ (chi_Omega0 (Ω:=baseΩ a))
    rw [dualAt,chiExt_of_ne cut,F]
  rw [depthOffset,Q,ternary_square_arithmetic_pair n,D,Nat.cast_zero,zero_mul,add_zero]
  rw [nuVal_succ_eq_lh2_add_kappa hR aGt aA ai ((lt_add_one _).trans (s.trans_le M)),
    W,K,L,N,Ar.1,add_assoc]

set_option pp.fullNames true in
#print axioms ternary_lambda_exact
set_option pp.fullNames true in
#print axioms ternary_square_arithmetic_pair
set_option pp.fullNames true in
#print axioms ternary_next_native_arithmetic_nu

private theorem ternary_index_logend (m : ℕ) : logend (a*((m+1:ℕ):O))=a := by
  have p := zero_lt_one.trans (a1 n)
  have q : 0<a*((m+1:ℕ):O) := mul_pos p (by exact_mod_cast (Nat.succ_pos m))
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  exact (opow_logend q.ne').trans
    (tEnd_eq (c:=(m:O)) (isPrincipal_add_omega0_opow a) (opow_pos a omega0_pos).ne'
      (by change a*((m+1:ℕ):O)=ω^a*((m:O)+1); rw [(aE n),Nat.cast_succ]))

private theorem ternary_index_bound (m : ℕ) : a*((m+1:ℕ):O)<a*ω :=
  (Ordinal.isNormal_mul_right (zero_lt_one.trans (a1 n))).strictMono (natCast_lt_omega0 _)

private theorem ternary_arith_critical_offset (m : ℕ) :
    depthOffset a (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2)
      (a*((m+1:ℕ):O))=a*a+a := by
  let g := a*((m+1:ℕ):O)
  have cut : g≠oneInf (baseΩ a) := ((ternary_index_bound n m).trans
    ((epsMult₁₉ (opow_infOp (.inr (aE n)))).1 (lt_infOp (.inr (aE n)))
      ((omega0_le_of_opow_self (aE n)).trans_lt (lt_infOp (.inr (aE n)))))).ne
  unfold depthOffset queried
  rw [rhoExt_of_ne cut,wilken_rho_at_low_exponent (aE n) (ternary_index_logend n m).le,
    ternary_index_logend n m]
  change (corePair [a] (a*a)).1+(corePair [a] (a*a)).2=_
  rw [ternary_square_arithmetic_pair n]

theorem ternary_arith_nu_critical_coefficients (m : ℕ) :
    fullNu [a] a (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2)
      (a*((m+1:ℕ):O))=a*a*((2*m+1:ℕ):O) := by
  let f := fullNu [a] a (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2)
  have base : f a=a*a := (ternary_fullNu_principal_landmarks n _ _).1
  induction m with
  | zero => simpa only [Nat.zero_add,Nat.mul_zero,Nat.cast_one,mul_one] using base
  | succ m IH =>
    let g := a*((m+1:ℕ):O)
    have gp : 0<g := mul_pos (zero_lt_one.trans (a1 n)) (by exact_mod_cast (Nat.succ_pos m))
    have W : a*((m+1+1:ℕ):O)=g+a := by rw [Nat.cast_succ,mul_add_one]
    have E : IsLastSplit g a (g+a) := ⟨rfl,(aP n).1,(aP n).2,dvd_mul_right _ _⟩
    have L : Order.IsSuccLimit (g+a) :=
      Ordinal.isSuccLimit_add g (NativeMuFirstLevel.eps_limit (aE n) (zero_lt_one.trans (a1 n)))
    have Rec := Wilken2021W37FullLocalNu.fullNu_lim [a] a (fun y => (corePair [a] y).1)
      (fun y => (corePair [a] y).2) L E gp.ne'
    change f (g+a)=f g+_+f a at Rec
    have Off := ternary_arith_critical_offset n m
    have P : IsPrincipal (·+·) (a*a) :=
      ((opow_add (ω:O) a a).trans (by rw [(aE n)])) ▸ isPrincipal_add_omega0_opow _
    have H : a<a*a := by
      simpa only [mul_one] using (Ordinal.isNormal_mul_right (zero_lt_one.trans (a1 n))).strictMono (a1 n)
    have J : ((2*(m+1)+1:ℕ):O)=((2*m+1:ℕ):O)+(2:O) := by
      rw [show 2*(m+1)+1=(2*m+1)+2 by omega,Nat.cast_add,Nat.cast_ofNat]
    change f (a*((m+1+1:ℕ):O))=_
    change f g=a*a*((2*m+1:ℕ):O) at IH
    rw [W,Rec,Off,base,IH,J,mul_add (a*a),Ordinal.mul_two]
    rw [add_assoc,add_assoc,P.add_eq_right H]

theorem ternary_native_arith_nu_critical_coefficients {R : Rows}
    (hR : presents (·≤2) false R) (m : ℕ) :
    (nuVal R a (a*((m+1:ℕ):O))=a*a*((2*m+1:ℕ):O)) ∧
      (coreOps.nu [a] (a*((m+1:ℕ):O))=a*a*((2*m+1:ℕ):O)) := by
  let g := a*((m+1:ℕ):O)
  have lt := (sec_lt_phiOmega00 (n+1)).trans_le RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  have aA := lt.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR lt.le (aE n)
  have M := (native_finite_ternary_bracket hR n).1
  have h : g≤muVal R a := (ternary_index_bound n m).le.trans M
  have U := native_nu_exact_critical_coefficients hR aA (aE n) m h
  rw [K] at U
  have Legal : (stackOf [a]).Legal := ⟨trivial,(aE n),(a1 n),(aI n),(aI n).le,(aI n).le⟩
  have S : CoreNuScope [a] g := ⟨by simp,Legal,by
    change g≤muBase 1 a; exact (ternary_index_bound n m).le.trans (aμ n)⟩
  refine ⟨U,?_⟩
  change (if CoreNuScope [a] g then fullNu [a] a
    (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2) g else 0)=_
  rw [if_pos S]
  exact ternary_arith_nu_critical_coefficients n m

set_option pp.fullNames true in
#print axioms ternary_native_arith_nu_critical_coefficients
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryNu
