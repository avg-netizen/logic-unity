import LogicUnity.CrossRepo.DotWilkenBridgeGammaTracking
import LogicUnity.CrossRepo.Wilken2021W69LocalMultipleKappa

namespace LogicUnity.CrossRepo.DotWilkenBridgeGammaDepth
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgeGammaTracking (a gamma_ts_base gamma_arith_mu_exact gamma_mu_exact thetaLim_at_gamma0
  gamma_fullNu_principal_landmarks gamma_native_wilken_nu_landmarks)
open Wilken2021W22Witness
open Wilken2021W26PrincipalComponents hiding O
open Wilken2021W54TrackingEvaluation
open Wilken2021W45FirstSegmentKappaDepth
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W69LocalMultipleKappa (local_finite_multiples)
open Wilken2021W37FullLocalNu (fullNu fullNu_successor depthOffset queried dualAt)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeHighStarts

private theorem aE : IsEps a := RnGammaZero.omega0_opow_gamma0
private theorem a1 : (1:O)<a := one_lt_of_eps aE
private theorem aP : IsAddPrincipal a := epsP₁₉ aE
private theorem aI : a< infOp 1 := by
  change (Γ₀:O)< infOp 1
  rw [infOp_one,←HeightThetaGammaZero.bigTheta_std_two_two_zero_eq_gamma0]
  exact HeightThetaGammaZero.bigTheta_std_two_two_zero_lt_oneInf

set_option maxHeartbeats 1500000 in
private theorem gamma_argument :
    IsTheta0 stdΩ a ∧ argD stdΩ a=stdΩ 1*stdΩ 1 ∧ argE stdΩ a=0 := by
  let D := stdΩ 1*stdΩ 1
  have B : stdΩ 1<dom stdΩ 2 1 := by
    rw [dom,if_neg (by decide : ¬ 1+1<(2:ℕ))]
    exact stdLadder.lt_succ 1
  have C := (thetaLim_eq_of_lt_dom stdLadder (by decide : (1:ℕ)<2) B).trans
    HeightThetaGammaZero.theta_std_two_one_Omega1
  have closed : UpperClosed stdΩ 0 D := by
    change UpperClosed stdΩ 0 (stdΩ 1*stdΩ 1)
    rw [←C]
    exact .theta (by decide) ((stdLadder.lt_succ 1).trans (Omega_lt_thetaLimSup stdLadder 1))
      (UpperClosed.omega stdLadder (by decide))
  have T := closed.tlimZero stdLadder
  have dd : D<thetaLimSup stdΩ 1 := by
    apply TLim_dom stdLadder T (by decide)
    exact HeightThetaGammaZero.mul_lt_stdΩ_succ (stdLadder.lt_succ 1) (stdLadder.lt_succ 1)
  have H := (theta0_data stdLadder dd T).1
  have eq : thetaLim stdΩ 0 D=a := thetaLim_at_gamma0
  rw [eq] at H
  refine ⟨H,?_⟩
  change lvl stdΩ 0 (arg0 stdΩ a)=D ∧ arg0 stdΩ a%stdΩ 1=0
  rw [←eq,arg0_thetaLim stdLadder dd]
  have U := lvl_split0 stdLadder (Δ:=D) (η:=0) (dvd_mul_right _ _) (stdLadder.pos 1)
  simpa only [add_zero] using U

theorem gamma_lambda_exact : lambdaOp stdΩ (baseΩ a) a=a*a := by
  obtain ⟨H,arg,zarg⟩ := gamma_argument
  have nz : argD stdΩ a≠0 := by
    rw [arg]
    exact (mul_pos (stdLadder.pos 1) (stdLadder.pos 1)).ne'
  have z : zetaDeg stdΩ a=0 := zetaDeg_eq_zero_iff.2 (.inr (.inl zarg))
  let L := baseLadder (.inr aE)
  rw [(lemma_3_14a stdLadder L (baseΩ_zero a) H nz).2,z,add_zero]
  have M : muOp stdΩ (baseΩ a) a=a*ω := by
    simpa only [muBase,baseΩ_one] using gamma_arith_mu_exact
  rw [M]
  have E : ω^(a+1)=a*ω := by rw [opow_add,opow_one,aE]
  have end' : logend (a*ω)=a+1 := by rw [←E,mu_log_pow]
  have Et : logend (a*ω)=a*((0+1:ℕ):O)+1 := by rw [end']; simp
  have T := wilken_rho_cycle_ordinal aE 0 a1 Et
  simpa only [Nat.zero_add,Nat.cast_one,mul_one,Ordinal.sub_self,add_zero] using T

private theorem gamma_eval_singleton : eval [a]=a := by
  have z := upsilonSeg_eq_zero_iff.2 (aI.trans_eq upsilon_one.symm)
  have T : tsExt a=tsBase 1 a := by
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base z (Or.inl rfl)
  exact (T.trans gamma_ts_base) ▸
    (Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ aP

theorem gamma_square_arithmetic_pair : corePair [a] (a*a)=(a*a,a) := by
  have Legal : (stackOf [a]).Legal := ⟨trivial,aE,a1,aI,aI.le,aI.le⟩
  have cap : (stackOf [a]).cap=a*a := by
    change lambdaOp (baseΩ 1) (baseΩ a) a=_
    rw [baseΩ_one,gamma_lambda_exact]
  have a2I : a*a< infOp (stackOf [a]).base :=
    ((epsMult₁₉ (opow_infOp (.inl rfl))).1 aI aI).trans_eq (Stack.shared_inf Legal).symm
  have S : CoreKappaScope [a] (a*a) := ⟨Legal,cap.ge,a2I⟩
  rw [corePair,dif_pos S]
  let s : State := ⟨stackOf [a],a*a,Legal,S.2.1,a2I⟩
  change kappaDepth s=(a*a,a)
  have t : s.stack.base=a := rfl
  have X : s.x=a*a := rfl
  have E : ω^(a+a)=a*a := by rw [opow_add,aE]
  have P : IsAddPrincipal s.x := ⟨(E.trans X.symm) ▸ isPrincipal_add_omega0_opow _,
    ((E.trans X.symm) ▸ opow_pos _ omega0_pos).ne'⟩
  have ap := zero_lt_one.trans a1
  have l : s.stack.base<s.x := by
    rw [t,X]
    simpa only [mul_one] using (Ordinal.isNormal_mul_right ap).strictMono a1
  have N : ¬ IsEps s.x := by
    intro ep
    have J : a+a=a*a := (isNormal_opow one_lt_omega0).strictMono.injective
      (E.trans (show ω^(a*a)=a*a from ep).symm)
    have T : a+a<a*a := by
      rw [←Ordinal.mul_two]
      exact (Ordinal.isNormal_mul_right ap).strictMono
        ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self aE))
    exact T.ne J
  have C : log ω (s.x/s.stack.base)=a := by
    rw [X,t,Ordinal.mul_div_cancel _ ap.ne']
    exact (congrArg (log ω) aE.symm).trans (log_opow one_lt_omega0 a)
  have H := kappaDepth_log s P l N
  dsimp only at H
  rw [H]
  have V : (kappaDepth (s.cut _ (current_quotient_guard
      (reference_policy s.stack.bases (s.stack.bases_E s.legal)) (s.stack.baseE s.legal)
      (s.stack.countable_base s.legal) l s.inside P N).1)).total=a := by
    have G := local_finite_multiples aE gamma_eval_singleton 1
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
      simp [kappaCut,segPrefix,evalLast,a1]
    have m : mnfFactors (a*a)=[a,a] := by
      apply mnf_unique (mnf_normal _)
      · refine ⟨by simp,?_⟩
        intro x hx
        have e : x=a := by simpa using hx
        rw [e]
        exact ⟨epsMult₁₉ aE,aP⟩
      · simpa using mnf_prod (show IsAddPrincipal (a*a) from P)
    unfold localKappaPrincipal
    rw [cut]
    simp [mnfHead,mnfTail,m,evalLast,gamma_eval_singleton]
  rw [KK]

theorem gamma_next_native_arithmetic_nu {R : Rows} (hR : presents (·≤2) false R) :
    nuVal R a (a+1)=coreOps.nu [a] (a+1) := by
  have aA := RnGammaZero.gamma0_lt_canonicalAnswer
  have ap := zero_lt_one.trans a1
  have s : a+1<a*ω := by
    have T : a+1<a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 a1
    exact T.trans ((Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 2))
  have M := gamma_mu_exact hR
  have K := (native_epsilon_fixed_through_gamma0 hR (α:=a) le_rfl aE).1
  have L : logend a=a := (isNormal_opow one_lt_omega0).strictMono.injective
    ((opow_logend_of_principal aP.1 aP.2).trans aE.symm)
  have X : a<(ω:O)^(a*ω) := by
    conv_lhs => rw [←aE]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 ((lt_add_one a).trans s)
  have W := native_lh2_before_cycle_limit hR aA aE ap ((lt_add_one a).trans (s.trans_eq M.symm)) X
  have ⟨aGt,ai⟩ := DotAnswerCoreWall.admissible_epsilon aE
  have N := (gamma_native_wilken_nu_landmarks hR
    (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2)).1
  have Legal : (stackOf [a]).Legal := ⟨trivial,aE,a1,aI,aI.le,aI.le⟩
  have S : CoreNuScope [a] (a+1) := ⟨by simp,Legal,by
    change a+1≤muBase 1 a; rw [gamma_arith_mu_exact]; exact s.le⟩
  change nuVal R a (a+1)=(if CoreNuScope [a] (a+1) then fullNu [a] a
    (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2) (a+1) else 0)
  rw [if_pos S,fullNu_successor]
  have cut : a≠oneInf (baseΩ a) := (lt_infOp (.inr aE)).ne
  have Q : queried a a=a*a := by
    rw [queried,rhoExt_of_ne cut,wilken_rho_at_low_exponent aE L.le,L]
  have D : dualAt a a=0 := by
    have F : chi (baseΩ a) a=1 := (baseΩ_zero a) ▸ (chi_Omega0 (Ω:=baseΩ a))
    rw [dualAt,chiExt_of_ne cut,F]
  rw [depthOffset,Q,gamma_square_arithmetic_pair,D,Nat.cast_zero,zero_mul,add_zero]
  rw [nuVal_succ_eq_lh2_add_kappa hR aGt aA ai ((lt_add_one _).trans (s.trans_eq M.symm)),W,K,L,N,add_assoc]

set_option pp.fullNames true in
#print axioms gamma_lambda_exact
set_option pp.fullNames true in
#print axioms gamma_square_arithmetic_pair
set_option pp.fullNames true in
#print axioms gamma_next_native_arithmetic_nu
private theorem gamma_index_logend (n : ℕ) : logend (a*((n+1:ℕ):O))=a := by
  have p := zero_lt_one.trans a1
  have q : 0<a*((n+1:ℕ):O) := mul_pos p (by exact_mod_cast (Nat.succ_pos n))
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  exact (opow_logend q.ne').trans
    (tEnd_eq (c:=(n:O)) (isPrincipal_add_omega0_opow a) (opow_pos a omega0_pos).ne'
      (by change a*((n+1:ℕ):O)=ω^a*((n:O)+1); rw [aE,Nat.cast_succ]))

private theorem gamma_index_bound (n : ℕ) : a*((n+1:ℕ):O)<a*ω :=
  (Ordinal.isNormal_mul_right (zero_lt_one.trans a1)).strictMono (natCast_lt_omega0 _)

private theorem gamma_arith_critical_offset (n : ℕ) :
    depthOffset a (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2)
      (a*((n+1:ℕ):O))=a*a+a := by
  let g := a*((n+1:ℕ):O)
  have cut : g≠oneInf (baseΩ a) := ((gamma_index_bound n).trans
    ((epsMult₁₉ (opow_infOp (.inr aE))).1 (lt_infOp (.inr aE))
      ((omega0_le_of_opow_self aE).trans_lt (lt_infOp (.inr aE))))).ne
  unfold depthOffset queried
  rw [rhoExt_of_ne cut,wilken_rho_at_low_exponent aE (gamma_index_logend n).le,
    gamma_index_logend n]
  change (corePair [a] (a*a)).1+(corePair [a] (a*a)).2=_
  rw [gamma_square_arithmetic_pair]

theorem gamma_arith_nu_critical_coefficients (n : ℕ) :
    fullNu [a] a (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2)
      (a*((n+1:ℕ):O))=a*a*((2*n+1:ℕ):O) := by
  let f := fullNu [a] a (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2)
  have base : f a=a*a := (gamma_fullNu_principal_landmarks _ _).1
  induction n with
  | zero => simpa only [Nat.zero_add,Nat.mul_zero,Nat.cast_one,mul_one] using base
  | succ n IH =>
    let g := a*((n+1:ℕ):O)
    have gp : 0<g := mul_pos (zero_lt_one.trans a1) (by exact_mod_cast (Nat.succ_pos n))
    have W : a*((n+1+1:ℕ):O)=g+a := by rw [Nat.cast_succ,mul_add_one]
    have E : IsLastSplit g a (g+a) := ⟨rfl,aP.1,aP.2,dvd_mul_right _ _⟩
    have L : Order.IsSuccLimit (g+a) :=
      Ordinal.isSuccLimit_add g (NativeMuFirstLevel.eps_limit aE (zero_lt_one.trans a1))
    have Rec := Wilken2021W37FullLocalNu.fullNu_lim [a] a (fun y => (corePair [a] y).1)
      (fun y => (corePair [a] y).2) L E gp.ne'
    change f (g+a)=f g+_+f a at Rec
    have Off := gamma_arith_critical_offset n
    have P : IsPrincipal (·+·) (a*a) :=
      ((opow_add (ω:O) a a).trans (by rw [aE])) ▸ isPrincipal_add_omega0_opow _
    have H : a<a*a := by
      simpa only [mul_one] using (Ordinal.isNormal_mul_right (zero_lt_one.trans a1)).strictMono a1
    have J : ((2*(n+1)+1:ℕ):O)=((2*n+1:ℕ):O)+(2:O) := by
      rw [show 2*(n+1)+1=(2*n+1)+2 by omega,Nat.cast_add,Nat.cast_ofNat]
    change f (a*((n+1+1:ℕ):O))=_
    change f g=a*a*((2*n+1:ℕ):O) at IH
    rw [W,Rec,Off,base,IH,J,mul_add (a*a),Ordinal.mul_two]
    rw [add_assoc,add_assoc,P.add_eq_right H]

theorem gamma_native_arith_nu_critical_coefficients {R : Rows}
    (hR : presents (·≤2) false R) (n : ℕ) :
    nuVal R a (a*((n+1:ℕ):O))=coreOps.nu [a] (a*((n+1:ℕ):O)) := by
  let g := a*((n+1:ℕ):O)
  have aA := RnGammaZero.gamma0_lt_canonicalAnswer
  have K := (native_epsilon_fixed_through_gamma0 hR (α:=a) le_rfl aE).1
  have M := gamma_mu_exact hR
  have h : g≤muVal R a := (gamma_index_bound n).le.trans_eq M.symm
  have U := native_nu_exact_critical_coefficients hR aA aE n h
  rw [K] at U
  have Legal : (stackOf [a]).Legal := ⟨trivial,aE,a1,aI,aI.le,aI.le⟩
  have S : CoreNuScope [a] g := ⟨by simp,Legal,by
    change g≤muBase 1 a; rw [gamma_arith_mu_exact]; exact (gamma_index_bound n).le⟩
  change nuVal R a g=(if CoreNuScope [a] g then fullNu [a] a
    (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2) g else 0)
  rw [if_pos S]
  exact U.trans (gamma_arith_nu_critical_coefficients n).symm

set_option pp.fullNames true in
#print axioms gamma_arith_nu_critical_coefficients
set_option pp.fullNames true in
#print axioms gamma_native_arith_nu_critical_coefficients
end LogicUnity.CrossRepo.DotWilkenBridgeGammaDepth
