import LogicUnity.CrossRepo.DotWilkenBridgeTernaryNu
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimitPrincipal
import LogicUnity.CrossRepo.Wilken2021W73IntrinsicKappaSplit

namespace LogicUnity.CrossRepo.DotWilkenBridgeCriticalOffsets
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open Wilken2021W45FirstSegmentKappaDepth
open Wilken2021W54TrackingEvaluation
open Wilken2021W26PrincipalComponents hiding O
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W69LocalMultipleKappa (local_finite_multiples)
open Wilken2021W73IntrinsicKappaSplit (intrinsic_additive_cut)
open Wilken2021W37FullLocalNu hiding O
open RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenHeight DotWilkenBridgeHighStarts

private theorem mul_succ_left (u : O) (n : ℕ) :
    u+u*(n:O)=u*((n+1:ℕ):O) := by
  rw [←show (1:O)+(n:O)=((n+1:ℕ):O) by
    rw [←Nat.cast_one,←Nat.cast_add,Nat.add_comm],mul_add,mul_one]

/-- Repetition of an additive-principal arithmetic local block retains
the same final depth: each earlier copy's depth is absorbed. -/
theorem repeated_principal_depth {r : Stack} {u d : O} (U : IsAddPrincipal u) (du : d<u)
    (H : ∀ s : State, s.stack=r → s.x=u → kappaDepth s=(u,d)) (n : ℕ) :
    ∀ s : State, s.stack=r → s.x=u*((n+1:ℕ):O) → kappaDepth s=(u*((n+1:ℕ):O),d) := by
  obtain ⟨j,J⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 U.1).resolve_left U.2
  change (ω:O)^j=u at J
  have up := U.2.bot_lt
  induction n with
  | zero =>
    intro s hs sx
    simpa only [Nat.zero_add,Nat.cast_one,mul_one] using
      H s hs (by simpa only [Nat.zero_add,Nat.cast_one,mul_one] using sx)
  | succ n ih =>
    intro s hs sx
    have V : s.x=u+u*((n+1:ℕ):O) := sx.trans (mul_succ_left u (n+1)).symm
    have P : u<s.x := (lt_add_of_pos_right _ (mul_pos up (by exact_mod_cast Nat.succ_pos n))).trans_eq V.symm
    have F : u*((n+1:ℕ):O)<s.x :=
      ((Ordinal.isNormal_mul_right up).strictMono (by exact_mod_cast Nat.lt_succ_self (n+1))).trans_eq sx.symm
    have Z := (up.trans P).ne'
    have N : ¬IsAddPrincipal s.x := fun h => (h.1 P F).ne V.symm
    have logeq : log ω s.x=j := by
      apply (log_eq_iff one_lt_omega0 Z j).2
      refine ⟨by rw [J]; exact P.le,?_⟩
      rw [opow_add_one,J,sx]
      exact (Ordinal.isNormal_mul_right up).strictMono (natCast_lt_omega0 _)
    let C := chosenCut s Z N
    have G := intrinsic_additive_cut s Z N
    change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at G
    rw [logeq,J] at G
    have D : C.d=u*((n+1:ℕ):O) := G.2.trans (by rw [V,Ordinal.add_sub_cancel])
    have GC := H (s.cut C.g C.gle) hs G.1
    have DC := ih (s.cut C.d C.dle) hs D
    rw [kappaDepth_sum s Z N]
    change ((kappaDepth (s.cut C.g C.gle)).total+(kappaDepth (s.cut C.d C.dle)).1,
      (kappaDepth (s.cut C.d C.dle)).2)=_
    rw [GC,DC]
    change (u+d+u*((n+1:ℕ):O),d)=_
    rw [add_assoc,principal_add_mul_absorb U.1 du
      (by exact_mod_cast Nat.succ_ne_zero n),mul_succ_left]

private theorem chi_at_base_power {a : O} (e : IsEps a) (j : ℕ) :
    chi (baseΩ a) (a^((j+1:ℕ):O))=1 := by
  let L := baseLadder (.inr e)
  have ap := zero_lt_one.trans (one_lt_of_eps e)
  have C : (ω:O)^(a*((j+1:ℕ):O))=a^((j+1:ℕ):O) := by rw [opow_mul,e]
  have d : a*((j+1:ℕ):O)<(baseΩ a) 1 := by
    have ai := lt_infOp (.inr e)
    have oi := (omega0_le_of_opow_self e).trans_lt ai
    exact ((epsMult₁₉ (opow_infOp (.inr e))).1 ai
      ((natCast_lt_omega0 (j+1)).trans oi)).trans (infOp_lt_baseΩ_one (.inr e))
  rw [←C,chi_opow L e d,Nat.cast_succ,mul_add_one,chi_add L _ ap.ne']
  rw [←baseΩ_zero a]; exact chi_Omega0

private theorem logend_at_base_power {a : O} (e : IsEps a) (j : ℕ) :
    logend (a^((j+1:ℕ):O))=a*((j+1:ℕ):O) := by
  rw [←show (ω:O)^(a*((j+1:ℕ):O))=a^((j+1:ℕ):O) by rw [opow_mul,e],mu_log_pow]

/-- Exact arithmetic offset at a finite cycle restart. The κ/dp
scope must contain the relevant multiple of the square. -/
theorem critical_restart_offset {a : O} (e : IsEps a) (aI : a < infOp 1)
    {j : ℕ} (scope : a*a*((j+1:ℕ):O)≤(stackOf [a]).cap)
    (H : corePair [a] (a*a)=(a*a,a)) :
    depthOffset a (fun x => (corePair [a] x).1) (fun x => (corePair [a] x).2)
      (a^((j+1:ℕ):O))=a*a*((j+1:ℕ):O)+a ∧ dualAt a (a^((j+1:ℕ):O))=0 := by
  let L := baseLadder (.inr e)
  have a1 := one_lt_of_eps e
  have ap := zero_lt_one.trans a1
  have legal : (stackOf [a]).Legal := ⟨trivial,e,a1,aI,aI.le,aI.le⟩
  have U : IsAddPrincipal (a*a) := by
    have E : (ω:O)^(a+a)=a*a := by rw [opow_add,e]
    exact ⟨E ▸ isPrincipal_add_omega0_opow _,E ▸ opow_ne_zero _ omega0_pos.ne'⟩
  have mI := (epsMult₁₉ (opow_infOp (.inl rfl : IsE1 (1:O)))).1
  have wI : (ω:O) < infOp 1 := (omega0_lt_epsilon 0).trans
    (Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le)
  have a2I := (mI aI aI).trans_eq (Stack.shared_inf legal).symm
  have rI := (mI (mI aI aI) ((natCast_lt_omega0 (j+1)).trans wI)).trans_eq
    (Stack.shared_inf legal).symm
  have S₀ : CoreKappaScope [a] (a*a) :=
    ⟨legal,(Ordinal.le_mul_left _ (by exact_mod_cast Nat.succ_pos j)).trans scope,a2I⟩
  have S : CoreKappaScope [a] (a*a*((j+1:ℕ):O)) := ⟨legal,scope,rI⟩
  have EX : ∀ s : State, s.stack=stackOf [a] → s.x=a*a → kappaDepth s=(a*a,a) := by
    rintro ⟨r,b,W,C,I⟩ h k
    change r=stackOf [a] at h
    change b=a*a at k
    subst r
    subst b
    rw [corePair,dif_pos S₀] at H
    exact H
  have lt : a<a*a := by
    simpa only [mul_one] using (Ordinal.isNormal_mul_right ap).strictMono a1
  have P : corePair [a] (a*a*((j+1:ℕ):O))=(a*a*((j+1:ℕ):O),a) := by
    rw [corePair,dif_pos S]
    exact repeated_principal_depth U lt EX j _ rfl rfl
  have bI : a^((j+1:ℕ):O) < infOp a := by
    have Y : a < infOp a := lt_infOp (.inr e)
    have ωI := (omega0_le_of_opow_self e).trans_lt Y
    have E : a^ω < infOp a := by
      rw [←show (ω:O)^(a*ω)=a^ω by rw [opow_mul,e]]
      exact ((opow_lt_opow_iff_right one_lt_omega0).2 ((epsMult₁₉ (opow_infOp (.inr e))).1 Y ωI)).trans_eq
        (opow_infOp (.inr e))
    exact ((opow_lt_opow_iff_right a1).2 (natCast_lt_omega0 _)).trans E
  have log := logend_at_base_power e j
  have q := wilken_rho_cycle_ordinal e j (σ:=0) ap (by simpa only [add_zero] using log)
  simp only [zero_sub,add_zero,←mul_assoc] at q
  refine ⟨?_,?_⟩
  · rw [depthOffset,queried,rhoExt_of_ne bI.ne,q,P]
  · rw [dualAt,chiExt_of_ne bI.ne,chi_at_base_power e j,Nat.sub_self]

set_option pp.fullNames true in
#print axioms repeated_principal_depth
set_option pp.fullNames true in
#print axioms critical_restart_offset


open DotWilkenBridgeTernaryFinite (α finite_ternary_fixed finite_ternary_arg finite_ternary_wilken_mu)

/-- A nonprincipal successor witness at every finite named cycle,
without assuming full equality of the two μ domains. -/
theorem finite_ternary_restart_successor_nu (n j : ℕ) (jn : j≤n) :
    let a := α n
    let g := a^((j+1:ℕ):O)
    coreOps.nu [a] (g+1)=a*g+a*a*((j+1:ℕ):O)+a := by
  let a := α n
  let g := a^((j+1:ℕ):O)
  have e := finite_ternary_fixed n
  have a1 := one_lt_of_eps e
  have ap := zero_lt_one.trans a1
  have ai : a < infOp 1 := by rw [infOp_one]; exact (finite_ternary_arg n).2
  have jn' : (↑(j+1):O)≤(↑(n+1):O) := by exact_mod_cast Nat.succ_le_succ jn
  have cap : a*a*((j+1:ℕ):O)≤(stackOf [a]).cap := by
    change a*a*((j+1:ℕ):O)≤lambdaOp (baseΩ 1) (baseΩ a) a
    rw [baseΩ_one,DotWilkenBridgeTernaryNu.ternary_lambda_exact n,←mul_assoc]
    exact (mul_le_mul_iff_right₀ (mul_pos ap ap)).2 jn'
  have op : g≤a^((n+1:ℕ):O) := opow_le_opow_right ap jn'
  have gt : g<muBase 1 a := by
    rw [finite_ternary_wilken_mu]
    exact op.trans_lt (by
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ (opow_pos ((n+1:ℕ):O) ap)).2 one_lt_omega0)
  have legal : (stackOf [a]).Legal := ⟨trivial,e,a1,ai,ai.le,ai.le⟩
  have Q : CoreNuScope [a] (g+1) := ⟨by simp,legal,Order.add_one_le_of_lt gt⟩
  have Qg : CoreNuScope [a] g := ⟨by simp,legal,gt.le⟩
  have eG : (ω:O)^(a*((j+1:ℕ):O))=g := by rw [opow_mul,e]
  have gP : IsAddPrincipal g := ⟨eG ▸ isPrincipal_add_omega0_opow _,(opow_pos _ ap).ne'⟩
  have g1 : 1<g := one_lt_opow.2 ⟨a1,by exact_mod_cast Nat.succ_ne_zero j⟩
  have A := DotWilkenBridgeTernaryPrincipalNu.ternary_arith_principal_nu_full_domain n gP g1 gt.le
  change (if CoreNuScope [a] g then fullNu [a] a (fun x => (corePair [a] x).1)
    (fun x => (corePair [a] x).2) g else 0)=_ at A
  rw [if_pos Qg] at A
  have O := critical_restart_offset e ai cap (DotWilkenBridgeTernaryNu.ternary_square_arithmetic_pair n)
  change (if CoreNuScope [a] (g+1) then fullNu [a] a (fun x => (corePair [a] x).1)
    (fun x => (corePair [a] x).2) (g+1) else 0)=_
  rw [if_pos Q,fullNu_successor,A,O.1,O.2,Nat.cast_zero,zero_mul,add_zero,add_assoc]

theorem finite_native_restart_successor_nu {R : Rows}
    (hR : presents (·≤2) false R) (n j : ℕ) (jn : j≤n)
    (N : (α n)^((j+1:ℕ):O)<muVal R (α n)) :
    nuVal R (α n) ((α n)^((j+1:ℕ):O)+1) =
      coreOps.nu [α n] ((α n)^((j+1:ℕ):O)+1) := by
  let a := α n
  let g := a^((j+1:ℕ):O)
  have lt := (RnTernaryVeblen.sec_lt_phiOmega00 (n+1)).trans_le RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  have aA := lt.trans (nativeChainIndex_lt_A 1)
  have e := finite_ternary_fixed n
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR lt.le e
  have a1 := one_lt_of_eps e
  have ap := zero_lt_one.trans a1
  have t : a*((j+1:ℕ):O)<a*ω :=
    (Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 _)
  have eG : (ω:O)^(a*((j+1:ℕ):O))=g := by rw [opow_mul,e]
  have W := native_lh2_before_cycle_limit hR aA e (opow_pos _ ap) N
    (by change g<(ω:O)^(a*ω); rw [←eG]; exact (opow_lt_opow_iff_right one_lt_omega0).2 t)
  have C := nuVal_power_exact_through_first_cycles hR aA e t.le
    (mul_pos ap (by exact_mod_cast Nat.succ_pos j)) (eG.trans_le N.le)
  obtain ⟨a1,ai⟩ := DotAnswerCoreWall.admissible_epsilon e
  rw [eG,K] at C
  rw [nuVal_succ_eq_lh2_add_kappa hR a1 aA ai N,W,K]
  rw [finite_ternary_restart_successor_nu n j jn, C,logend_at_base_power e j,←mul_assoc]

set_option pp.fullNames true in
#print axioms finite_ternary_restart_successor_nu
set_option pp.fullNames true in
#print axioms finite_native_restart_successor_nu

open DotWilkenBridgeTernaryLimit (τ Ω d ternary_limit_wilken_mu)
open Wilken2021W22Witness (UpperClosed theta0_data)
open HeightThetaSvo (omega0_lt_Ω₁ theta_std_two_one_mul_add bigTheta_std_two_three_one)
open HeightStopsTernaryVeblen (theta_std_two_zero_opow_two_mul_omega)
open DotWilkenBridgeTernaryLimitPrincipal

private theorem limitE : IsEps τ := RnTernaryVeblen.omega0_opow_phiOmega00
private theorem limit1 : (1:O)<τ := one_lt_of_eps limitE
private theorem limitP : IsAddPrincipal τ := epsP₁₉ limitE
private theorem argTheta : thetaLim stdΩ 0 d=τ ∧ d<thetaLimSup stdΩ 1 := by
  let L := stdLadder
  have T1 : d=Ω^((2:O))*ω := by
    change Ω*(Ω*ω)=Ω^((2:O))*ω
    rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,←mul_assoc]
  have hlt : d<Ω^Ω := by
    rw [T1]
    have h : (2:O)+1<Ω := (natCast_lt_omega0 3).trans omega0_lt_Ω₁
    have u : Ω^(2:O)*ω<Ω^((2:O)+1) := by
      rw [opow_add_one]
      exact (Ordinal.isNormal_mul_right (opow_pos _ (L.pos 1))).strictMono omega0_lt_Ω₁
    exact u.trans ((opow_lt_opow_iff_right (L.one_lt 0)).2 h)
  have A2 : d<thetaSup stdΩ 2 1 :=
    hlt.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 3)
  have dD : d<thetaLimSup stdΩ 1 := A2.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have eval : thetaLim stdΩ 0 d=τ := by
    rw [thetaLim_eq L (by decide) A2,T1]
    exact theta_std_two_zero_opow_two_mul_omega
  exact ⟨eval,dD⟩

private theorem argClosed : UpperClosed stdΩ 0 d := by
  let L := stdLadder
  have T1 : d=Ω^((2:O))*ω := by
    change Ω*(Ω*ω)=Ω^((2:O))*ω
    rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,←mul_assoc]
  have e0 : thetaLim stdΩ 1 (Ω+1)=d := by
    have A : Ω+1<dom stdΩ 2 1 := by
      rw [dom,if_neg (by decide : ¬ 1+1<(2:ℕ))]
      exact L.add_one_lt (L.lt_succ 1)
    rw [thetaLim_eq_of_lt_dom L (by decide : (1:ℕ)<2) A]
    have U := theta_std_two_one_mul_add (L.one_lt 0) (L.one_lt 0)
    rw [T1]; simpa only [mul_one,opow_one,one_add_one_eq_two] using U
  rw [←e0]
  exact .theta (by decide)
    ((L.add_one_lt (L.lt_succ 1)).trans (Omega_lt_thetaLimSup L 1))
    (.sum (UpperClosed.omega L (m:=0) (k:=1) (by decide)) (.small le_rfl))

private theorem limitI : τ < infOp 1 := by
  rw [infOp_one]
  exact argTheta.1 ▸ (theta0_data stdLadder argTheta.2 (argClosed.tlimZero stdLadder)).2

private theorem limit_eval_singleton : eval [τ]=τ := by
  have z := upsilonSeg_eq_zero_iff.2 (limitI.trans_eq upsilon_one.symm)
  have T : tsExt τ=tsBase 1 τ := by
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base z (Or.inl rfl)
  exact (T.trans limit_ts_base) ▸
    (Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ limitP

theorem limit_square_arithmetic_pair : corePair [τ] (τ*τ)=(τ*τ,τ) := by
  have Legal : (stackOf [τ]).Legal := ⟨trivial,limitE,limit1,limitI,limitI.le,limitI.le⟩
  have cap : τ*τ≤(stackOf [τ]).cap := by
    change τ*τ≤lambdaOp (baseΩ 1) (baseΩ τ) τ
    rw [baseΩ_one,ternary_limit_lambda_exact,←mul_assoc]
    exact Ordinal.le_mul_left _ omega0_pos
  have a2I : τ*τ< infOp (stackOf [τ]).base :=
    ((epsMult₁₉ (opow_infOp (.inl rfl))).1 limitI limitI).trans_eq (Stack.shared_inf Legal).symm
  have S : CoreKappaScope [τ] (τ*τ) := ⟨Legal,cap,a2I⟩
  rw [corePair,dif_pos S]
  let s : State := ⟨stackOf [τ],τ*τ,Legal,S.2.1,a2I⟩
  change kappaDepth s=(τ*τ,τ)
  have t : s.stack.base=τ := rfl
  have X : s.x=τ*τ := rfl
  have E : ω^(τ+τ)=τ*τ := by rw [opow_add,limitE]
  have P : IsAddPrincipal s.x := ⟨(E.trans X.symm) ▸ isPrincipal_add_omega0_opow _,
    ((E.trans X.symm) ▸ opow_pos _ omega0_pos).ne'⟩
  have ap := zero_lt_one.trans limit1
  have l : s.stack.base<s.x := by
    rw [t,X]
    simpa only [mul_one] using (Ordinal.isNormal_mul_right ap).strictMono limit1
  have N : ¬ IsEps s.x := by
    intro ep
    have J : τ+τ=τ*τ := (isNormal_opow one_lt_omega0).strictMono.injective
      (E.trans (show ω^(τ*τ)=τ*τ from ep).symm)
    have T : τ+τ<τ*τ := by
      rw [←Ordinal.mul_two]
      exact (Ordinal.isNormal_mul_right ap).strictMono
        ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self limitE))
    exact T.ne J
  have C : log ω (s.x/s.stack.base)=τ := by
    rw [X,t,Ordinal.mul_div_cancel _ ap.ne']
    exact (congrArg (log ω) limitE.symm).trans (log_opow one_lt_omega0 τ)
  have H := kappaDepth_log s P l N
  dsimp only at H
  rw [H]
  have V : (kappaDepth (s.cut _ (current_quotient_guard
      (reference_policy s.stack.bases (s.stack.bases_E s.legal)) (s.stack.baseE s.legal)
      (s.stack.countable_base s.legal) l s.inside P N).1)).total=τ := by
    have G := local_finite_multiples limitE (limit_eval_singleton) 1
      (s.cut _ (current_quotient_guard
        (reference_policy s.stack.bases (s.stack.bases_E s.legal)) (s.stack.baseE s.legal)
        (s.stack.countable_base s.legal) l s.inside P N).1) rfl
      (by change log ω (s.x/s.stack.base)=τ*(1:ℕ); simpa using C)
    rw [G]
    simp [Pair.total]
  rw [V]
  have KK : principalκ s=τ*τ := by
    change localKappaPrincipal 0 0 [τ] (τ*τ)=_
    have cut : kappaCut 0 0 [τ] (τ*τ)=[τ] := by
      have G : τ<τ*τ := by simpa only [t,X] using l
      simp [kappaCut,segPrefix,evalLast,G]
    have m : mnfFactors (τ*τ)=[τ,τ] := by
      apply mnf_unique (mnf_normal _)
      · refine ⟨by simp,?_⟩
        intro x hx
        have e : x=τ := by simpa using hx
        rw [e]
        exact ⟨epsMult₁₉ limitE,limitP⟩
      · simpa using mnf_prod (show IsAddPrincipal (τ*τ) from P)
    unfold localKappaPrincipal
    rw [cut]
    simp [mnfHead,mnfTail,m,evalLast,limit_eval_singleton]
  rw [KK]

theorem limit_restart_successor_nu (j : ℕ) :
    let a := τ
    let g := a^((j+1:ℕ):O)
    coreOps.nu [a] (g+1)=a*g+a*a*((j+1:ℕ):O)+a := by
  let a := τ
  let g := a^((j+1:ℕ):O)
  have e := limitE
  have a1 := one_lt_of_eps e
  have ap := zero_lt_one.trans a1
  have ai : a < infOp 1 := limitI
  have cap : a*a*((j+1:ℕ):O)≤(stackOf [a]).cap := by
    change a*a*((j+1:ℕ):O)≤lambdaOp (baseΩ 1) (baseΩ a) a
    rw [baseΩ_one,ternary_limit_lambda_exact,←mul_assoc]
    exact (mul_le_mul_iff_right₀ (mul_pos ap ap)).2 (natCast_lt_omega0 _).le
  have gt : g<muBase 1 a := by
    rw [ternary_limit_wilken_mu]
    exact (opow_lt_opow_iff_right a1).2 (natCast_lt_omega0 _)
  have legal : (stackOf [a]).Legal := ⟨trivial,e,a1,ai,ai.le,ai.le⟩
  have Q : CoreNuScope [a] (g+1) := ⟨by simp,legal,Order.add_one_le_of_lt gt⟩
  have Qg : CoreNuScope [a] g := ⟨by simp,legal,gt.le⟩
  have eG : (ω:O)^(a*((j+1:ℕ):O))=g := by rw [opow_mul,e]
  have gP : IsAddPrincipal g := ⟨eG ▸ isPrincipal_add_omega0_opow _,(opow_pos _ ap).ne'⟩
  have g1 : 1<g := one_lt_opow.2 ⟨a1,by exact_mod_cast Nat.succ_ne_zero j⟩
  have A := limit_arith_principal_nu gP g1 (gt.le.trans_eq ternary_limit_wilken_mu)
  change (if CoreNuScope [a] g then fullNu [a] a (fun x => (corePair [a] x).1)
    (fun x => (corePair [a] x).2) g else 0)=_ at A
  rw [if_pos Qg] at A
  have O := critical_restart_offset e ai cap (limit_square_arithmetic_pair)
  change (if CoreNuScope [a] (g+1) then fullNu [a] a (fun x => (corePair [a] x).1)
    (fun x => (corePair [a] x).2) (g+1) else 0)=_
  rw [if_pos Q,fullNu_successor,A,O.1,O.2,Nat.cast_zero,zero_mul,add_zero,add_assoc]

theorem limit_native_restart_successor_nu {R : Rows}
    (hR : presents (·≤2) false R) (j : ℕ)
    (N : τ^((j+1:ℕ):O)<muVal R τ) :
    nuVal R τ (τ^((j+1:ℕ):O)+1) =
      coreOps.nu [τ] (τ^((j+1:ℕ):O)+1) := by
  let a := τ
  let g := a^((j+1:ℕ):O)
  have lt := RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  have aA := RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
  have e := limitE
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR lt e
  have a1 := one_lt_of_eps e
  have ap := zero_lt_one.trans a1
  have t : a*((j+1:ℕ):O)<a*ω :=
    (Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 _)
  have eG : (ω:O)^(a*((j+1:ℕ):O))=g := by rw [opow_mul,e]
  have W := native_lh2_before_cycle_limit hR aA e (opow_pos _ ap) N
    (by change g<(ω:O)^(a*ω); rw [←eG]; exact (opow_lt_opow_iff_right one_lt_omega0).2 t)
  have C := nuVal_power_exact_through_first_cycles hR aA e t.le
    (mul_pos ap (by exact_mod_cast Nat.succ_pos j)) (eG.trans_le N.le)
  obtain ⟨a1,ai⟩ := DotAnswerCoreWall.admissible_epsilon e
  rw [eG,K] at C
  rw [nuVal_succ_eq_lh2_add_kappa hR a1 aA ai N,W,K]
  rw [limit_restart_successor_nu j, C,logend_at_base_power e j,←mul_assoc]

set_option pp.fullNames true in
#print axioms limit_square_arithmetic_pair
set_option pp.fullNames true in
#print axioms limit_restart_successor_nu
set_option pp.fullNames true in
#print axioms limit_native_restart_successor_nu
end LogicUnity.CrossRepo.DotWilkenBridgeCriticalOffsets
