import LogicUnity.CrossRepo.DotWilkenBridgeCriticalOffsets

namespace LogicUnity.CrossRepo.DotWilkenBridgeRestartPolynomial
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open Wilken2021W26PrincipalComponents hiding O
open Wilken2021W37FullLocalNu hiding O
open Wilken2021W54TrackingEvaluation
open DotWilkenHeight DotWilkenBridgeHighStarts DotWilkenBridgeCriticalOffsets
open RnKappaRecursion RnCarlsonRow2Recurrence

private noncomputable abbrev power (a : O) (m : ℕ) : O := a^((m+1:ℕ):O)

/-- Nonzero ordinal polynomials with finite coefficients and no constant
term, in decreasing base-a power order. The index is the last power's
positive exponent minus one. -/
inductive CyclePoly (a : O) : O → ℕ → Prop
  | single (m : ℕ) : CyclePoly a (power a m) m
  | append {b : O} {j : ℕ} (H : CyclePoly a b j) (m : ℕ)
      (D : power a m∣b) : CyclePoly a (b+power a m) m

private theorem powerEq {a : O} (e : IsEps a) (m : ℕ) :
    (ω:O)^(a*((m+1:ℕ):O))=power a m := by rw [power,opow_mul,e]

private theorem powerPos {a : O} (e : IsEps a) (j : ℕ) : 0<power a j :=
  opow_pos _ (zero_lt_one.trans (one_lt_of_eps e))

private theorem poly_pos {a b : O} {j : ℕ} (e : IsEps a) (P : CyclePoly a b j) :
    0<b := by
  cases P with
  | single => exact powerPos e j
  | append H D => exact (powerPos e j).trans_le le_add_self

private theorem poly_logend {a b : O} {j : ℕ} (e : IsEps a) (P : CyclePoly a b j) :
    logend b=a*((j+1:ℕ):O) := by
  cases P with
  | single => rw [←powerEq e j,mu_log_pow]
  | @append b k H D =>
    have ep := powerEq e j
    apply (isNormal_opow one_lt_omega0).strictMono.injective
    change (ω:O)^logend (b+power a j)=(ω:O)^(a*((j+1:ℕ):O))
    rw [opow_logend ((powerPos e j).trans_le le_add_self).ne']
    change tEnd (b+power a j)=(ω:O)^(a*((j+1:ℕ):O))
    rw [tEnd_add b (powerPos e j).ne',←ep,
      tEnd_of_principal (isPrincipal_add_omega0_opow _) (opow_ne_zero _ omega0_ne_zero)]

structure Anchor (R : Rows) (a : O) : Prop where
  eps : IsEps a
  below : a<DotAnswerCoreWall.A
  room : a < infOp 1
  fixed : kappaVal R a=a
  range : muBase 1 a≤(ω:O)^(a*ω)
  square : corePair [a] (a*a)=(a*a,a)
  cap : ∀ m : ℕ, power a m≤muBase 1 a → a*a*((m+1:ℕ):O)≤(stackOf [a]).cap
  arith : ∀ m : ℕ, power a m≤muBase 1 a → coreOps.nu [a] (power a m)=a*power a m

private theorem full_of_guarded {a b : O} (e : IsEps a) (ai : a < infOp 1)
    (B : b≤muBase 1 a) :
    coreOps.nu [a] b = fullNu [a] a (fun y => (corePair [a] y).1)
      (fun y => (corePair [a] y).2) b := by
  have ok : (stackOf [a]).Legal :=
    ⟨trivial,e,one_lt_of_eps e,ai,ai.le,ai.le⟩
  have S : CoreNuScope [a] b := ⟨by simp,ok,B⟩
  change (if CoreNuScope [a] b then fullNu [a] a (fun y => (corePair [a] y).1)
    (fun y => (corePair [a] y).2) b else 0)=_
  rw [if_pos S]

private theorem arith_offset_poly {a b : O} {j : ℕ}
    (e : IsEps a) (ai : a < infOp 1) (P : CyclePoly a b j) (r : b < infOp a)
    (w : a*a*((j+1:ℕ):O)≤(stackOf [a]).cap)
    (H : corePair [a] (a*a)=(a*a,a)) :
    depthOffset a (fun x => (corePair [a] x).1) (fun x => (corePair [a] x).2) b =
      a*a*((j+1:ℕ):O)+a := by
  have log := poly_logend e P
  have T := critical_restart_offset e ai w H
  have ne : power a j≠oneInf (baseΩ a) := by
    have B : power a j≤b := by
      rw [←powerEq e j,←log]
      exact (opow_logend (poly_pos e P).ne').trans_le (tEnd_le (poly_pos e P).ne')
    exact (B.trans_lt r).ne
  have logP : logend (power a j)=a*((j+1:ℕ):O) := by rw [←powerEq e j,mu_log_pow]
  have S := T.1
  unfold depthOffset queried at S ⊢
  rw [rhoExt_of_ne r.ne] ; rw [rhoExt_of_ne ne] at S
  simpa only [rhoOp,log,logP] using S

theorem cyclePoly_nu_common {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} {j : ℕ} (A : Anchor R a) (P : CyclePoly a b j)
    (W : b≤muBase 1 a) (N : b≤muVal R a) :
    nuVal R a b=coreOps.nu [a] b := by
  have e := A.eps
  have a1 := one_lt_of_eps e
  have ap := zero_lt_one.trans a1
  have bound (m : ℕ) : a*((m+1:ℕ):O)<a*ω :=
    (Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 _)
  have Wroom := (evalMuBounds (.inl rfl : IsE1 (1:O)) e a1 A.room).2
  have Pr (m : ℕ) (U : power a m≤muVal R a) : nuVal R a (power a m)=a*power a m := by
    have K := nuVal_power_exact_through_first_cycles hR A.below e (bound m).le
      (mul_pos ap (by exact_mod_cast Nat.succ_pos m)) ((powerEq e m).trans_le U)
    rwa [powerEq e m,A.fixed] at K
  induction P with
  | single m => exact (Pr m N).trans (A.arith m W).symm
  | @append g j P m D IH =>
    let z := power a m
    have zp := powerPos e m
    have gp := poly_pos e P
    have X : g<g+z := lt_add_of_pos_right _ zp
    have gW := X.le.trans W
    have gN := X.le.trans N
    have zW := le_add_self.trans W
    have zN := le_add_self.trans N
    have f : (ω:O)^(a*((j+1:ℕ):O))≤g := by
      rw [←poly_logend e P]
      exact (opow_logend gp.ne').trans_le (tEnd_le gp.ne')
    have off := arith_offset_poly e A.room P (gW.trans_lt Wroom)
      (A.cap j (((powerEq e j).symm.trans_le f).trans gW)) A.square
    have ze := powerEq e m
    have za : IsAddPrincipal z := by
      change IsAddPrincipal (power a m)
      rw [←ze]
      exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
    have z1 : 1<z := one_lt_opow.2 ⟨a1,by exact_mod_cast Nat.succ_ne_zero m⟩
    have zs : Order.IsSuccLimit (g+z) :=
      Ordinal.isSuccLimit_add g (isSuccLimit_of_isPrincipal_add z1 za.1)
    have Ch : IsLastSplit g z (g+z) := ⟨rfl,za.1,za.2,D⟩
    have AR := fullNu_lim [a] a (fun y => (corePair [a] y).1)
      (fun y => (corePair [a] y).2) zs Ch gp.ne'
    rw [←full_of_guarded e A.room W,←full_of_guarded e A.room gW,
      ←full_of_guarded e A.room zW,off,←IH gW gN,A.arith m zW] at AR
    have thin : g<(ω:O)^(a*ω) := by
      exact (X.trans_le W).trans_le A.range
    have V := native_nu_add_power_before_cycle_limit hR A.below e gp thin (bound m).le
      (by rw [ze]; exact N)
    rw [ze,poly_logend e P,A.fixed,mul_add,←mul_assoc] at V
    have p : IsPrincipal (·+·) (a*z) := (eval_mul_principal (epsP₁₉ e) za).1
    have l : a<a*z := by
      simpa only [mul_one] using (Ordinal.isNormal_mul_right ap).strictMono z1
    rw [add_assoc,add_assoc,p.add_eq_right l] at AR
    exact V.trans AR.symm


open DotWilkenBridgeTernaryFinite (α finite_ternary_fixed finite_ternary_arg finite_ternary_wilken_mu)
open DotWilkenBridgeTernaryLimit (τ ternary_limit_wilken_mu)

theorem finite_ternary_anchor {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    Anchor R (α n) := by
  let a := α n
  have e := finite_ternary_fixed n
  have a1 := one_lt_of_eps e
  have ap := zero_lt_one.trans a1
  have ai : a < infOp 1 := by rw [infOp_one]; exact (finite_ternary_arg n).2
  have lt := (RnTernaryVeblen.sec_lt_phiOmega00 (n+1)).trans_le RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  have aA := lt.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR lt.le e
  have W : muBase 1 a < a^((n+1+1:ℕ):O) := by
    have E : a^((n+1+1:ℕ):O)=a^((n+1:ℕ):O)*a := by rw [Nat.cast_succ,opow_add_one]
    rw [finite_ternary_wilken_mu n,E]
    exact (mul_lt_mul_iff_right₀ (opow_pos _ ap)).2 (by
      have T := omega0_le_of_opow_self e
      apply T.lt_of_ne
      intro h
      have eq : (ω:O)^a=a := e
      have hh : (ω:O)=a := h
      rw [←hh] at eq
      exact one_lt_omega0.ne ((isNormal_opow one_lt_omega0).strictMono.injective
        ((opow_one (ω:O)).trans eq.symm)))
  refine ⟨e,aA,ai,K,?_,DotWilkenBridgeTernaryNu.ternary_square_arithmetic_pair n,?_,?_⟩
  · rw [opow_mul,e]
    exact W.le.trans ((opow_lt_opow_iff_right a1).2 (natCast_lt_omega0 _)).le
  · intro m B
    have t : (↑(m+1):O)<(↑(n+1+1):O) :=
      (opow_lt_opow_iff_right a1).1 (B.trans_lt W)
    have T : (↑(m+1):O)≤(↑(n+1):O) := by
      apply Order.lt_add_one_iff.1
      rwa [←Nat.cast_succ]
    change a*a*((m+1:ℕ):O)≤lambdaOp (baseΩ 1) (baseΩ a) a
    rw [baseΩ_one,DotWilkenBridgeTernaryNu.ternary_lambda_exact n,←mul_assoc]
    exact (mul_le_mul_iff_right₀ (mul_pos ap ap)).2 T
  · intro m B
    have za : IsAddPrincipal (power a m) := by
      rw [←powerEq e m]
      exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
    have z1 : 1<power a m := one_lt_opow.2 ⟨a1,by exact_mod_cast Nat.succ_ne_zero m⟩
    exact DotWilkenBridgeTernaryPrincipalNu.ternary_arith_principal_nu_full_domain n za z1 B

open DotWilkenBridgeTernaryLimit (Ω d)
open Wilken2021W22Witness (UpperClosed theta0_data)
open HeightThetaSvo (omega0_lt_Ω₁ theta_std_two_one_mul_add bigTheta_std_two_three_one)
open HeightStopsTernaryVeblen (theta_std_two_zero_opow_two_mul_omega)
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


theorem limit_ternary_anchor {R : Rows} (hR : presents (·≤2) false R) :
    Anchor R τ := by
  have e : IsEps τ := RnTernaryVeblen.omega0_opow_phiOmega00
  have a1 := one_lt_of_eps e
  have ap := zero_lt_one.trans a1
  have aA := RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
    RnTernaryVeblen.phiOmega00_le_valueIndex_chain2 e
  have arithRoom : τ < infOp 1 := by
    rw [infOp_one]
    exact argTheta.1 ▸ (theta0_data stdLadder argTheta.2 (argClosed.tlimZero stdLadder)).2
  refine ⟨e,aA,arithRoom,K,?_,limit_square_arithmetic_pair,?_,?_⟩
  · rw [ternary_limit_wilken_mu,opow_mul,e]
  · intro m B
    change τ*τ*((m+1:ℕ):O)≤lambdaOp (baseΩ 1) (baseΩ τ) τ
    rw [baseΩ_one,DotWilkenBridgeTernaryLimitPrincipal.ternary_limit_lambda_exact,←mul_assoc]
    exact (mul_le_mul_iff_right₀ (mul_pos ap ap)).2 (natCast_lt_omega0 _).le
  · intro m B
    have za : IsAddPrincipal (power τ m) := by
      rw [←powerEq e m]
      exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
    have z1 : 1<power τ m := one_lt_opow.2 ⟨a1,by exact_mod_cast Nat.succ_ne_zero m⟩
    exact DotWilkenBridgeTernaryLimitPrincipal.limit_arith_principal_nu za z1
      (B.trans_eq ternary_limit_wilken_mu)

set_option pp.fullNames true in
#print axioms cyclePoly_nu_common
set_option pp.fullNames true in
#print axioms finite_ternary_anchor
set_option pp.fullNames true in
#print axioms limit_ternary_anchor


theorem finite_ternary_cyclePoly_nu {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) {b : O} {j : ℕ} (P : CyclePoly (α n) b j)
    (W : b≤muBase 1 (α n)) (N : b≤muVal R (α n)) :
    nuVal R (α n) b=coreOps.nu [α n] b :=
  cyclePoly_nu_common hR (finite_ternary_anchor hR n) P W N

theorem limit_ternary_cyclePoly_nu {R : Rows} (hR : presents (·≤2) false R)
    {b : O} {j : ℕ} (P : CyclePoly τ b j)
    (W : b≤τ^ω) (N : b≤muVal R τ) :
    nuVal R τ b=coreOps.nu [τ] b :=
  cyclePoly_nu_common hR (limit_ternary_anchor hR) P
    (W.trans_eq ternary_limit_wilken_mu.symm) N

set_option pp.fullNames true in
#print axioms finite_ternary_cyclePoly_nu
set_option pp.fullNames true in
#print axioms limit_ternary_cyclePoly_nu
end LogicUnity.CrossRepo.DotWilkenBridgeRestartPolynomial
