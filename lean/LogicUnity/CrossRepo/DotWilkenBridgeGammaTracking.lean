import LogicUnity.CrossRepo.DotWilkenBridgeHighStarts
import LogicUnity.CrossRepo.DotWilkenBridgeVeblenAnchors
import LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture

namespace LogicUnity.CrossRepo.DotWilkenBridgeGammaTracking
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A)
open Wilken2021W22Witness
open Wilken2021W26PrincipalComponents (nu_fiber)
open Wilken2021W37FullLocalNu (fullNu fullNu_principal)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeHighStarts DotWilkenBridgeVeblenCofinality DotWilkenBridgeVeblenLower
open HeightThetaGammaZero (bigTheta_std_two_two_zero_eq_gamma0 bigTheta_std_two_two_zero_lt_oneInf
  theta_std_two_zero_Omega1_sq theta_std_two_one_Omega1 isSuccLimit_gamma0_local)

noncomputable abbrev a : O := Γ₀
noncomputable abbrev D : O := stdΩ 1*stdΩ 1

theorem gamma_mu_exact {R : Rows} (hR : presents (·≤2) false R) :
    muVal R a=a*ω := by
  have ep := RnGammaZero.omega0_opow_gamma0
  have S := self_exceeding_mu_at_every_gamma hR RnGammaZero.gamma0_lt_canonicalAnswer
    isSuccLimit_gamma0_local.bot_lt (veblen_gamma_zero 0)
  exact (native_Gamma_wall_and_mu_of_self_exceeding hR S).2

theorem gamma_arith_mu_exact : muBase 1 a=a*ω :=
  (pure_mu_bridge_gamma0 RnWilken313.presents_rows).symm.trans (gamma_mu_exact RnWilken313.presents_rows)

theorem thetaLim_at_gamma0 : thetaLim stdΩ 0 D=a := by
  have C : bigTheta stdΩ 2 2 1=D := by
    rw [bigTheta_top (Ω:=stdΩ) (n:=2) (k:=2) (j:=1) (by omega)]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    rw [theta_zero (by omega) stdLadder,theta_std_two_one_Omega1]
  have B := C ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 2
  rw [thetaLim_eq stdLadder (by decide) B]
  exact theta_std_two_zero_Omega1_sq

private theorem D_closed : UpperClosed stdΩ 0 D := by
  have B : stdΩ 1<dom stdΩ 2 1 := by
    rw [dom,if_neg (by decide : ¬ 1+1<(2:ℕ))]
    exact stdLadder.lt_succ 1
  have C := (thetaLim_eq_of_lt_dom stdLadder (by decide : (1:ℕ)<2) B).trans
    theta_std_two_one_Omega1
  change UpperClosed stdΩ 0 (stdΩ 1*stdΩ 1)
  rw [←C]
  exact .theta (by decide) ((stdLadder.lt_succ 1).trans (Omega_lt_thetaLimSup stdLadder 1))
    (UpperClosed.omega stdLadder (by decide))

private theorem aI : a< infOp 1 := by
  change (Γ₀:O)< infOp 1
  rw [infOp_one,←bigTheta_std_two_two_zero_eq_gamma0]
  exact bigTheta_std_two_two_zero_lt_oneInf

private theorem aE : IsEps a := RnGammaZero.omega0_opow_gamma0
private theorem aP : IsAddPrincipal a := epsP₁₉ aE
private theorem a1 : (1:O)<a := one_lt_of_eps aE

theorem gamma_ts_base : tsBase 1 a=[a] := by
  have T := D_closed.tlimZero stdLadder
  have dd : D<thetaLimSup stdΩ 1 := by
    apply TLim_dom stdLadder T (by decide)
    change stdΩ 1*stdΩ 1<stdΩ 2
    exact HeightThetaGammaZero.mul_lt_stdΩ_succ (stdLadder.lt_succ 1) (stdLadder.lt_succ 1)
  have H := (theta0_data stdLadder dd T).1
  rw [thetaLim_at_gamma0] at H
  have gt : stdΩ 0<a := a1
  have len : locLen stdΩ a=1 := by
    apply locLen_one_of_next stdLadder H gt
    apply locNext_max stdLadder H gt H.self_mem gt
    intro b hb bl
    rw [←thetaLim_at_gamma0] at hb
    rcases theta_closed_cases stdLadder D_closed dd hb.1 hb.2.1 hb.2.2.2 with e|e
    · rw [e,thetaLim_at_gamma0]
    · exact (bl.not_ge e).elim
  rw [tsBase_mult (.inl rfl) (epsMult₁₉ aE) a1 aI]
  exact tsMult_of_locLen_one (by rwa [baseΩ_one])

private theorem prod_room {x : O} (H : x< infOp 1) : a*x< infOp 1 :=
  (epsMult₁₉ (opow_infOp (.inl rfl))).1 aI H

private theorem log_eq_base : log ω a=a := by
  exact (congrArg (log ω) aE.symm).trans (log_opow one_lt_omega0 a)

theorem gamma_square_ts_base : tsBase 1 (a*a)=[a,a] := by
  have H := tsBase_mul_factor (.inl rfl : IsE1 (1:O)) aP a1 aP.1 aP.2
    (by rw [log_eq_base]) (by rw [aE]; exact prod_room aI)
  rw [aE,gamma_ts_base] at H
  rw [H]
  exact tsJoin_pos (r:=[]) rfl ⟨aE,a1,by
    rw [gamma_arith_mu_exact]; exact Ordinal.le_mul_left _ omega0_pos⟩

theorem gamma_square_omega_ts_base : tsBase 1 (a*(a*ω))=[a,a*ω] := by
  have E : ω^(a+a)=a*a := by rw [opow_add,aE]
  have P : IsAddPrincipal (a*a) :=
    ⟨E ▸ isPrincipal_add_omega0_opow _,(E ▸ opow_pos _ omega0_pos).ne'⟩
  have ωI : (ω:O)< infOp 1 := (omega0_lt_epsilon 0).trans
    (Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le)
  have H := tsBase_mul_factor (.inl rfl : IsE1 (1:O)) P (a1.trans_le
      (Ordinal.le_mul_left _ (zero_lt_one.trans a1))) isPrincipal_add_one one_ne_zero
    (one_dvd _) (by rw [opow_one,mul_assoc]; exact prod_room (prod_room ωI))
  rw [opow_one,mul_assoc,gamma_square_ts_base] at H
  rw [H,tsJoin_neg (r:=[a]) rfl (by simp),tsInsertRev]
  simp [tsCandidate,gamma_arith_mu_exact,not_lt_of_ge (omega0_le_of_opow_self aE)]

private theorem aωI : a*ω< infOp 1 :=
  prod_room ((omega0_lt_epsilon 0).trans (Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le))

theorem gamma_fullNu_principal_landmarks (κ dp : O → O) :
    fullNu [a] a κ dp a=a*a ∧ fullNu [a] a κ dp (a*ω)=a*(a*ω) := by
  have E : ω^(a+1)=a*ω := by rw [opow_add,opow_one,aE]
  have P : IsAddPrincipal (a*ω) :=
    ⟨E ▸ isPrincipal_add_omega0_opow _,(E ▸ opow_pos _ omega0_pos).ne'⟩
  have eq {x : O} (p : IsAddPrincipal x) (x1 : 1<x) (xI : x< infOp 1)
      (T : tsBase 1 (a*x)=[a,x]) : fullNu [a] a κ dp x=a*x := by
    have z := upsilonSeg_eq_zero_iff.2 ((prod_room xI).trans_eq upsilon_one.symm)
    have ext : tsExt (a*x)=tsBase 1 (a*x) := by
      simpa [segPrefix,upsilon_zero] using tsExt_eq_base z (Or.inl rfl)
    rw [fullNu_principal _ _ _ _ p x1]
    exact ((nu_fiber (eval_mul_principal aP p)).1 (ext.trans T)).2.symm
  exact ⟨eq aP a1 aI gamma_square_ts_base,
    eq P (a1.trans_le (Ordinal.le_mul_left _ omega0_pos)) aωI gamma_square_omega_ts_base⟩

theorem gamma_native_wilken_nu_landmarks {R : Rows} (hR : presents (·≤2) false R)
    (κ dp : O → O) : nuVal R a a=fullNu [a] a κ dp a ∧
      nuVal R a (a*ω)=fullNu [a] a κ dp (a*ω) := by
  have aA := RnGammaZero.gamma0_lt_canonicalAnswer
  have K := (native_epsilon_fixed_through_gamma0 hR (α:=a) le_rfl aE).1
  have p := zero_lt_one.trans a1
  have ac : a≤a*ω := Ordinal.le_mul_left _ omega0_pos
  have bc : a+1≤a*ω := by
    have G : a+1≤a*2 := by rw [Ordinal.mul_two]; exact add_le_add_right a1.le _
    exact G.trans ((Ordinal.isNormal_mul_right p).monotone (natCast_lt_omega0 2).le)
  have L := nuVal_power_exact_through_first_cycles hR aA aE ac p (by
    rw [aE,gamma_mu_exact hR]; exact ac)
  have T := nuVal_power_exact_through_first_cycles hR aA aE bc (zero_le.trans_lt (lt_add_one a))
    (by rw [opow_add,opow_one,aE,gamma_mu_exact hR])
  have ar := gamma_fullNu_principal_landmarks κ dp
  rw [aE,K] at L
  rw [opow_add,opow_one,aE,K] at T
  exact ⟨L.trans ar.1.symm,T.trans ar.2.symm⟩

set_option pp.fullNames true in
#print axioms gamma_ts_base
set_option pp.fullNames true in
#print axioms gamma_square_omega_ts_base
set_option pp.fullNames true in
#print axioms gamma_native_wilken_nu_landmarks
end LogicUnity.CrossRepo.DotWilkenBridgeGammaTracking
