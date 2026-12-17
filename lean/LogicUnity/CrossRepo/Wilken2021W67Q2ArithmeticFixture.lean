import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
import LogicUnity.CrossRepo.Wilken2021W37FullLocalNu
import LogicUnity.CrossRepo.RnKappaRecursion

namespace LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W22Witness
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu fullNu_principal)
noncomputable section

private abbrev O := Ordinal.{0}
abbrev bigArg : O := stdΩ 1+stdΩ 1
abbrev D : O := thetaLim stdΩ 0 bigArg
abbrev w2 : O := ω^(2:O)

private theorem arg_one : TLim stdΩ 1 (stdΩ 1) := by
  rw [← thetaLim_zero stdLadder 1]
  exact .high le_rfl (stdLadder.pos 3) (.lowΩ (stdLadder.pos 1))

theorem bigArg_term : TLim stdΩ 1 bigArg := .add arg_one arg_one

private theorem bigArg_term_zero : TLim stdΩ 0 bigArg := by
  have T : TLim stdΩ 0 (stdΩ 1) := by
    rw [← thetaLim_zero stdLadder 1]
    exact .high (by decide) (stdLadder.pos 3) (.lowΩ (stdLadder.pos 0))
  exact .add T T

theorem bigArg_dom : bigArg< thetaLimSup stdΩ 1 :=
  (dom0_iff stdLadder).2 ⟨bigArg_term,
    stdLadder.principal 2 (stdLadder.lt_succ 1) (stdLadder.lt_succ 1)⟩

theorem D_eps : IsEps D := ((thetaLim_epsilon_iff stdLadder bigArg_dom).2 le_self_add).1
theorem D_inside : D< infOp 1 := by
  rw [infOp_one]
  exact (theta0_data stdLadder bigArg_dom bigArg_term_zero).2

theorem D_one : (1:O)< D := one_lt_of_eps D_eps
private theorem A1 : IsE1 (1:O) := .inl rfl
private abbrev DL := baseLadder (.inr D_eps)

theorem arg_data : argD stdΩ D=bigArg ∧ argE stdΩ D=0 := by
  have h : stdΩ 1∣bigArg := dvd_add' (dvd_refl _) (dvd_refl _)
  change lvl stdΩ 0 (arg0 stdΩ D)=_ ∧ arg0 stdΩ D % stdΩ 1=_
  rw [arg0_thetaLim stdLadder bigArg_dom]
  simpa using lvl_split0 stdLadder h (stdLadder.pos 1)

theorem mu_D : muBase 1 D=w2 := by
  have h : argD stdΩ D=stdΩ 1*(0+(2:ℕ)) := by
    rw [arg_data.1]
    simp [bigArg,show (2:O)=1+1 by norm_num,mul_add]
  have I : D< oneInf stdΩ := infOp_one ▸ D_inside
  have z : iotaT stdΩ (baseΩ D) 0=0 := iotaT_eq stdLadder DL I (IT.zero DL)
  rw [muBase,baseΩ_one,muOp_eq stdLadder (dvd_zero ω) h,z,chi_of_lt (DL.pos 0)]
  simp [w2]

theorem rho_D : rhoOp (baseΩ D) w2 = D+D := by
  have h : logend w2=0+↑(2:ℕ) := by simpa [w2] using mu_log_pow (2:O)
  rw [rhoOp_eq (dvd_zero ω) h,chi_of_lt (DL.pos 0)]
  simp [baseΩ_zero,show (2:O)=1+1 by norm_num,mul_add]

theorem lambda_D : lambdaOp stdΩ (baseΩ D) D=D+D := by
  have H := (theta0_data stdLadder bigArg_dom bigArg_term_zero).1
  have nz : argD stdΩ D≠0 := by
    rw [arg_data.1]
    exact ((stdLadder.pos 1).trans_le le_self_add).ne'
  have z : zetaDeg stdΩ D=0 := zetaDeg_eq_zero_iff.2 (.inr (.inl arg_data.2))
  rw [(lemma_3_14a stdLadder DL (baseΩ_zero D) H nz).2,z,add_zero]
  have mm : muOp stdΩ (baseΩ D) D=w2 := by simpa only [muBase,baseΩ_one] using mu_D
  rw [mm,rho_D]

theorem iota_two_omegas : iotaT stdΩ (baseΩ D) bigArg=D+D := by
  have I : D< oneInf stdΩ := infOp_one ▸ D_inside
  have h := IT_Omega_shift stdLadder DL 0
  rw [baseΩ_zero] at h
  have P := stdLadder.principal 1
  have lo : (baseΩ D) 0 ≤ bigArg := by
    rw [baseΩ_zero]
    exact (thetaLim_lt stdLadder bigArg_dom).le.trans le_self_add
  exact iotaT_eq stdLadder DL I
    (IT.add lo P (stdLadder.pos 1).ne' (dvd_refl _) (stdLadder.pos 1).ne' h h (dvd_refl _))

private theorem D_ts_base : tsBase 1 D=[D] := by
  have H := (theta0_data stdLadder bigArg_dom bigArg_term_zero).1
  have closed := UpperClosed.sum (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide))
    (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide))
  have gt : stdΩ 0< D := D_one
  have len : locLen stdΩ D=1 := by
    apply locLen_one_of_next stdLadder H gt
    apply locNext_max stdLadder H gt H.self_mem gt
    intro b hb bl
    rcases theta_closed_cases stdLadder closed bigArg_dom hb.1 hb.2.1 hb.2.2.2 with e|e
    · exact e ▸ le_rfl
    · exact (bl.not_ge e).elim
  rw [tsBase_mult A1 (epsMult₁₉ D_eps) D_one D_inside]
  exact tsMult_of_locLen_one (by rwa [baseΩ_one])

private theorem pow_room (n : O) (hn : n< infOp 1) : D*ω^n< infOp 1 := by
  have p : IsEps (infOp (1:O)) := opow_infOp A1
  have mp : IsPrincipal (·*·) (infOp (1:O)) := (epsMult₁₉ p).1
  exact mp D_inside ((opow_lt_opow_iff_right one_lt_omega0).2 hn |>.trans_eq p)

theorem D_omega2_tsExt : tsExt (D*w2)=[D,w2] := by
  have oneI : (1:O)< infOp 1 := lt_infOp A1
  have twoI : (2:O)< infOp 1 :=
    (natCast_lt_omega0 2).trans (omega0_lt_epsilon 0 |>.trans (LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le))
  have p : IsAddPrincipal D := epsP₁₉ D_eps
  have u1 : D*ω< infOp 1 := by simpa [opow_one] using pow_room 1 oneI
  have u2 := pow_room 2 twoI
  have eq : D*ω*ω=D*w2 := by
    rw [mul_assoc,w2,show (2:O)=1+1 by norm_num,opow_add,opow_one]
  have p' : IsAddPrincipal (D*ω) := by
    have e : ω^(D+1)=D*ω := by rw [opow_add,show ω^D=D from D_eps,opow_one]
    exact ⟨e ▸ isPrincipal_add_omega0_opow _,(e ▸ opow_pos _ omega0_pos).ne'⟩
  have a := tsBase_mul_factor A1 p D_one isPrincipal_add_one one_ne_zero
    (one_dvd (log ω D)) (by simpa [opow_one] using u1)
  have b := tsBase_mul_factor A1 p' (D_one.trans_le (Ordinal.le_mul_left _ omega0_pos))
    isPrincipal_add_one one_ne_zero (one_dvd (log ω (D*ω)))
      (by simpa [opow_one,eq] using u2)
  have J1 : tsJoin 1 (ω:O) [D]=[D,ω] :=
    tsJoin_pos (r := []) rfl ⟨D_eps,D_one,by
      rw [mu_D,w2]
      calc (ω:O)=ω^(1:O) := (opow_one ω).symm
        _ ≤ ω^(2:O) := (opow_le_opow_iff_right one_lt_omega0).2 (by norm_num)⟩
  have J2 : tsJoin 1 (ω:O) [D,ω]=[D,w2] := by
    have ne : ¬ IsEps (ω:O) := by
      intro h
      exact (one_lt_omega0.not_ge ((opow_le_opow_iff_right one_lt_omega0).1 (by rw [h,opow_one])))
    have M : ω*ω=w2 := by rw [w2,show (2:O)=1+1 by norm_num,opow_add,opow_one]
    rw [tsJoin_neg (r := [D]) rfl (fun a => ne a.1)]
    simp [tsInsertRev,tsCandidate,M,mu_D]
  have s := upsilonSeg_eq_zero_iff.2 ((pow_room 2 twoI).trans_eq upsilon_one.symm)
  have ext : tsExt (D*w2)=tsBase 1 (D*w2) := by
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base s (Or.inl rfl)
  rw [ext,← eq,show tsBase 1 (D*ω*ω)=tsJoin 1 ω (tsBase 1 (D*ω)) from by simpa [opow_one] using b,
    show tsBase 1 (D*ω)=tsJoin 1 ω (tsBase 1 D) from by simpa [opow_one] using a,D_ts_base,J1,J2]

theorem D_omega2_nu (κ dp : O → O) : fullNu [D] D κ dp w2 = D*w2 := by
  have p2 : IsAddPrincipal w2 := ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
  have lw : (1:O)< w2 := by
    change 1<ω^(2:O)
    rw [← opow_zero ω]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (by norm_num)
  have P : IsAddPrincipal (D*w2) := by
    have e : ω^(D+2)=D*w2 := by rw [opow_add,show ω^D=D from D_eps,w2]
    exact ⟨e ▸ isPrincipal_add_omega0_opow _,(e ▸ opow_pos _ omega0_pos).ne'⟩
  rw [fullNu_principal _ _ _ _ p2 lw]
  exact ((nu_fiber P).1 D_omega2_tsExt).2.symm

theorem omega2_below_D : w2< D := by
  rw [w2,← show ω^D=D from D_eps]
  exact (opow_lt_opow_iff_right one_lt_omega0).2
    ((show (2:O)<ω from by simpa using natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self D_eps))

theorem chi_rho_at_mu :
    chiExt (baseΩ D) (muBase 1 D)=0 ∧
      rhoExt (baseΩ D) (muBase 1 D)=D+D := by
  have a : w2 < oneInf (baseΩ D) := omega2_below_D.trans (lt_infOp (.inr D_eps))
  have b : w2 < baseΩ D 0 := by rw [baseΩ_zero]; exact omega2_below_D
  rw [mu_D,chiExt_of_ne a.ne,rhoExt_of_ne a.ne,chi_of_lt b,rho_D]
  exact ⟨rfl,rfl⟩

end
end LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture

open LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture
#print axioms bigArg_dom
#print axioms D_inside
#print axioms arg_data
#print axioms mu_D
#print axioms rho_D
#print axioms lambda_D
#print axioms iota_two_omegas
#print axioms D_omega2_tsExt
#print axioms D_omega2_nu
#print axioms omega2_below_D
#print axioms chi_rho_at_mu
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.r1calc_endpoint_omegaSq

