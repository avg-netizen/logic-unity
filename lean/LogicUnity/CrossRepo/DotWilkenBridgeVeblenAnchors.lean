import LogicUnity.CrossRepo.DotWilkenBridgeExactP3
import LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality
import LogicUnity.CrossRepo.Wilken2021W22Witness

namespace LogicUnity.CrossRepo.DotWilkenBridgeVeblenAnchors
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCanonicalValueLimit DotWilkenHeight
open HeightThetaGammaZero (gamma0_lt_stdΩ_one theta_std_two_one_Omega1
  theta_std_two_zero_veblen veblenShift_zero veblen_lt_gamma0_of_lt
  isSuccLimit_gamma0_local bigTheta_std_two_two_zero_eq_gamma0
  bigTheta_std_two_two_zero_lt_oneInf lt_veblen_zero_of_lt_gamma0 omega0_lt_gamma0_local)
open DotWilkenBridgeExactP3 DotWilkenBridgeVeblenLower DotWilkenBridgeVeblenCofinality
open DotWilkenBridgeFiniteVeblenUpper (forkBase)
open DotWilkenBridgeLimitVeblenUpper (limitForkBase)
open Wilken2021W22Witness (theta0_argD)

/-- Wilken's arithmetic μ at all positive Veblen zero landmarks
below Γ₀, not just the first two or the first limit. -/
theorem wilken_mu_at_veblen_zero {γ : O} (gp : 0<γ) (gΓ : γ<Γ₀) :
    muBase 1 (veblen γ 0)=(ω:O)^γ := by
  let e := veblen γ 0
  let D := stdΩ 1*γ
  let L := stdLadder
  have Lpos := L.pos 1
  have dsmall : D<stdΩ 1*stdΩ 1 :=
    (Ordinal.isNormal_mul_right Lpos).strictMono (gΓ.trans gamma0_lt_stdΩ_one)
  have sq : bigTheta stdΩ 2 2 1=stdΩ 1*stdΩ 1 := by
    rw [bigTheta_top (Ω:=stdΩ) (n:=2) (k:=2) (j:=1) (by omega)]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    rw [theta_zero (by omega) L,theta_std_two_one_Omega1]
  have d2 : D<thetaSup stdΩ 2 1 :=
    dsmall.trans (sq ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 2)
  have dom : D<thetaLimSup stdΩ 1 :=
    d2.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have eval : thetaLim stdΩ 0 D=e := by
    rw [thetaLim_eq L (by decide) d2,←add_zero D]
    change theta stdΩ 2 0 (stdΩ 1*γ+0)=_
    rw [theta_std_two_zero_veblen _ gΓ _ Lpos,veblenShift_zero]
  have arg : argD stdΩ e = stdΩ 1*γ := by
    rw [←eval]
    have T := theta0_argD L (s:=0) (d:=D)
      (by simpa only [add_zero] using dom) (dvd_mul_right _ _) Lpos
    simpa only [add_zero] using T
  have ep : IsEps e := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp 0)
  have cut : e<oneInf stdΩ :=
    (veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt).trans
      (bigTheta_std_two_two_zero_eq_gamma0 ▸ bigTheta_std_two_two_zero_lt_oneInf)
  let M := baseLadder (.inr ep)
  have low : limPart γ < e :=
    (Ordinal.mul_div_le γ ω).trans_lt (lt_veblen_zero_of_lt_gamma0 gΓ)
  have low' : limPart γ<baseΩ e 0 := by simpa only [baseΩ_zero] using low
  have A : iotaT stdΩ (baseΩ e) (limPart γ)=limPart γ :=
    iotaT_eq L M cut (IT.par low')
  have C := chi_of_lt low'
  unfold muBase
  rw [baseΩ_one]
  unfold muOp
  rw [arg,Ordinal.mul_div_cancel _ Lpos.ne']
  change (ω:O)^(iotaT stdΩ (baseΩ e) (limPart γ)+
    ↑(chi (baseΩ e) (iotaT stdΩ (baseΩ e) (limPart γ)))+γ%ω)=(ω:O)^γ
  rw [A,C,Nat.cast_zero,add_zero,limPart_add_mod]

theorem pure_mu_bridge_at_finite_veblen {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    muVal R (forkBase n)=muBase 1 (forkBase n) := by
  have p : (0:O)<((n+1:ℕ):O) := by exact_mod_cast (Nat.succ_pos n)
  have l : ((n+1:ℕ):O)<Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  exact (native_mu_at_finite_veblen hR n).trans (wilken_mu_at_veblen_zero p l).symm

theorem pure_mu_bridge_at_omega_veblen {R : Rows} (hR : presents (·≤2) false R) :
    muVal R limitForkBase=muBase 1 limitForkBase :=
  (native_mu_at_omega_veblen hR).trans (wilken_mu_at_veblen_zero omega0_pos omega0_lt_gamma0_local).symm

theorem exact_native_g0_value {R : Rows} (hR : presents (·≤2) false R) :
    RnGammaZero.g0Value=((Γ₀:O)*(Γ₀:O))*(ω+1)+Γ₀ := by
  have ep := RnGammaZero.omega0_opow_gamma0
  have p := isSuccLimit_gamma0_local.bot_lt
  have H : (Γ₀:O)<muVal R Γ₀ :=
    self_exceeding_mu_at_every_gamma hR RnGammaZero.gamma0_lt_canonicalAnswer p (veblen_gamma_zero 0)
  have A := (firstNativeHigh_eq_gamma0_iff hR).2 H
  have B := (native_Gamma_wall_and_mu_of_self_exceeding hR H).1
  exact (lhVal_valueIndex RnGammaZero.g0Canon).symm.trans (A.symm ▸ B)

#print axioms wilken_mu_at_veblen_zero
#print axioms pure_mu_bridge_at_finite_veblen
#print axioms pure_mu_bridge_at_omega_veblen
#print axioms exact_native_g0_value
end LogicUnity.CrossRepo.DotWilkenBridgeVeblenAnchors
