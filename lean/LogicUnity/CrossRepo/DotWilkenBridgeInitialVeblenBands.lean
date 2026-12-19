import LogicUnity.CrossRepo.DotWilkenBridgeVeblenAnchors
import LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality
import LogicUnity.CrossRepo.Wilken2021W22Witness

namespace LogicUnity.CrossRepo.DotWilkenBridgeInitialVeblenBands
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
open HeightThetaGammaZero (isVeblenFixAddNat veblenShift gamma0_lt_stdΩ_one)
open RnGammaZero (gamma0_lt_canonicalAnswer)
open DotWilkenBridgeFiniteVeblenUpper (native_mu_lt_power_below_forkBase)
open DotAnswerCoreWall (A)
open RnCanonicalValueLimit
open Wilken2021W22Witness (theta0_argD)

/-- Every point in the initial interval of a positive Veblen
band has the same Wilken arithmetic μ. -/
theorem wilken_mu_initial_veblen_band {γ t : O} (gp : 0<γ) (gΓ : γ<Γ₀)
    (gS : veblen (γ+1) 0<Γ₀) (th : t<veblen (γ+1) 0) :
    muBase 1 (veblen γ t)=(ω:O)^γ := by
  let e := veblen γ t
  let D := stdΩ 1*γ
  let L := stdLadder
  have Lpos := L.pos 1
  have sq : bigTheta stdΩ 2 2 1=stdΩ 1*stdΩ 1 := by
    rw [bigTheta_top (Ω:=stdΩ) (n:=2) (k:=2) (j:=1) (by omega)]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    rw [theta_zero (by omega) L,theta_std_two_one_Omega1]
  have tb : t<stdΩ 1 := (th.trans gS).trans gamma0_lt_stdΩ_one
  have Dsmall : D+t<stdΩ 1*stdΩ 1 := by
    exact (add_lt_add_iff_left D).2 tb |>.trans_le (by
      rw [←mul_add_one]
      exact mul_le_mul_right (Order.add_one_le_of_lt (gΓ.trans gamma0_lt_stdΩ_one)) _)
  have d2 : D+t<thetaSup stdΩ 2 1 :=
    Dsmall.trans (sq ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 2)
  have dom : D+t<thetaLimSup stdΩ 1 :=
    d2.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have hno : ¬ isVeblenFixAddNat γ t := by
    rintro ⟨ξ,hfix,k,hk⟩
    have hge : veblen (γ+1) 0≤ξ := by
      by_contra h
      rcases RnGammaZero.veblen_succ_split γ 0 ξ (lt_of_not_ge h) with ⟨n,hn⟩|⟨ν,hν,_⟩
      · have I : ∀ m : ℕ,(veblen γ)^[m] 0≤ξ := by
          intro m
          induction m with
          | zero => exact bot_le
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            exact (veblen_le_veblen_iff_right.2 ih).trans_eq hfix
        exact (I n).not_gt hn
      · exact (not_lt_of_ge (bot_le : (0:O)≤ν) hν).elim
    exact (hge.trans (hk ▸ le_self_add)).not_gt th
  have shift : veblenShift γ t=t := by simp [veblenShift,hno]
  have eval : thetaLim stdΩ 0 (D+t)=e := by
    rw [thetaLim_eq L (by decide) d2]
    change theta stdΩ 2 0 (stdΩ 1*γ+t)=_
    rw [theta_std_two_zero_veblen _ gΓ _ tb,shift]
  have arg : argD stdΩ e = stdΩ 1*γ := by
    rw [←eval]
    exact theta0_argD L dom (dvd_mul_right _ _) tb
  have ep : IsEps e := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp t)
  have cut : e<oneInf stdΩ :=
    (veblen_lt_gamma0_of_lt gΓ (th.trans gS)).trans
      (bigTheta_std_two_two_zero_eq_gamma0 ▸ bigTheta_std_two_two_zero_lt_oneInf)
  let M := baseLadder (.inr ep)
  have low : limPart γ < e :=
    (Ordinal.mul_div_le γ ω).trans_lt ((lt_veblen_zero_of_lt_gamma0 gΓ).trans_le
      (veblen_le_veblen_iff_right.2 zero_le))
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

/-- The bridge is exact on the entire first interval of each
positive finite Veblen band, not only at its left endpoint. -/
theorem pure_mu_bridge_initial_finite_veblen_bands {R : Rows}
    (hR : presents (·≤2) false R) (n : ℕ) {t : O}
    (h : veblen ((n+1:ℕ):O) t<forkBase (n+1)) :
    muVal R (veblen ((n+1:ℕ):O) t)=muBase 1 (veblen ((n+1:ℕ):O) t) := by
  let g : O := (n+1:ℕ)
  let α := veblen g t
  have gp : 0<g := by dsimp [g]; exact_mod_cast (Nat.succ_pos n)
  have gΓ : g<Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have S : veblen (g+1) 0=forkBase (n+1) := by simp [g,forkBase,Nat.cast_succ]
  have gS : veblen (g+1) 0<Γ₀ := veblen_lt_gamma0_of_lt
    ((natCast_lt_omega0 (n+2)).trans omega0_lt_gamma0_local) isSuccLimit_gamma0_local.bot_lt
  have th : t<veblen (g+1) 0 := (right_le_veblen g t).trans_lt (h.trans_eq S.symm)
  have lo := native_mu_ge_veblen_below_A hR g gp t
    ((h.trans_eq S.symm).trans (gS.trans gamma0_lt_canonicalAnswer))
  have ep : (ω:O)^α=α := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp t)
  have hi : muVal R α<(ω:O)^(g+1) := by
    simpa only [g,Nat.cast_succ] using native_mu_lt_power_below_forkBase hR ep (n+1) h
  obtain ⟨η,_,E⟩ := muVal_exists_opow hR
    ((h.trans_eq S.symm).trans (gS.trans gamma0_lt_canonicalAnswer)) ep
  have eq : η=g := (Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1
    (E ▸ hi))).antisymm ((opow_le_opow_iff_right one_lt_omega0).1 (E ▸ lo))
  exact (E.trans (congrArg (fun x : O=>ω^x) eq)).trans
    (wilken_mu_initial_veblen_band gp gΓ gS th).symm

set_option pp.fullNames true in
#print axioms wilken_mu_initial_veblen_band
set_option pp.fullNames true in
#print axioms pure_mu_bridge_initial_finite_veblen_bands
end LogicUnity.CrossRepo.DotWilkenBridgeInitialVeblenBands
