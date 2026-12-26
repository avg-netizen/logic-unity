-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightGammaMu; 43 of 57 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.HeightThetaGammaZero
import LogicUnity.CrossRepo.Wilken2021BaseAdd
import LogicUnity.CrossRepo.Wilken2021MuNormal

/-! # DotWilkenHeightGammaMu

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeightGammaMu:
`gamma0_wilken_mu`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeightGammaMu

open Ordinal Wilken2021 HeightThetaGammaZero

open scoped Ordinal

private abbrev O := Ordinal.{0}

theorem gamma0_wilken_argD : argD stdΩ (Γ₀:O)=stdΩ 1*stdΩ 1 := by
  have big : bigTheta stdΩ 2 2 1=stdΩ 1*stdΩ 1 := by
    rw [bigTheta_top (Ω := stdΩ) (n:=2) (k:=2) (j:=1) (by omega)]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    rw [theta_zero (by omega) stdLadder,theta_std_two_one_Omega1]
  have S : stdΩ 1*stdΩ 1<thetaSup stdΩ 2 1 := by
    rw [←big]
    exact lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 2
  have LS : stdΩ 1*stdΩ 1<thetaLimSup stdΩ 1 :=
    S.trans_le (Ordinal.le_iSup (fun i=>thetaSup stdΩ (i+2) 1) 0)
  have eq : thetaLim stdΩ 0 (stdΩ 1*stdΩ 1)=Γ₀ :=
    (thetaLim_eq stdLadder (by decide) S).trans theta_std_two_zero_Omega1_sq
  unfold argD
  rw [←eq,arg0_thetaLim stdLadder LS,lvl,Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']

theorem gamma0_wilken_iota_one :
    iotaT stdΩ (baseΩ (Γ₀:O)) (stdΩ 1)=Γ₀ := by
  have eg : IsE1 (Γ₀:O) := .inr RnGammaZero.omega0_opow_gamma0
  have L := baseLadder eg
  have pos : (0:O)<thetaLimSup stdΩ 2 :=
    (stdLadder.pos 2).trans (Omega_lt_thetaLimSup stdLadder 1)
  have T : IT stdΩ (baseΩ (Γ₀:O)) 1 (thetaLim stdΩ 1 0)
      (thetaLim (baseΩ (Γ₀:O)) 0 0) := IT.theta pos (.par (L.pos 0))
  have go := bigTheta_std_two_two_zero_eq_gamma0
  have hi : baseΩ (Γ₀:O) 0<oneInf stdΩ :=
    (baseΩ_zero _).trans_lt (go ▸ bigTheta_std_two_two_zero_lt_oneInf)
  have e := iotaT_eq stdLadder L hi T
  rw [thetaLim_zero stdLadder,thetaLim_zero L,baseΩ_zero] at e
  exact e

/-- Wilken §3.1's printed μΓ₀=Γ₀·ω, directly from the checked
arithmetical operator. This is distinct from native muVal. -/
theorem gamma0_wilken_mu :
    muOp stdΩ (baseΩ (Γ₀:O)) (Γ₀:O)=(Γ₀:O)*ω := by
  have dvd1 : (ω:O) ∣ stdΩ 1 := by
    exact principal_dvd_of_le isPrincipal_add_omega0 Ordinal.omega0_pos.ne'
      (stdLadder.principal 1) (stdLadder.pos 1).ne' (omega0_lt_Omega_succ stdLadder).le
  have hD : argD stdΩ (Γ₀:O)=stdΩ 1*(stdΩ 1+(0:ℕ)) := by
    rw [Nat.cast_zero,add_zero,gamma0_wilken_argD]
  have muE := muOp_eq (A:=baseΩ (Γ₀:O)) stdLadder dvd1 hD
  have chiG : chi (baseΩ (Γ₀:O)) (Γ₀:O)=1 := by
    simpa only [baseΩ_zero] using (chi_Omega0 (Ω:=baseΩ (Γ₀:O)))
  rw [muE,gamma0_wilken_iota_one,chiG,Nat.cast_one,Nat.cast_zero,add_zero,Ordinal.opow_add_one,
    RnGammaZero.omega0_opow_gamma0]

end LogicUnity.CrossRepo.DotWilkenHeightGammaMu
