import LogicUnity.CrossRepo.DotWilkenHeightGammaStops
import LogicUnity.CrossRepo.HeightTowerLocChains
import LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth

namespace LogicUnity.CrossRepo.DotWilkenHeightWilkenFixed
open Ordinal Set Wilken2021 OriginalProblems.Patterns
open RnKappaRecursion (kappaVal)
open scoped Ordinal Classical
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (kappaPrincipal eval)
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth (paperGlobalPrincipal)

private abbrev O := Ordinal.{0}

theorem wilken_kappa_fixed_of_locLen_one {a : O}
    (ep : IsEps a) (hi : a<oneInf stdΩ) (loc : locLen stdΩ a=1) :
    paperGlobalPrincipal a=a := by
  have lo := one_lt_of_eps ep
  have I : a < infOp 1 := infOp_one.symm ▸ hi
  have sg : upsilonSeg a=(0,0) := upsilonSeg_eq_zero_iff.2 (hi.trans_eq upsilon_one_eq.symm)
  have ts : tsBase 1 a=[a] := by
    rw [tsBase_mult (.inl rfl) (epsMult₁₉ ep) lo I,tsMult]
    have ix : tsIndex 1 a=0 := by
      unfold tsIndex
      rw [baseΩ_one,loc]
      simp [Nat.findGreatest]
    exact dif_neg (by simp [ix])
  have tx : tsExt a=[a] := by
    unfold tsExt
    rw [sg]
    simpa [upsilon_zero,tsBase] using ts
  have ev := (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 a (epsP₁₉ ep)
  change eval (tsExt a)=a at ev
  rw [tx] at ev
  unfold paperGlobalPrincipal
  by_cases U : a∈range upsilon
  · rw [if_pos U]
  · rw [if_neg U,sg]
    change kappaPrincipal a=a
    rw [kappaPrincipal,if_neg U,sg]
    simpa [segPrefix] using ev

/-- The same Wilken-side fixed-point test holds at every finite tower
level. This does not assert the corresponding native minimum above
the calibrated range. -/
theorem wilken_kappa_fixed_each_tower_level (n : ℕ) :
    paperGlobalPrincipal (thetaSup stdΩ (n+1) 0)=thetaSup stdΩ (n+1) 0 := by
  exact wilken_kappa_fixed_of_locLen_one (HeightTowerLocChains.isEps_thetaSup n)
    (HeightTowerLocChains.thetaSup_lt_oneInf n) (HeightTowerLocChains.locLen_thetaSup_eq_one n)

theorem gamma0_wilken_localization_length : locLen stdΩ (Γ₀:O)=1 := by
  have Sarg : stdΩ 1*stdΩ 1<thetaSup stdΩ 2 1 := by
    rw [←HeightThetaGammaZero.theta_std_two_one_Omega1]
    have Big : bigTheta stdΩ 2 2 1=theta stdΩ 2 1 (stdΩ 1) := by
      rw [bigTheta_top (Ω:=stdΩ) (n:=2) (k:=2) (j:=1) (by decide)]
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [theta_zero (by decide) stdLadder]
    rw [←Big]
    exact lt_thetaSup stdLadder (by decide) 2
  have Darg : stdΩ 1*stdΩ 1<thetaLimSup stdΩ 1 :=
    Sarg.trans_le (Ordinal.le_iSup (fun i=>thetaSup stdΩ (i+2) 1) 0)
  have Tg : thetaLim stdΩ 0 (stdΩ 1*stdΩ 1)=Γ₀ :=
    (thetaLim_eq stdLadder (by decide) Sarg).trans HeightThetaGammaZero.theta_std_two_zero_Omega1_sq
  have sqD : stdΩ 1<dom stdΩ 2 1 := by
    simp only [dom,show ¬(1+1<2) by decide,if_false]
    exact stdLadder.lt_succ 1
  have sq : thetaLim stdΩ 1 (stdΩ 1)=stdΩ 1*stdΩ 1 :=
    (thetaLim_eq_of_lt_dom stdLadder (by decide) sqD).trans HeightThetaGammaZero.theta_std_two_one_Omega1
  have Γlt : (Γ₀:O)<oneInf stdΩ :=
    HeightThetaGammaZero.bigTheta_std_two_two_zero_eq_gamma0 ▸ HeightThetaGammaZero.bigTheta_std_two_two_zero_lt_oneInf
  have Γ1 : (1:O)<Γ₀ := one_lt_omega0.trans HeightThetaGammaZero.omega0_lt_gamma0_local
  have ΓΩ : (Γ₀:O)<stdΩ 1 := Γlt.trans (oneInf_lt stdLadder)
  have T0 : IsTheta0 stdΩ (Γ₀:O) :=
    ⟨(TLim_zero_iff_lt_oneInf stdLadder ΓΩ).2 Γlt,principal_of_eps RnGammaZero.omega0_opow_gamma0,
      stdΩ_zero ▸ Γ1.le,ΓΩ⟩
  have Lsub {x : O} (h : Sub stdΩ 0 x (Γ₀:O)) (xp:0<x) (hx:x<stdΩ 1) : x=Γ₀ := by
    rw [←Tg] at h
    rcases Sub.app_cases stdLadder h Darg with eq|⟨_,sb⟩
    · exact eq.trans Tg
    · rw [←sq] at sb
      rcases Sub.app_cases stdLadder sb ((Omega_lt_thetaLimSup stdLadder 1 |> (stdLadder.lt_succ 1).trans)) with eq|⟨_,sb⟩
      · have ll : stdΩ 1≤stdΩ 1*stdΩ 1 := by
          nth_rw 1 [←mul_one (stdΩ 1)]
          exact mul_le_mul_right (Order.one_le_iff_pos.2 (stdLadder.pos 1)) _
        exact False.elim (hx.not_ge (ll.trans_eq (eq.trans sq).symm))
      · have O1 : thetaLim stdΩ 1 0=stdΩ 1 := thetaLim_zero stdLadder 1
        rw [←O1] at sb
        have dp : (0:O)<thetaLimSup stdΩ 2 := (stdLadder.pos 2).trans (Omega_lt_thetaLimSup stdLadder 1)
        rcases Sub.app_cases stdLadder sb dp with eq|⟨_,sb⟩
        · exact False.elim (hx.ne (eq.trans O1))
        · exact False.elim (xp.not_ge (Sub.le_of_lt_Omega stdLadder sb (stdLadder.pos 0)))
  have L0 : loc stdΩ (Γ₀:O) 0<Γ₀ := by rw [loc_zero,stdΩ_zero]; exact Γ1
  have L1 : loc stdΩ (Γ₀:O) 1=Γ₀ := by
    rw [loc_succ_of_lt L0]
    obtain ⟨hs,_,ha,hb⟩ := (locNext_spec stdLadder T0 L0).1
    exact Lsub hs (zero_lt_one.trans_le (stdΩ_zero ▸ ha)) hb
  have le : locLen stdΩ (Γ₀:O)≤1 := Nat.sInf_le L1
  have nz : locLen stdΩ (Γ₀:O)≠0 := by
    intro h
    have T := loc_locLen stdLadder T0
    rw [h] at T
    exact L0.ne T
  omega

theorem native_and_wilken_kappa_agree_at_gamma0 {rows : Rows} (hR : presents (·≤2) false rows) :
    kappaVal rows (Γ₀:O)=paperGlobalPrincipal (Γ₀:O) := by
  have ep := RnGammaZero.omega0_opow_gamma0
  rw [(DotWilkenHeight.native_epsilon_fixed_through_gamma0 hR le_rfl ep).1]
  symm
  apply wilken_kappa_fixed_of_locLen_one ep
    (HeightThetaGammaZero.bigTheta_std_two_two_zero_eq_gamma0 ▸ HeightThetaGammaZero.bigTheta_std_two_two_zero_lt_oneInf)
    gamma0_wilken_localization_length

#print axioms wilken_kappa_fixed_each_tower_level
#print axioms native_and_wilken_kappa_agree_at_gamma0
end LogicUnity.CrossRepo.DotWilkenHeightWilkenFixed
