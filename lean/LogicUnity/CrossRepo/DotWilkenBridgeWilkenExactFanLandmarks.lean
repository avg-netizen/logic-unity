import LogicUnity.CrossRepo.DotWilkenBridgeBHOArithmeticUpper
import LogicUnity.CrossRepo.DotWilkenBridgeExactRelativeGridFan

namespace LogicUnity.CrossRepo.DotWilkenBridgeWilkenExactFanLandmarks
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open DotWilkenHeight (towerID towerID_lt_W)
open HeightThetaSvo (one_lt_Ω₁ principal_mul_omega_le isSuccLimit_of_principal_of_one_lt)
open HeightRichWilkenMuTowerExact (thetaSup_baseΩ_one_eq_nextEps)
open HeightStopsTerminalCaps (nextEps lt_nextEps nextEps_le_of_lt_eps)
open Wilken2021W22Witness (low_theta_least)
open DotWilkenBridgeBHOArithmeticDonors
open DotWilkenBridgeBHOArithmeticUpper (arg0_below_later_iterate lim_arg_mem)
open DotWilkenBridgeExactRelativeGridFan
noncomputable section
set_option maxHeartbeats 2150000

private theorem c_bound {b : O} (B : IsEps b) : nextEps b<(baseΩ b) 1 := by
  rw [←thetaSup_baseΩ_one_eq_nextEps B]
  exact thetaSup_lt (baseLadder (.inr B)) (by decide : 0<1)

theorem first_relative_theta_low {b : O} (B : IsEps b) :
    ∀ x<nextEps b,thetaLim (baseΩ b) 0 x=b*(ω:O)^x := by
  let M := baseLadder (.inr B)
  have b1 := one_lt_of_eps B
  have bp := b1.pos
  have Norm := (Ordinal.isNormal_mul_right bp).comp (isNormal_opow one_lt_omega0)
  have cK := c_bound B
  have strictly {x y : O} (XY : x<y) (Y : y<nextEps b) :
      thetaLim (baseΩ b) 0 x<thetaLim (baseΩ b) 0 y := by
    have C := Y.trans cK
    have X := XY.trans C
    rw [thetaLim_eq_of_lt_dom M (by decide : 0<1) (by simpa [dom] using X),
      thetaLim_eq_of_lt_dom M (by decide : 0<1) (by simpa [dom] using C)]
    exact theta_lt_theta (by decide : 0<1) XY (theta_lt_of_lt (by decide : 0<1) M C)
      (Hull.lowβ (XY.trans (lt_theta (by decide : 0<1) M C))) (theta_lt_of_lt (by decide : 0<1) M X)
  intro x
  induction x using WellFoundedLT.induction with
  | ind x IH =>
    intro X
    have h1 : b≤b*(ω:O)^x := Ordinal.le_mul_left _ (opow_pos _ omega0_pos)
    have h2 : x<b*(ω:O)^x := by
      rcases lt_trichotomy x b with L|rfl|L
      · exact L.trans_le h1
      · rw [B]
        simpa only [mul_one] using (mul_lt_mul_of_pos_left b1 bp)
      · have V : x<(ω:O)^x := by
          refine lt_of_le_of_ne (Ordinal.right_le_opow _ one_lt_omega0) ?_
          intro e
          exact X.not_ge (nextEps_le_of_lt_eps L e.symm)
        exact V.trans_le ((one_mul _).symm.trans_le (mul_le_mul_left b1.le _))
    have P : IsPrincipal (·+·) (b*(ω:O)^x) := by
      have T : b*(ω:O)^x=(ω:O)^(b+x) := by rw [opow_add,B]
      rw [T]
      exact isPrincipal_add_omega0_opow _
    refine (low_theta_least M 0 (X.trans cK) P (by simpa only [baseΩ_zero] using h1) h2
      (fun y Y=>(IH y Y (Y.trans X)).trans_lt (Norm.strictMono Y))).antisymm ?_
    have PC := thetaLim_principal M 0 x
    rcases Ordinal.zero_or_succ_or_isSuccLimit x with rfl|⟨y,rfl⟩|L
    · rw [opow_zero,mul_one,thetaLim_zero M,baseΩ_zero]
    · rw [Order.succ_eq_add_one,opow_add_one,←mul_assoc]
      exact principal_mul_omega_le PC ((IH y (Order.lt_succ y) ((Order.lt_succ y).trans X)).symm.trans_lt
        (strictly (Order.lt_succ y) X))
    · have Q := Norm.apply_of_isSuccLimit L
      change b*(ω:O)^x=⨆ y : Set.Iio x,b*(ω:O)^y.1 at Q
      rw [Q]
      exact Ordinal.iSup_le fun y=>(IH y.1 y.2 (y.2.trans X)).symm.trans_le (strictly y.2 X).le

theorem relative_iterate_exact {b : O} (B : IsEps b) (n : Nat) :
    relativeStep b (n+1)=rootPower b n := by
  let M := baseLadder (.inr B)
  induction n with
  | zero =>
    rw [relativeStep,bigTheta_top (by decide : ¬0+1<1),Function.iterate_one,
      theta_zero (by decide : 0<1) M,baseΩ_zero]
    rfl
  | succ n IH =>
    change relativeStep b (n+1+1)=_
    have L : relativeStep b (n+1)<(baseΩ b) 1 :=
      (bigTheta_collapse M (by decide : 0<1) (n+1)).1
    rw [show relativeStep b (n+1+1)=theta (baseΩ b) 1 0 (relativeStep b (n+1)) by
      unfold relativeStep
      rw [bigTheta_top (by decide : ¬0+1<1),bigTheta_top (by decide : ¬0+1<1),Function.iterate_succ_apply'],
      ←thetaLim_eq_of_lt_dom M (by decide : 0<1)
        (show relativeStep b (n+1)<dom (baseΩ b) 1 0 by simpa [dom] using L),
      IH,first_relative_theta_low B _ (rootPower_below B n)]
    rfl

private theorem arg_principal_ge {k : Nat} (K : 2≤k) :
    IsPrincipal (·+·) (arg k) ∧ Ω<arg k := by
  have H : arg 1=Ω := by
    rw [arg,bigTheta_top (by decide : ¬1+1<2),Function.iterate_one,theta_zero (by decide : 1<2) stdLadder]
  have L := H.symm.trans_lt (argStrict (show 1<k by omega))
  cases k with
  | zero => omega
  | succ k =>
    exact ⟨by
      rw [show arg (k+1)=theta stdΩ 2 1 (arg k) by unfold arg; rw [bigTheta_top (by decide : ¬1+1<2),
        bigTheta_top (by decide : ¬1+1<2),Function.iterate_succ_apply']]
      exact theta_principal (by decide : 1<2) stdLadder,L⟩

private theorem arg_dvd {k : Nat} (K : 2≤k) : Ω∣arg k := by
  have ⟨P,L⟩ := arg_principal_ge K
  exact principal_dvd_of_le (stdLadder.principal 1) (stdLadder.pos 1).ne' P
    ((stdLadder.pos 1).trans L).ne' L.le

theorem fan_exponent_translation {b : O} (B : IsEps b) (H : b<oneInf stdΩ)
    (n : Nat) :
    ∃ k, IT stdΩ (baseΩ b) k (arg (n+2)/Ω) ((ω:O)^rootPower b n) := by
  let M := baseLadder (.inr B)
  have hi : baseΩ b 0<oneInf stdΩ := by simpa only [baseΩ_zero] using H
  have lo : stdΩ 0≤baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact (one_lt_of_eps B).le
  have B0 : (ω:O)^baseΩ b 0=baseΩ b 0 := by rw [baseΩ_zero]; exact B
  obtain ⟨k,K⟩ := iterates_translate B (n+2)
  obtain ⟨j,u,v,J,U,V⟩ := IT.divideOmega stdLadder M hi lo B0 K (arg_dvd (by omega))
  have U' : arg (n+2)/Ω=u := by rw [U,Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']
  have V' : v=(ω:O)^rootPower b n := by
    rw [baseΩ_zero,show n+2=n+1+1 by omega,relative_iterate_exact B (n+1)] at V
    exact mul_left_cancel₀ (one_lt_of_eps B).pos.ne' V.symm
  exact ⟨j,U'.symm ▸ V' ▸ J⟩

theorem wilken_fan_threshold_first {b : O} (B : IsEps b) (n : Nat)
    (L : b<donor (n+2)) :
    muBase 1 b<(ω:O)^((ω:O)^rootPower b n+1) := by
  let M := baseLadder (.inr B)
  have hW := L.trans ((donor_lt_BHO _).trans (towerID_lt_W 1))
  have hi : baseΩ b 0<oneInf stdΩ := by simpa only [baseΩ_zero] using hW
  have lo : stdΩ 0≤baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact (one_lt_of_eps B).le
  have G := arg0_below_later_iterate B L
  have hD : argD stdΩ b≤arg0 stdΩ b := by
    unfold argD; exact le_self_add.trans_eq (lvl_add_mod0 (Ω:=stdΩ) (arg0 stdΩ b))
  let u := argD stdΩ b/Ω
  let q := arg (n+2)/Ω
  have qE : Ω*q=arg (n+2) := by
    have D := Ordinal.div_add_mod (arg (n+2)) Ω
    rw [Ordinal.mod_eq_zero_of_dvd (arg_dvd (by omega : 2≤n+2)),add_zero] at D
    exact D
  have U : u<q := by
    by_contra! N
    have X : Ω*q≤Ω*u := mul_le_mul_right N _
    have Z : Ω*u≤argD stdΩ b := le_self_add.trans_eq (Ordinal.div_add_mod _ _)
    exact G.not_ge ((qE.symm.trans_le X).trans (Z.trans hD))
  have Lp : limPart u≤u := by obtain ⟨k,K⟩ := exists_lim_nat u; exact le_self_add.trans_eq K.symm
  obtain ⟨j,J⟩ := fan_exponent_translation B hW n
  have T := J.tsub stdLadder M hi
  have U' : TRestr stdΩ (baseΩ b 0) (limPart u) := by simpa only [baseΩ_zero] using lim_arg_mem B hW
  have I : iotaT stdΩ (baseΩ b) (limPart u)<(ω:O)^rootPower b n := by
    rw [←iotaT_eq stdLadder M hi J]
    exact (iotaT_lt_iff stdLadder M hi lo U' T).2 (Lp.trans_lt U)
  have Wε : (ω:O)≤(ω:O)^rootPower b n := by
    calc
      (ω:O)=(ω:O)^(1:O) := (opow_one _).symm
      _ ≤ _ := (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 (rootPower_pos B n))
  have P := isPrincipal_add_omega0_opow (rootPower b n)
  have X := P (P I ((natCast_lt_omega0 (chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart u)))).trans_le Wε))
    ((Ordinal.mod_lt u omega0_pos.ne').trans_le Wε)
  rw [muBase,baseΩ_one,muOp]
  exact (isNormal_opow one_lt_omega0).strictMono (X.trans (lt_add_one _))

private theorem donor_eval (n : Nat) : donor n=thetaLim stdΩ 0 (arg n) := by
  unfold donor arg
  rw [bigTheta_of_lt (by decide : 0+1<2),
    thetaLim_eq stdLadder (by decide : 0+1<2) (lt_thetaSup stdLadder (by decide : 1<2) n)]

private theorem donor_eps_from_two {k : Nat} (K : 2≤k) : IsEps (donor k) := by
  rw [donor_eval]
  have D : arg k<thetaLimSup stdΩ 1 :=
    (lt_thetaSup stdLadder (by decide : 1<2) k).trans_le
      (Ordinal.le_iSup (fun d=>thetaSup stdΩ (d+2) 1) 0)
  exact ((thetaLim_epsilon_iff stdLadder D).2 (arg_principal_ge K).2.le).1

theorem wilken_fan_threshold_at_donor (n : Nat) :
    let b := donor (n+2)
    muBase 1 b=(ω:O)^((ω:O)^rootPower b n+1) := by
  let b := donor (n+2)
  have B := donor_eps_from_two (show 2≤n+2 by omega)
  let M := baseLadder (.inr B)
  have hW := (donor_lt_BHO (n+2)).trans (towerID_lt_W 1)
  have hi : baseΩ b 0<oneInf stdΩ := by simpa only [baseΩ_zero] using hW
  let q := arg (n+2)/Ω
  have D := arg_dvd (show 2≤n+2 by omega)
  have qE : Ω*q=arg (n+2) := by
    have H := Ordinal.div_add_mod (arg (n+2)) Ω
    rw [Ordinal.mod_eq_zero_of_dvd D,add_zero] at H
    exact H
  have ⟨P,G⟩ := arg_principal_ge (show 2≤n+2 by omega)
  have oq : 1<q := (mul_lt_mul_iff_right₀ (stdLadder.pos 1)).1
    ((mul_one Ω).trans_lt (G.trans_eq qE.symm))
  have qP : IsPrincipal (·+·) q := by
    intro x y X Y
    apply (mul_lt_mul_iff_right₀ (stdLadder.pos 1)).1
    rw [mul_add,qE]
    exact P (((isNormal_mul_right (stdLadder.pos 1)).strictMono X).trans_eq qE)
      (((isNormal_mul_right (stdLadder.pos 1)).strictMono Y).trans_eq qE)
  have qL := isSuccLimit_of_principal_of_one_lt qP oq
  have qd : (ω:O)∣q := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' qP oq.pos.ne'
    (omega0_le_of_isSuccLimit qL)
  have md := Ordinal.mod_eq_zero_of_dvd qd
  have lp : limPart q=q := by simpa only [md,add_zero] using limPart_add_mod q
  have Dd : arg (n+2)<thetaLimSup stdΩ 1 :=
    (lt_thetaSup stdLadder (by decide : 1<2) (n+2)).trans_le
      (Ordinal.le_iSup (fun d=>thetaSup stdΩ (d+2) 1) 0)
  have Z : arg0 stdΩ b=arg (n+2) := by
    rw [show b=thetaLim stdΩ 0 (arg (n+2)) from donor_eval _]
    exact arg0_thetaLim stdLadder Dd
  have q0 : argD stdΩ b/Ω=q := by
    have F := lvl_add_mod0 (Ω:=stdΩ) (arg0 stdΩ b)
    change argD stdΩ b+arg0 stdΩ b%Ω=arg0 stdΩ b at F
    rw [Z,Ordinal.mod_eq_zero_of_dvd D,add_zero] at F
    rw [F]
  obtain ⟨k,K⟩ := fan_exponent_translation B hW n
  have I := iotaT_eq stdLadder M hi K
  have cB := c_bound B
  have Ch : ∀ j, chi (baseΩ b) (rootPower b j)=1 := by
    intro j
    induction j with
    | zero =>
      change chi (baseΩ b) b=1
      simpa only [baseΩ_zero] using (chi_Omega0 (Ω:=baseΩ b))
    | succ j IH =>
      have P := rootPower_below B j
      have T := (principal_of_eps (HeightStopsTerminalCaps.nextEps_isEps b)) (lt_nextEps b) P
      have PE : rootPower b (j+1)=(ω:O)^(b+rootPower b j) := by
        change b*(ω:O)^rootPower b j=(ω:O)^(b+rootPower b j)
        rw [opow_add,show (ω:O)^b=b from B]
      rw [PE,chi_opow M (show (ω:O)^baseΩ b 0=baseΩ b 0 by rw [baseΩ_zero]; exact B) (T.trans cB),
        chi_add M _ (rootPower_pos B j).ne',IH]
  have C : chi (baseΩ b) ((ω:O)^rootPower b n)=1 :=
    (chi_opow M (show (ω:O)^baseΩ b 0=baseΩ b 0 by rw [baseΩ_zero]; exact B)
      ((rootPower_below B n).trans cB)).trans (Ch n)
  change muBase 1 b=(ω:O)^((ω:O)^rootPower b n+1)
  rw [muBase,baseΩ_one,muOp,q0,lp]
  change (ω:O)^(iotaT stdΩ (baseΩ b) q+(chi (baseΩ b) (iotaT stdΩ (baseΩ b) q):O)+q%ω)=_
  rw [I,C,md,add_zero,Nat.cast_one]

theorem wilken_first_exact_grid_fan_cut (n : Nat) :
    IsLeast {b | b<oneInf stdΩ ∧ (ω:O)^b=b ∧ (ω:O)^((ω:O)^rootPower b n+1)≤muBase 1 b}
      (donor (n+2)) := by
  refine ⟨⟨(donor_lt_BHO _).trans (towerID_lt_W 1),donor_eps_from_two (by omega),
    (wilken_fan_threshold_at_donor n).ge⟩,?_⟩
  intro b H
  exact not_lt.1 (fun L=>(wilken_fan_threshold_first H.2.1 n L).not_ge H.2.2)

#print axioms relative_iterate_exact
#print axioms wilken_fan_threshold_first
#print axioms wilken_fan_threshold_at_donor
#print axioms wilken_first_exact_grid_fan_cut
end
end LogicUnity.CrossRepo.DotWilkenBridgeWilkenExactFanLandmarks
