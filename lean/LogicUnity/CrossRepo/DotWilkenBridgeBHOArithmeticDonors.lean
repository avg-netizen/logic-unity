import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonTowerEnvelope
import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import LogicUnity.CrossRepo.HeightThetaSvo
import LogicUnity.CrossRepo.Wilken2021W22Witness

namespace LogicUnity.CrossRepo.DotWilkenBridgeBHOArithmeticDonors
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open DotWilkenHeight (towerID towerID_eq_thetaSup towerID_lt_W)
open RnCarlson2016Part1Sec2 (div_rem_unique)
open HeightThetaSvo (omega0_lt_Ω₁ one_lt_Ω₁ bigTheta_std_two_three_one principal_mul_omega_le)
open DotWilkenBridgeEpsilonTowerEnvelope (tower tower_strict)
noncomputable section
set_option maxHeartbeats 1500000

abbrev Ω : O := stdΩ 1
def arg (n : Nat) : O := bigTheta stdΩ 2 n 1
def donor (n : Nat) : O := bigTheta stdΩ 2 n 0

private theorem argDom (n : Nat) : arg n<stdΩ 2 := (bigTheta_collapse stdLadder (by decide : 1<2) n).1

private theorem argStep (n : Nat) : arg (n+1)=theta stdΩ 2 1 (arg n) := by
  unfold arg
  rw [bigTheta_top (by decide : ¬1+1<2),bigTheta_top (by decide : ¬1+1<2),
    Function.iterate_succ_apply']

theorem argStrict : StrictMono arg := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [argStep]
  exact lt_theta (by decide) stdLadder (argDom n)

private theorem donorEval (n : Nat) : donor n=thetaLim stdΩ 0 (arg n) := by
  unfold donor arg
  rw [bigTheta_of_lt (by decide : 0+1<2),thetaLim_eq stdLadder (by decide : 0+1<2)
    (lt_thetaSup stdLadder (by decide : 1<2) n)]

theorem donorStrict : StrictMono donor := by
  intro m n M
  change bigTheta stdΩ 2 m 0<bigTheta stdΩ 2 n 0
  rw [bigTheta_of_lt (by decide : 0+1<2),bigTheta_of_lt (by decide : 0+1<2)]
  have N0 : theta stdΩ 2 0 (arg n)<Ω := by
    rw [show theta stdΩ 2 0 (arg n)=bigTheta stdΩ 2 n 0 from (bigTheta_of_lt (by decide : 0+1<2)).symm]
    exact (bigTheta_collapse stdLadder (by decide : 0<2) n).1
  have M0 : theta stdΩ 2 0 (arg m)<Ω := by
    rw [show theta stdΩ 2 0 (arg m)=bigTheta stdΩ 2 m 0 from (bigTheta_of_lt (by decide : 0+1<2)).symm]
    exact (bigTheta_collapse stdLadder (by decide : 0<2) m).1
  exact theta_lt_theta (by decide : 0<2) (argStrict M) N0
    ((bigTheta_collapse stdLadder (by decide : 1<2) m).2 0 (by decide) _ _) M0

theorem donor_lt_BHO (n : Nat) : donor n<towerID 1 := by
  rw [towerID_eq_thetaSup]
  exact lt_thetaSup stdLadder (by decide : 0<2) n

private theorem arg_lt_sup (n : Nat) : arg n<thetaLimSup stdΩ 1 :=
  (lt_thetaSup stdLadder (by decide : 1<2) n).trans_le
    (Ordinal.le_iSup (fun d=>thetaSup stdΩ (d+2) 1) 0)

theorem donor_eps {n : Nat} (N : 3≤n) : IsEps (donor n) := by
  rw [donorEval]
  refine ((thetaLim_epsilon_iff stdLadder (arg_lt_sup n)).2 ?_).1
  have U : arg 3=Ω^Ω := bigTheta_std_two_three_one
  exact (Ordinal.right_le_opow Ω one_lt_Ω₁).trans_eq U.symm |>.trans (argStrict.monotone N)

private theorem top_power_lower {B : Nat→O} (L : Ladder B) (x : O) (X : x<B 1) :
    (ω:O)^x≤theta B 1 0 x := by
  induction x using WellFoundedLT.induction with
  | ind x IH =>
    have T : theta B 1 0 x<B 1 := theta_lt_of_lt (by decide : 0<1) L X
    have P : IsPrincipal (· + ·) (theta B 1 0 x) := theta_principal (by decide : 0<1) L
    rcases Ordinal.zero_or_succ_or_isSuccLimit x with rfl|⟨y,rfl⟩|lim
    · rw [opow_zero]
      exact (one_le_iff_pos.2 (L.pos 0)).trans (Omega_le_theta (by decide : 0<1) L)
    · rw [Order.succ_eq_add_one] at X T IH ⊢
      have Y : y<y+1 := lt_add_one _
      have yB := Y.trans X
      have G := lt_theta (by decide : 0<1) L X
      have F := theta_lt_theta (by decide : 0<1) Y T (Hull.lowβ (Y.trans G)) (theta_lt_of_lt (by decide : 0<1) L yB)
      rw [opow_add_one]
      exact principal_mul_omega_le P ((IH y Y yB).trans_lt F)
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit lim]
      refine Ordinal.iSup_le fun y=>?_
      have G := lt_theta (by decide : 0<1) L X
      have F := theta_lt_theta (by decide : 0<1) y.2 T (Hull.lowβ (y.2.trans G))
        (theta_lt_of_lt (by decide : 0<1) L (y.2.trans X))
      exact (IH y.1 y.2 (y.2.trans X)).trans F.le

def relativeStep (b : O) (n : Nat) : O := bigTheta (baseΩ b) 1 n 0

private theorem relativeStep_succ (b : O) (n : Nat) :
    relativeStep b (n+1)=theta (baseΩ b) 1 0 (relativeStep b n) := by
  unfold relativeStep
  rw [bigTheta_top (by decide : ¬0+1<1),bigTheta_top (by decide : ¬0+1<1),Function.iterate_succ_apply']

private theorem relativeStep_dom {b : O} (B : IsEps b) (m : Nat) :
    relativeStep b m<(baseΩ b) 1 := (bigTheta_collapse (baseLadder (.inr B)) (by decide : 0<1) m).1

theorem iterates_translate {b : O} (B : IsEps b) :
    ∀ m, ∃ n, IT stdΩ (baseΩ b) n (arg m) (relativeStep b m) := by
  intro m
  induction m with
  | zero =>
    refine ⟨0,?_⟩
    rw [arg,relativeStep,bigTheta_top (by decide : ¬1+1<2),bigTheta_top (by decide : ¬0+1<1)]
    simp only [Function.iterate_zero,Function.id_def]
    exact IT.par (by simpa only [baseΩ_zero] using (one_lt_of_eps B).pos)
  | succ m IH =>
    obtain ⟨n,N⟩ := IH
    refine ⟨n+1,?_⟩
    rw [argStep,relativeStep_succ,
      ←thetaLim_eq_of_lt_dom stdLadder (by decide : 1<2)
        (show arg m<dom stdΩ 2 1 by simpa [dom] using argDom m),
      ←thetaLim_eq_of_lt_dom (baseLadder (.inr B)) (by decide : 0<1)
        (show relativeStep b m<dom (baseΩ b) 1 0 by simpa [dom] using relativeStep_dom B m)]
    exact IT.theta (k:=0) ((argDom m).trans (Omega_lt_thetaLimSup stdLadder 1)) N

theorem relativeStep_ge_tower {b : O} (B : IsEps b) (n : Nat) :
    tower b n≤relativeStep b (n+2) := by
  let L := baseLadder (.inr B)
  have Z : relativeStep b 1=b := by
    rw [relativeStep,bigTheta_top (by decide : ¬0+1<1),Function.iterate_one,theta_zero (by decide : 0<1) L,
      baseΩ_zero]
  have W : b<relativeStep b 2 := by
    change b<relativeStep b (1+1)
    rw [relativeStep_succ,Z]
    exact lt_theta (by decide) L (by simpa only [baseΩ_zero] using L.lt_succ 0)
  induction n with
  | zero => exact add_one_le_of_lt W
  | succ n IH =>
    rw [show n+1+2=n+2+1 by omega,relativeStep_succ]
    change (ω:O)^tower b n≤_
    exact ((isNormal_opow one_lt_omega0).monotone IH).trans
      (top_power_lower L _ (relativeStep_dom B _))

private theorem lim_arg_mem {b : O} (B : IsEps b) (BW : b<oneInf stdΩ) :
    TRestr stdΩ b (limPart (argD stdΩ b/Ω)) := by
  have hT : IsTheta0 stdΩ b :=
    ⟨(TLim_zero_iff_lt_oneInf stdLadder (BW.trans (oneInf_lt stdLadder))).2 BW,
      principal_of_eps B,stdΩ_zero ▸ (one_lt_of_eps B).le,BW.trans (oneInf_lt stdLadder)⟩
  let M := baseLadder (.inr B)
  have hi : baseΩ b 0<oneInf stdΩ := by simpa only [baseΩ_zero] using BW
  have lo : stdΩ 0≤baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact (one_lt_of_eps B).le
  obtain ⟨_,_,u⟩ := IT.total stdLadder M hi lo (argD_mem_TRestr stdLadder hT)
  have B' : (ω:O)^baseΩ b 0=baseΩ b 0 := by rw [baseΩ_zero]; exact B
  obtain ⟨_,q,_,v,hq,_⟩ := IT.divideOmega stdLadder M hi lo B' u (lvl_dvd 0 _)
  have Q : argD stdΩ b/Ω=q := by
    simp only [baseΩ_zero] at hq
    rw [hq,Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']
  obtain ⟨k,hk⟩ := exists_lim_nat q
  have tr : TRestr stdΩ (baseΩ b 0) (limPart q+(k:O)) := by rw [←hk]; exact v.tsub stdLadder M hi
  have ss : ∀ e,Summand e (limPart q) → Summand e (limPart q+(k:O)) :=
    fun e he=>summand_add_left he ((natCast_lt_omega0 k).trans_le (by
      simpa only [opow_one] using
        opow_le_opow_right (a:=ω) omega0_pos (show 1≤e+1 from le_add_self)))
  have F : TRestr stdΩ (baseΩ b 0) (limPart q) :=
    ⟨TLim_of_summands_subset stdLadder tr.1 ss,
      (starLim_le_of_summands stdLadder (TLim_mono stdLadder tr.1 1 (by decide)) ss).trans_lt tr.2⟩
  simpa only [baseΩ_zero,Q] using F

private theorem big_arg_absorbs {m : Nat} (M : 3≤m) : Ω*arg m=arg m := by
  have H : Ω^Ω≤arg m := bigTheta_std_two_three_one.symm.trans_le (argStrict.monotone M)
  have P : IsPrincipal (· + ·) (arg m) := by
    cases m with
    | zero => omega
    | succ n => rw [argStep]; exact theta_principal (by decide) stdLadder
  have Q : IsPrincipal (· + ·) (Ω^Ω) := by
    rw [←bigTheta_std_two_three_one,show bigTheta stdΩ 2 3 1=arg 3 from rfl,show 3=2+1 by decide,argStep]
    exact theta_principal (by decide) stdLadder
  obtain ⟨j,J⟩ := principal_dvd_of_le Q (opow_pos _ (stdLadder.pos 1)).ne' P
    ((opow_pos _ (stdLadder.pos 1)).trans_le H).ne' H
  have abs : Ω*Ω^Ω=Ω^Ω := by
    have X : (1:O)+Ω=Ω := (stdLadder.principal 1).add_eq_right one_lt_Ω₁
    calc
      Ω*Ω^Ω=Ω^(1:O)*Ω^Ω := congrArg (·*Ω^Ω) (opow_one Ω).symm
      _=Ω^((1:O)+Ω) := (opow_add Ω _ _).symm
      _=Ω^Ω := congrArg (Ω^·) X
  rw [J,←mul_assoc,abs]

theorem donor_carries_tower {m n : Nat} (M : 3≤m) (N : 3≤n)
    (Q : Ω*(arg m+ω)<arg n) :
    relativeStep (donor n) m≤muBase 1 (donor n) := by
  let b := donor n
  have B := donor_eps N
  let L := stdLadder
  let T := baseLadder (.inr B)
  have W := (donor_lt_BHO n).trans (towerID_lt_W 1)
  have hi : baseΩ b 0<oneInf stdΩ := by simpa only [baseΩ_zero] using W
  have lo : stdΩ 0≤baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact (one_lt_of_eps B).le
  have D : arg0 stdΩ b=arg n := by
    rw [show b=thetaLim stdΩ 0 (arg n) from donorEval n]
    exact arg0_thetaLim L (arg_lt_sup n)
  let q := argD stdΩ b/Ω
  have QE : arg n/Ω=q := by
    obtain ⟨u,U⟩ := (lvl_dvd (Ω:=stdΩ) 0 (arg0 stdΩ b))
    change argD stdΩ b=Ω*u at U
    have J := lvl_add_mod0 (Ω:=stdΩ) (arg0 stdΩ b)
    change argD stdΩ b+arg0 stdΩ b%Ω=arg0 stdΩ b at J
    rw [U,D] at J
    have I := (div_rem_unique (Ordinal.mod_lt (arg n) (L.pos 1).ne') J.symm).1
    change arg n/Ω=argD stdΩ b/Ω
    rw [U,Ordinal.mul_div_cancel _ (L.pos 1).ne']
    exact I.symm
  have hq : arg m+ω≤q := by
    by_contra! Z
    have P := (Ordinal.lt_mul_iff_div_lt (L.pos 1).ne').2 (QE.trans_lt Z)
    exact Q.not_ge P.le
  have hlim : arg m≤limPart q := by
    obtain ⟨k,K⟩ := exists_lim_nat q
    by_contra! C
    have J : q<limPart q+ω := K.trans_lt ((add_lt_add_iff_left _).2 (natCast_lt_omega0 k))
    exact (J.trans_le (add_le_add C.le le_rfl)).not_ge hq
  obtain ⟨size,I⟩ := iterates_translate B m
  have t1 := I.tsub L T hi
  have t2 : TRestr stdΩ (baseΩ b 0) (limPart q) := by
    simpa only [baseΩ_zero] using lim_arg_mem B W
  have J : relativeStep b m ≤ iotaT stdΩ (baseΩ b) (limPart q) := by
    rw [←iotaT_eq L T hi I]
    exact le_of_not_gt (fun lt=>hlim.not_gt ((iotaT_lt_iff L T hi lo t2 t1).1 lt))
  unfold muBase
  rw [baseΩ_one,muOp]
  change relativeStep b m≤(ω:O)^(iotaT stdΩ (baseΩ b) (limPart q)+
    (chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q)):O)+q%ω)
  exact J.trans (le_self_add.trans (le_self_add.trans (Ordinal.right_le_opow _ one_lt_omega0)))

theorem arithmetic_tower_eventually_above (n : Nat) {z : O} (Z : z<towerID 1) :
    ∃ k₀ : Nat, 3≤k₀ ∧ ∀ k≥k₀, z<donor k ∧ donor k<towerID 1 ∧ IsEps (donor k) ∧
      tower (donor k) n<muBase 1 (donor k) := by
  let m := n+3
  have m3 : 3≤m := by dsimp [m]; omega
  have H : Ω^Ω≤arg m := bigTheta_std_two_three_one.symm.trans_le (argStrict.monotone m3)
  have om : Ω*ω<arg m := by
    have R : Ω*(ω:O)<Ω*Ω := mul_lt_mul_of_pos_left omega0_lt_Ω₁ (stdLadder.pos 1)
    have V : Ω*Ω=Ω^(2:O) := by rw [show (2:O)=1+1 by norm_num,opow_add,opow_one]
    exact (R.trans_eq V).trans (((isNormal_opow one_lt_Ω₁).strictMono
      ((natCast_lt_omega0 2).trans omega0_lt_Ω₁)).trans_le H)
  have U : Ω*(arg m+ω)<arg (m+1) := by
    rw [mul_add,big_arg_absorbs m3]
    have P : IsPrincipal (· + ·) (arg (m+1)) := by
      rw [argStep]
      exact theta_principal (by decide : 1<2) stdLadder
    exact P (argStrict (Nat.lt_succ_self m)) (om.trans (argStrict (Nat.lt_succ_self m)))
  rw [towerID_eq_thetaSup] at Z
  obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.1 Z
  let k₀ := max (m+1) (max j 3)
  have K3 : 3≤k₀ := (le_max_right j 3).trans (le_max_right _ _)
  refine ⟨k₀,K3,?_⟩
  intro k Hk
  have K3' := K3.trans Hk
  have P := U.trans_le (argStrict.monotone ((le_max_left _ _ : m+1≤k₀).trans Hk))
  have A := donor_carries_tower m3 K3' P
  have Ep := donor_eps K3'
  have T := relativeStep_ge_tower Ep (n+1)
  have Cb : tower (donor k) n<muBase 1 (donor k) :=
    ((tower_strict Ep) (Nat.lt_succ_self n)).trans_le (T.trans A)
  exact ⟨J.trans_le (donorStrict.monotone (((le_max_left j 3).trans (le_max_right _ _ : max j 3≤k₀)).trans Hk)),
    donor_lt_BHO _,Ep,Cb⟩

theorem arithmetic_cofinal_tower_donors (n : Nat) {z : O} (Z : z<towerID 1) :
    ∃ k : Nat, 3≤k ∧ z<donor k ∧ donor k<towerID 1 ∧ IsEps (donor k) ∧
      tower (donor k) n<muBase 1 (donor k) := by
  obtain ⟨k,K,W⟩ := arithmetic_tower_eventually_above n Z
  exact ⟨k,K,W k le_rfl⟩

#print axioms iterates_translate
#print axioms relativeStep_ge_tower
#print axioms arithmetic_tower_eventually_above
#print axioms arithmetic_cofinal_tower_donors

end
end LogicUnity.CrossRepo.DotWilkenBridgeBHOArithmeticDonors
