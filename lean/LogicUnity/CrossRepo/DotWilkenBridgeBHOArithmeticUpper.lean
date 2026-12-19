import LogicUnity.CrossRepo.DotWilkenBridgeBHOArithmeticDonors

namespace LogicUnity.CrossRepo.DotWilkenBridgeBHOArithmeticUpper
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open DotWilkenHeight (towerID towerID_eq_thetaSup towerID_lt_W)
open DotWilkenBridgeEpsilonTowerEnvelope (tower tower_strict)
open DotWilkenBridgeBHOArithmeticDonors
open Wilken2021W22Witness (UpperClosed omega_hi_eps)
noncomputable section
set_option maxHeartbeats 1450000

theorem lim_arg_mem {b : O} (B : IsEps b) (BW : b<oneInf stdΩ) :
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


private theorem arg_lt_sup (n : Nat) : arg n<thetaLimSup stdΩ 1 :=
  (lt_thetaSup stdLadder (by decide : 1<2) n).trans_le
    (Ordinal.le_iSup (fun d=>thetaSup stdΩ (d+2) 1) 0)


private theorem argStep (n : Nat) : arg (n+1)=theta stdΩ 2 1 (arg n) := by
  unfold arg
  rw [bigTheta_top (by decide : ¬1+1<2),bigTheta_top (by decide : ¬1+1<2),
    Function.iterate_succ_apply']


private theorem argDom (n : Nat) : arg n<stdΩ 2 := (bigTheta_collapse stdLadder (by decide : 1<2) n).1


private theorem donorEval (n : Nat) : donor n=thetaLim stdΩ 0 (arg n) := by
  unfold donor arg
  rw [bigTheta_of_lt (by decide : 0+1<2),thetaLim_eq stdLadder (by decide : 0+1<2)
    (lt_thetaSup stdLadder (by decide : 1<2) n)]


private theorem relativeStep_succ (b : O) (n : Nat) :
    relativeStep b (n+1)=theta (baseΩ b) 1 0 (relativeStep b n) := by
  unfold relativeStep
  rw [bigTheta_top (by decide : ¬0+1<1),bigTheta_top (by decide : ¬0+1<1),Function.iterate_succ_apply']


private theorem relativeStep_dom {b : O} (B : IsEps b) (m : Nat) :
    relativeStep b m<(baseΩ b) 1 := (bigTheta_collapse (baseLadder (.inr B)) (by decide : 0<1) m).1


private theorem arg_upper_closed : ∀ n : Nat, UpperClosed stdΩ 0 (arg n) := by
  intro n
  induction n with
  | zero =>
    rw [arg,bigTheta_top (by decide : ¬1+1<2)]
    simp only [Function.iterate_zero,Function.id_def]
    exact .small zero_le
  | succ n IH =>
    rw [argStep,←thetaLim_eq_of_lt_dom stdLadder (by decide : 1<2)
      (show arg n<dom stdΩ 2 1 by simpa [dom] using argDom n)]
    exact UpperClosed.theta (by decide) ((argDom n).trans (Omega_lt_thetaLimSup stdLadder 1)) IH

theorem arg0_below_later_iterate {b : O} (B : IsEps b) {n : Nat} (H : b<donor n) :
    arg0 stdΩ b<arg n := by
  have hW := H.trans ((donor_lt_BHO n).trans (towerID_lt_W 1))
  have hT : IsTheta0 stdΩ b :=
    ⟨(TLim_zero_iff_lt_oneInf stdLadder (hW.trans (oneInf_lt stdLadder))).2 hW,
      principal_of_eps B,stdΩ_zero ▸ (one_lt_of_eps B).le,hW.trans (oneInf_lt stdLadder)⟩
  obtain ⟨A,G,E⟩ := hT.spec stdLadder
  have C := arg_upper_closed n
  have T := C.tlimZero stdLadder
  have S := UpperClosed.star_le stdLadder C (TLim_mono stdLadder T 1 (by decide))
  by_contra! L
  rcases L.lt_or_eq with Lt|Eq
  · have J := thetaLim_lt_of_lt stdLadder (arg_lt_sup n) A Lt
      (S.trans_lt (E.symm ▸ one_lt_of_eps B))
    rw [←donorEval n,E] at J
    exact H.not_gt J
  · rw [donorEval n,Eq,E] at H
    exact H.false

private theorem top_power_upper {B : Nat→O} (L : Ladder B) (x : O) (X : x<B 1) :
    theta B 1 0 x≤(ω:O)^(B 0+x+1) := by
  induction x using WellFoundedLT.induction with
  | ind x IH =>
    let d := B 0+x+1
    let t : O := ω^d
    have N : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
    have X1 : d<B 1 := L.add_one_lt ((L.principal 1) (L.lt_succ 0) X)
    have tB : t<B 1 := (N.strictMono X1).trans_eq (omega_hi_eps L 0)
    have xT : x<t := (Ordinal.right_le_opow _ one_lt_omega0).trans_lt
      (N.strictMono (le_add_self.trans_lt (lt_add_one _)))
    have bT : B 0<t := (Ordinal.right_le_opow _ one_lt_omega0).trans_lt
      (N.strictMono (le_self_add.trans_lt (lt_add_one _)))
    have closed : ∀ z,C B 1 0 x t z → z<B 1 → z<t := by
      intro z C
      induction C with
      | lowΩ H => exact fun _=>H.trans bT
      | lowβ H => exact fun _=>H
      | @add y z _ _ Iy Iz =>
        intro H
        exact (isPrincipal_add_omega0_opow d) (Iy (le_self_add.trans_lt H)) (Iz (le_add_self.trans_lt H))
      | @high j η j0 j1 _ _ _ =>
        exact False.elim (by omega)
      | @self y Y _ _ =>
        intro _
        have lt : B 0+y+1<d := by rw [add_assoc]; exact ((add_le_add_iff_left _).2 (add_one_le_of_lt Y)).trans_lt (lt_add_one _)
        exact (IH y Y (Y.trans X)).trans_lt (N.strictMono lt)
    exact theta_le_of_candidate (by decide) ⟨tB,closed,Hull.lowβ xT⟩

private theorem relative_iterate_below_tower {b : O} (B : IsEps b) (n : Nat) :
    relativeStep b n<tower b (n+1) := by
  let L := baseLadder (.inr B)
  have a1 := one_lt_of_eps B
  have T (n : Nat) : b<tower b (n+1) :=
    (lt_add_one b).trans_le ((tower_strict B).monotone (Nat.zero_le _))
  induction n with
  | zero =>
    rw [relativeStep,bigTheta_top (by decide : ¬0+1<1),Function.iterate_zero,Function.id_def]
    exact a1.pos.trans (T 0)
  | succ n IH =>
    rw [relativeStep_succ]
    let x := relativeStep b n
    have P := top_power_upper L x (relativeStep_dom B n)
    rw [baseΩ_zero] at P
    have Cl : IsPrincipal (·+·) (tower b (n+1)) := isPrincipal_add_omega0_opow _
    have G : b+x+1<tower b (n+1) := Cl (Cl (T n) IH) (a1.trans (T n))
    exact P.trans_lt ((isNormal_opow one_lt_omega0).strictMono G)

theorem arithmetic_uniform_tower_below_BHO {z : O} (Z : z<towerID 1) :
    ∃ n : Nat, ∀ b≤z, IsEps b → muBase 1 b<tower b n := by
  have Z' := Z
  rw [towerID_eq_thetaSup] at Z'
  obtain ⟨k,K⟩ := Ordinal.lt_iSup_iff.1 Z'
  refine ⟨k+2,?_⟩
  intro b bz B
  let L := stdLadder
  let M := baseLadder (.inr B)
  have HB : b<donor k := bz.trans_lt K
  have W : b<oneInf stdΩ := (bz.trans_lt Z).trans (towerID_lt_W 1)
  have hi : baseΩ b 0<oneInf stdΩ := by simpa only [baseΩ_zero] using W
  have lo : stdΩ 0≤baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact (one_lt_of_eps B).le
  let q := argD stdΩ b/Ω
  have q_le : q≤argD stdΩ b :=
    ((one_mul q).symm.trans_le (mul_le_mul_left (one_le_iff_pos.2 (L.pos 1)) _)).trans
      (le_self_add.trans_eq (Ordinal.div_add_mod (argD stdΩ b) Ω))
  have aD : argD stdΩ b≤arg0 stdΩ b := by
    unfold argD
    exact le_self_add.trans_eq (lvl_add_mod0 (Ω:=stdΩ) (arg0 stdΩ b))
  have lp : limPart q≤q := by obtain ⟨j,J⟩ := exists_lim_nat q; exact le_self_add.trans_eq J.symm
  have stop := lp.trans_lt (q_le.trans_lt (aD.trans_lt (arg0_below_later_iterate B HB)))
  obtain ⟨n,N⟩ := iterates_translate B k
  have aT : TRestr stdΩ (baseΩ b 0) (limPart q) := by
    simpa only [baseΩ_zero] using lim_arg_mem B W
  have B' := N.tsub L M hi
  have I : iotaT stdΩ (baseΩ b) (limPart q)<relativeStep b k := by
    rw [←iotaT_eq L M hi N]
    exact (iotaT_lt_iff L M hi lo aT B').2 stop
  let t := tower b (k+1)
  have I' : iotaT stdΩ (baseΩ b) (limPart q)<t := I.trans (relative_iterate_below_tower B k)
  have tp : IsPrincipal (·+·) t := isPrincipal_add_omega0_opow _
  have Ωt : (ω:O)≤t :=
    (omega0_le_of_opow_self B).trans ((lt_add_one b).le.trans ((tower_strict B).monotone (Nat.zero_le _)))
  have chiBound := (natCast_lt_omega0 (chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q)))).trans_le Ωt
  have modBound := (Ordinal.mod_lt q omega0_pos.ne').trans_le Ωt
  rw [muBase,baseΩ_one,muOp]
  exact (isNormal_opow one_lt_omega0).strictMono (tp (tp I' chiBound) modBound)

#print axioms arithmetic_uniform_tower_below_BHO
end
end LogicUnity.CrossRepo.DotWilkenBridgeBHOArithmeticUpper
