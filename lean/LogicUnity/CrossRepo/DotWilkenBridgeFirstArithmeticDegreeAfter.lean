import LogicUnity.CrossRepo.DotWilkenBridgeArithmeticDegreeClosure

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstArithmeticDegreeAfter
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight (towerID towerID_lt_W nativeChainIndex)
open WilkenBridgeFullBelowBHO
open DotWilkenBridgeArithmeticDegreeClosure
open DotWilkenBridgePolyPhase (phase)
open private lt_thetaLim_add sub_le_self_of_lt_Omega1 TRestr_add from
  LogicUnity.CrossRepo.WilkenBridgeFullBelowBHO

noncomputable section
set_option maxHeartbeats 2400000

def degreeArg (n : Nat) (z : O) : O := card1*(card1*(n:O))+z
def degreeTheta (n : Nat) (z : O) : O := thetaLim stdΩ 0 (degreeArg n z)

private theorem arithmetic_cycle_coeff_large {a : O}
    (E : IsEps a) (W : a<oneInf stdΩ) (H : a^ω≤muBase 1 a) :
    card1*ω≤coeff a := by
  have a1 := one_lt_of_eps E
  have C (n : Nat) : card1*(n:O)≤coeff a := by
    rcases Nat.eq_zero_or_pos n with rfl|N
    · simp
    · have P : phase a n 1<a^ω := by
        rw [DotWilkenBridgePolyPhase.phase_power E n 1,
          ←show (ω:O)^(a*ω)=a^ω by rw [opow_mul,E]]
        exact (isNormal_opow one_lt_omega0).strictMono
          (DotWilkenBridgePolyPhase.exponent_lt_corridor E n a1)
      exact arithmetic_shifted_degree_forces_coefficient E W n N (P.le.trans H)
  rw [(isNormal_mul_right (stdLadder.pos 1)).apply_of_isSuccLimit isSuccLimit_omega0]
  refine Ordinal.iSup_le fun j=>?_
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 j.2
  exact N.symm ▸ C n

private theorem degree_head_restricted {a : O} (E : IsEps a) (W : a<oneInf stdΩ) (n : Nat) :
    TRestr stdΩ a (card1*(card1*(n:O))) := by
  have aw : (ω:O)<a := by
    have P := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps E)
    rwa [opow_one,E] at P
  obtain ⟨R,_⟩ := card_multiple_iota E W ((natCast_lt_omega0 n).trans aw)
  exact TRestr_mul_Omega1_of_TRestr E W R

private theorem degree_star_bounded {a z : O} (E : IsEps a) (W : a<oneInf stdΩ)
    (n : Nat) (Z : z<a) : starLim stdΩ 0 (degreeArg n z)<a := by
  have zΩ := Z.trans (W.trans (oneInf_lt stdLadder))
  have HzT0 : TLim stdΩ 0 z := (TLim_zero_iff_lt_oneInf stdLadder zΩ).2 (Z.trans W)
  have HzT1 := TLim_mono stdLadder HzT0 1 (by decide)
  have TR := degree_head_restricted E W n
  have ΔT := TLim_mono stdLadder TR.1 1 (by decide)
  have U : starLim stdΩ 0 z≤z := by
    rcases starLim_mem stdLadder HzT1 with L|L
    · rw [L]; exact zero_le
    · exact sub_le_self_of_lt_Omega1 L.1 zΩ
  exact (starLim_add_le stdLadder ΔT HzT1).trans_lt (max_lt TR.2 (U.trans_lt Z))

/-- On a slot below a repaired cycle, θ at the fixed finite-degree
head realizes its exact shifted-width value above any given cutoff. -/
theorem arithmetic_degreeTheta_inside_cycle {a z : O}
    (E : IsEps a) (W : a<oneInf stdΩ) (H : a^ω≤muBase 1 a) (Z : z<a)
    {n : Nat} (N : 0<n) :
    let b := degreeTheta n z
    z<b ∧ b<a ∧ IsEps b ∧ coeff b=card1*(n:O) ∧ muBase 1 b=phase b n 1 := by
  let Δ := card1*(card1*(n:O))
  let b := degreeTheta n z
  have CQ := arithmetic_cycle_coeff_large E W H
  have Ωp := stdLadder.pos 1
  have wΩ : (ω:O)<card1 := omega0_lt_Omega_succ stdLadder
  have qA : card1*(n:O)+1≤coeff a := by
    have L : card1*(n:O)+1<card1*((n+1:Nat):O) := by
      rw [Nat.cast_succ,mul_add_one]
      exact add_lt_add_right (one_lt_omega0.trans wΩ) _
    exact L.le.trans (((isNormal_mul_right Ωp).strictMono (natCast_lt_omega0 _)).le.trans CQ)
  have zΩ := Z.trans (W.trans (oneInf_lt stdLadder))
  have Arg : degreeArg n z<arg0 stdΩ a := by
    change Δ+z<arg0 stdΩ a
    have bound := ((mul_le_mul_right qA card1).trans_eq (coeff_mul a)).trans
      (Ordinal.mul_div_le (arg0 stdΩ a) card1)
    exact (add_lt_add_right zΩ _).trans_le ((mul_add_one card1 (card1*(n:O))).symm.trans_le bound)
  obtain ⟨Dom,_,Aeq⟩ := (isTheta0_of_eps_lt_oneInf E W).spec stdLadder
  have Dm := Arg.trans Dom
  have ba : b<a := by
    change thetaLim stdΩ 0 (degreeArg n z)<a
    rw [←Aeq]
    exact (thetaLim_lt_thetaLim_iff stdLadder Dm Dom).2
      (Or.inl ⟨Arg,by rw [Aeq]; exact degree_star_bounded E W n Z⟩)
  have zb : z<b := lt_thetaLim_add zΩ Dm
  have q0 : (0:O)<card1*(n:O) := mul_pos Ωp (by exact_mod_cast N)
  have EB : IsEps b :=
    ((thetaLim_epsilon_iff stdLadder Dm).2 ((Ordinal.le_mul_left card1 q0).trans le_self_add)).1
  have BW := ba.trans W
  obtain ⟨Bdom,_,Beq⟩ := (isTheta0_of_eps_lt_oneInf EB BW).spec stdLadder
  have B0 : arg0 stdΩ b=degreeArg n z := (thetaLim_inj stdLadder Bdom Dm Beq).2
  have Bc : coeff b=card1*(n:O) := by
    have ArgD : argD stdΩ b=Δ := by
      change card1*((arg0 stdΩ b)/card1)=Δ
      rw [B0,degreeArg,Ordinal.mul_add_div _ Ωp.ne',Ordinal.div_eq_zero_of_lt zΩ,add_zero]
    unfold coeff
    rw [ArgD,show Δ=card1*(card1*(n:O)) from rfl,Ordinal.mul_div_cancel _ Ωp.ne']
  exact ⟨zb,ba,EB,Bc,(arithmetic_exact_degree_by_coefficient EB BW n N).2.2 Bc⟩

/-- Exact first repaired finite-degree donor after any repaired cycle,
provided a later repaired cycle caps the calculation below BHO. -/
theorem arithmetic_first_degree_after_cycle {t u : O}
    (ET : IsEps t) (EU : IsEps u) (TU : t<u) (Ub : u<towerID 1)
    (HT : t^ω≤muBase 1 t) (HU : u^ω≤muBase 1 u) {n : Nat} (N : 0<n) :
    IsLeast {b : O | t<b ∧ b<towerID 1 ∧ IsEps b ∧ phase b n 1≤muBase 1 b}
      (degreeTheta n t) ∧
    muBase 1 (degreeTheta n t)=phase (degreeTheta n t) n 1 := by
  have UW := Ub.trans (towerID_lt_W 1)
  have TW := TU.trans UW
  obtain ⟨tb,bu,EB,BC,BM⟩ := arithmetic_degreeTheta_inside_cycle EU UW HU TU N
  let b := degreeTheta n t
  have tΩ := TW.trans (oneInf_lt stdLadder)
  have Ωp := stdLadder.pos 1
  have bW := bu.trans UW
  obtain ⟨bDom,_,beq⟩ := (isTheta0_of_eps_lt_oneInf EB bW).spec stdLadder
  have bArg : arg0 stdΩ b=degreeArg n t := by
    have Dom : degreeArg n t<thetaLimSup stdΩ 1 := by
      have A := arithmetic_cycle_coeff_large EU UW HU
      have C : card1*(n:O)+1≤coeff u := by
        have wΩ : (ω:O)<card1 := omega0_lt_Omega_succ stdLadder
        have L : card1*(n:O)+1<card1*((n+1:Nat):O) := by
          rw [Nat.cast_succ,mul_add_one]
          exact add_lt_add_right (one_lt_omega0.trans wΩ) _
        exact L.le.trans (((isNormal_mul_right Ωp).strictMono (natCast_lt_omega0 _)).le.trans A)
      have U := ((mul_le_mul_right C card1).trans_eq (coeff_mul u)).trans
        (Ordinal.mul_div_le (arg0 stdΩ u) card1)
      have J : degreeArg n t<arg0 stdΩ u := by
        unfold degreeArg
        exact (add_lt_add_right tΩ _).trans_le ((mul_add_one card1 (card1*(n:O))).symm.trans_le U)
      exact J.trans ((isTheta0_of_eps_lt_oneInf EU UW).spec stdLadder).1
    exact (thetaLim_inj stdLadder bDom Dom beq).2
  refine ⟨⟨⟨tb,bu.trans Ub,EB,BM.ge⟩,?_⟩,BM⟩
  intro c HC
  obtain ⟨tc,cB,EC,H⟩ := HC
  have WC := cB.trans (towerID_lt_W 1)
  have TC := arithmetic_shifted_degree_forces_coefficient EC WC n N H
  have D : degreeArg n t≤arg0 stdΩ c := by
    by_contra! bad
    let ζ := argE stdΩ c
    have P : card1*(card1*(n:O))≤argD stdΩ c := (mul_le_mul_right TC card1).trans_eq (coeff_mul c)
    have Ar : argD stdΩ c+ζ=arg0 stdΩ c := by
      change card1*(arg0 stdΩ c/card1)+arg0 stdΩ c%card1=arg0 stdΩ c
      exact Ordinal.div_add_mod _ _
    have eq : argD stdΩ c=card1*(card1*(n:O)) := by
      refine P.antisymm' (le_of_not_gt fun F=>?_ )
      have Fq : card1*(n:O)<coeff c := (mul_lt_mul_iff_right₀ Ωp).1 (F.trans_eq (coeff_mul c).symm)
      have Lo := (mul_le_mul_right (Order.add_one_le_of_lt Fq) card1).trans_eq (coeff_mul c)
      rw [mul_add_one] at Lo
      have U : degreeArg n t<argD stdΩ c := ((add_lt_add_iff_left _).2 tΩ).trans_le Lo
      exact bad.not_ge (U.le.trans (le_self_add.trans_eq Ar))
    have Ct : ζ<t := (add_lt_add_iff_left _).1 ((eq.symm ▸ Ar).trans_lt bad)
    obtain ⟨_,Lt,_,_,_⟩ := arithmetic_degreeTheta_inside_cycle ET TW HT Ct N
    obtain ⟨_,_,Ce⟩ := (isTheta0_of_eps_lt_oneInf EC WC).spec stdLadder
    have arg : degreeArg n ζ=arg0 stdΩ c := by unfold degreeArg; rw [←eq]; exact Ar
    have Ec : degreeTheta n ζ=c := (congrArg (thetaLim stdΩ 0) arg).trans Ce
    exact tc.not_ge (Ec.symm.trans_le Lt.le)
  have Result : b≤c := by
    obtain ⟨cDom,_,Ce⟩ := (isTheta0_of_eps_lt_oneInf EC WC).spec stdLadder
    rcases D.lt_or_eq with L|Eq
    · have S : starLim stdΩ 0 (degreeArg n t)<c := degree_star_bounded EC WC n tc
      rw [←bArg] at L S
      have star : starLim stdΩ 0 (arg0 stdΩ b)<thetaLim stdΩ 0 (arg0 stdΩ c) := S.trans_eq Ce.symm
      have P := (thetaLim_lt_thetaLim_iff stdLadder bDom cDom).2 (Or.inl ⟨L,star⟩)
      exact beq.symm.trans_le (P.le.trans_eq Ce)
    · exact ((congrArg (thetaLim stdΩ 0) Eq).trans Ce).le
  exact Result

#print axioms arithmetic_degreeTheta_inside_cycle
#print axioms arithmetic_first_degree_after_cycle
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstArithmeticDegreeAfter
