import LogicUnity.CrossRepo.DotWilkenBridgeWideRestartDegree

namespace LogicUnity.CrossRepo.DotWilkenBridgeWideRestartLandmarks
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight
open WilkenBridgeFullBelowBHO
open DotWilkenBridgeArithmeticDegreeClosure
open DotWilkenBridgePolyPhase (phase)
open private lt_thetaLim_add sub_le_self_of_lt_Omega1 TRestr_add from
  LogicUnity.CrossRepo.WilkenBridgeFullBelowBHO

open DotWilkenBridgeFirstArithmeticDegreeAfter
open DotWilkenBridgeWideRestartDegree DotWilkenBridgeFirstRestartSolved
open DotWilkenBridgeTransfiniteOrdinaryAdvance
open DotWilkenBridgeSecondTowerTheta (point point_eps point_lt_BHO)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgePromotedRank (ordinary_successor_sup_sections)
open DotWilkenBridgeOrdinaryGapDegreeLandmarks (next_section_inside_any_ordinary_gap)
open DotWilkenBridgePolyDerivative (positive_section_epsilon)
open DotWilkenBridgePolyPhase (phase_power exponent_lt_corridor)
open DotWilkenBridgeSuccessorDegreeReverse (native_power_at_every_finite_successor_level)
open DotWilkenBridgeDisjointPacketExact (strict_disjoint_phase_has_cofinal_exact_donors)
open RnTernaryVeblen (sec)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open AnswerCoreFirstChainThreshold
open HeightThetaSvo (poly poly_cons poly_allzero poly_lt_opow_omega theta_poly_le_V_succ
  bigTheta_std_two_three_one)
open FiniteArityVeblen (V)
open private arithmetic_cycle_coeff_large degree_star_bounded from
  LogicUnity.CrossRepo.DotWilkenBridgeFirstArithmeticDegreeAfter
noncomputable section
set_option maxHeartbeats 2400000

theorem arithmetic_first_degree_below_ceiling {t u : O}
    (ET : IsEps t) (EU : IsEps u) (TU : t<u) (Ub : u≤towerID 1)
    (HT : t^ω≤muBase 1 t) (HU : u^ω≤muBase 1 u) {n : Nat} (N : 0<n) :
    IsLeast {b : O | t<b ∧ b<towerID 1 ∧ IsEps b ∧ phase b n 1≤muBase 1 b}
      (degreeTheta n t) ∧
    muBase 1 (degreeTheta n t)=phase (degreeTheta n t) n 1 := by
  have UW := Ub.trans_lt (towerID_lt_W 1)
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
  refine ⟨⟨⟨tb,bu.trans_le Ub,EB,BM.ge⟩,?_⟩,BM⟩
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

theorem omega_power_lt_next_epsilon {a : O} (E : IsEps a) : a^ω<nextEps a := by
  have B := nextEps_isEps a
  have AB := lt_nextEps a
  have W := (omega0_le_of_opow_self E).trans_lt AB
  rw [←show (ω:O)^(a*ω)=a^ω by rw [opow_mul,E]]
  exact ((isNormal_opow one_lt_omega0).strictMono ((epsMult₁₉ B).1 AB W)).trans_eq B

theorem first_three_chain_wall_bounds_next_cycle {R : Rows}
    (hR : presents (·≤2) false R) : G (point+1)≤nativeChainIndex 1 := by
  have H := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have E := H.2.1
  have P : point<nativeChainIndex 1 := (first_strict_native_restart_eq_arithmetic hR).symm.trans_lt
    (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  rw [ordinary_successor_sup_sections]
  apply Ordinal.iSup_le
  intro n
  have MuH := (omega_power_lt_next_epsilon E).le.trans H.2.2
  have Deg : phase (nativeChainIndex 1) (n+1) 1 ≤ muVal R (nativeChainIndex 1) := by
    let a := nativeChainIndex 1
    have Q : (ω:O)^(a*ω)=a^ω := by rw [opow_mul,E]
    rw [phase_power E]
    exact (opow_le_opow_right omega0_pos (exponent_lt_corridor E (n+1) (one_lt_of_eps E)).le).trans
      (Q.trans_le MuH)
  have D := every_degree_above_first_restart_bounds_next_section hR le_rfl E P n Deg
  simpa only [show G point=point from nextCheck_fixed] using D

theorem native_first_degree_after_restart {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    let b := sec (n+1) (point+1)
    IsLeast {a : O | point<a ∧ a<nativeChainIndex 1 ∧ IsEps a ∧ phase a (n+1) 1≤muVal R a} b ∧
      muVal R b=phase b (n+1) 1 := by
  let b := sec (n+1) (point+1)
  obtain ⟨L,U⟩ := next_section_inside_any_ordinary_gap point n
  rw [show G point=point from nextCheck_fixed] at L U
  have BH := U.trans_le (first_three_chain_wall_bounds_next_cycle hR)
  have E := positive_section_epsilon n (point+1)
  have Low : phase b (n+1) 1≤muVal R b := by
    have H := native_power_at_every_finite_successor_level hR n 0 (point+1) (by
      simpa only [RnTernaryVeblen.tveb,veblenWith_zero,Nat.cast_zero] using BH.le)
    rw [phase_power E]
    simpa only [b,RnTernaryVeblen.tveb,veblenWith_zero,Nat.cast_zero,Nat.zero_add,Nat.cast_one] using H
  have M : IsLeast {a : O | point<a ∧ a<nativeChainIndex 1 ∧ IsEps a ∧
      phase a (n+1) 1≤muVal R a} b :=
    ⟨⟨L,BH,E,Low⟩,fun _ H=>every_degree_above_first_restart_bounds_next_section hR H.2.1.le
      H.2.2.1 H.1 n H.2.2.2⟩
  refine ⟨M,Low.antisymm' (le_of_not_gt fun U=>?_ )⟩
  obtain ⟨a,TA,AB,EA,MA⟩ := strict_disjoint_phase_has_cofinal_exact_donors
    hR BH.le E (Nat.succ_pos n) U point L
  exact AB.not_ge (M.2 ⟨TA,AB.trans BH,EA,MA.ge⟩)

theorem point_repaired_cycle_lower : point^ω≤muBase 1 point := by
  have P := (firstChartBeyondCycle_spec RnWilken313.presents_rows).1.2.2
  rw [first_strict_native_restart_eq_arithmetic RnWilken313.presents_rows,opow_mul,point_eps] at P
  exact P.le.trans_eq (first_restart_unconditional_full_agreement RnWilken313.presents_rows).2.2.1

theorem repaired_first_degree_after_restart (n : Nat) :
    let b := degreeTheta (n+1) point
    IsLeast {a : O | point<a ∧ a<towerID 1 ∧ IsEps a ∧ phase a (n+1) 1≤muBase 1 a} b ∧
      muBase 1 b=phase b (n+1) 1 := by
  have E : IsEps (towerID 1) := by rw [towerID_eq_thetaSup]; exact HeightTowerLocChains.isEps_thetaSup 1
  have M := (omega_power_lt_next_epsilon E).le.trans_eq HeightRichWilkenMuTowerExact.muBase_one_towerID_one.symm
  exact arithmetic_first_degree_below_ceiling point_eps E point_lt_BHO le_rfl point_repaired_cycle_lower M
    (Nat.succ_pos n)

theorem degree_theta_after_restart_eq_next_section (n : Nat) :
    degreeTheta (n+1) point=sec (n+1) (point+1) := by
  let j := n+1
  let a := degreeTheta j point
  let b := sec j (point+1)
  obtain ⟨M,MA⟩ := repaired_first_degree_after_restart n
  by_cases BB : b<towerID 1
  · have wΩ : (ω:O)<card1 := omega0_lt_Omega_succ stdLadder
    have Ωp := stdLadder.pos 1
    have tΩ := point_lt_BHO.trans ((towerID_lt_W 1).trans (oneInf_lt stdLadder))
    have bΩ := BB.trans ((towerID_lt_W 1).trans (oneInf_lt stdLadder))
    let l : List O := [(j:O),0]
    have Cl : ∀ x∈l,x<card1 := by
      intro x X
      simp only [l,List.mem_cons,List.not_mem_nil,or_false] at X
      rcases X with rfl|rfl
      · exact (natCast_lt_omega0 _).trans wΩ
      · exact Ωp
    have repr : poly l point=degreeArg j point := by
      simp [l,poly_cons,poly_allzero,opow_one,mul_assoc,degreeArg]
    have Dm : poly l point<thetaSup stdΩ 2 1 := by
      have P := poly_lt_opow_omega Cl tΩ
      have B : card1^ω<card1^card1 := ((isNormal_opow (one_lt_omega0.trans wΩ)).strictMono wΩ)
      exact (P.trans B).trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
    have Eqb : b=V (ω ^ ·) l (point+1) := RnTernaryVeblen.sec_eq_V j (point+1)
    have T : theta stdΩ 2 0 (poly l point)≤b :=
      (theta_poly_le_V_succ Cl tΩ (bΩ.trans_eq' Eqb)).trans_eq Eqb.symm
    have Eqa : theta stdΩ 2 0 (poly l point)=a := by
      rw [←thetaLim_eq stdLadder (by decide) Dm,repr]
      rfl
    have ab := Eqa ▸ T
    have H := (native_first_degree_after_restart RnWilken313.presents_rows n).1.1.2.1
    have aH := ab.trans_lt H
    have Low : phase a j 1≤muVal RnWilken313.rows a := MA.ge.trans
      (WilkenBridgeFullBelowBHO.muBase_le_muVal_below_BHO RnWilken313.presents_rows M.1.2.2.1
        M.1.2.1 aH.le)
    exact ab.antisymm (every_degree_above_first_restart_bounds_next_section
      RnWilken313.presents_rows aH.le M.1.2.2.1 M.1.1 n Low)
  · have AB := M.1.2.1.trans_le (not_lt.1 BB)
    have H := (native_first_degree_after_restart RnWilken313.presents_rows n).1.1.2.1
    have aH := AB.trans H
    have Low : phase a j 1≤muVal RnWilken313.rows a := MA.ge.trans
      (WilkenBridgeFullBelowBHO.muBase_le_muVal_below_BHO RnWilken313.presents_rows M.1.2.2.1
        M.1.2.1 aH.le)
    exact (AB.not_ge (every_degree_above_first_restart_bounds_next_section
      RnWilken313.presents_rows aH.le M.1.2.2.1 M.1.1 n Low)).elim

theorem paired_first_degrees_after_restart {R : Rows}
    (hR : presents (·≤2) false R) (n : Nat) :
    let a := sec (n+1) (point+1)
    IsLeast {a : O | point<a ∧ a<nativeChainIndex 1 ∧ IsEps a ∧
      phase a (n+1) 1≤muVal R a} a ∧
    IsLeast {a : O | point<a ∧ a<towerID 1 ∧ IsEps a ∧
      phase a (n+1) 1≤muBase 1 a} a ∧
    muVal R a=muBase 1 a ∧ muBase 1 a=phase a (n+1) 1 := by
  obtain ⟨M,N⟩ := native_first_degree_after_restart hR n
  obtain ⟨A,B⟩ := repaired_first_degree_after_restart n
  rw [degree_theta_after_restart_eq_next_section n] at A B
  exact ⟨M,A,N.trans B.symm,B⟩

#print axioms first_three_chain_wall_bounds_next_cycle
#print axioms native_first_degree_after_restart
#print axioms paired_first_degrees_after_restart
end
end LogicUnity.CrossRepo.DotWilkenBridgeWideRestartLandmarks
