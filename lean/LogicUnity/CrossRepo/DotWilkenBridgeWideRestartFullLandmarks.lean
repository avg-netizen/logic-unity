import LogicUnity.CrossRepo.DotWilkenBridgeWideRestartLandmarks

namespace LogicUnity.CrossRepo.DotWilkenBridgeWideRestartFullLandmarks
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeTernaryFinite
open Wilken2021W22Witness (UpperClosed theta0_data)
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor singletonScope
  singleton_square_kappa_depth)
open Wilken2021W211KappaPrincipalRays (public_same_principal_band_sum public_kappa_finite_ray)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state local_kappa_at_stack_base)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open RnTernaryVeblen (tveb tveb_eq_V sec sec_lt_phiOmega00 phiOmega00_le_valueIndex_chain2
  omega0_opow_tveb)
open DotWilkenBridgeSuccessorDegreeReverse DotWilkenBridgeSuccessorDegreePaired
open DotWilkenHeight
open DotWilkenBridgeTernaryCutoffExact DotWilkenBridgeDisjointRank
open DotWilkenBridgeDisjointRankReflection (Q)
open DotWilkenBridgeMarkedNativeCut DotWilkenBridgeNativeCellFold
open HeightThetaGammaZero (theta_std_two_one_Omega1)
open HeightThetaSvo (poly poly_cons poly_nil omega0_lt_Ω₁ bigTheta_std_two_three_one
  poly_lt_opow_omega Ω₁_pos)
open WilkenBridgeFiniteArityVeblenMu (V_exact_theta)

open DotWilkenBridgeOrdinaryGapDegreeLandmarks DotWilkenBridgeFirstArithmeticDegreeAfter
open DotWilkenBridgeOrdinaryGapNativeWall
open DotWilkenBridgeMarkedNativeCut (cutGrid)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeSecondTowerTheta (point point_eps point_lt_BHO)
open DotWilkenBridgeBeforeFirstRestartBranch (ordinary_G_branch_cycle_limit_wilken)
open DotWilkenBridgePolyPhase (phase phase_power exponent_lt_corridor)
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeHighStarts (nuVal_power_exact_through_first_cycles)
open DotWilkenBridgeFirstRestartSolved DotWilkenBridgeTransfiniteOrdinaryAdvance
open WilkenBridgeFullBelowBHO DotWilkenBridgeArithmeticDegreeClosure
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeOrdinaryGapRepairedWall (finite_phase_lambda_total)
open DotWilkenBridgeWideRestartLandmarks
open DotWilkenBridgeDisjointPacketExact (Disjoint disjoint_finite_guard disjoint_decorated_yields_earlier_phase_donor)
open DotWilkenBridgeFiniteGuardReflection (reflect_finite_guard_before_host)
open DotWilkenBridgePacketFanCofinality (finite_roofed_marker_between roofed_seed_is_finite)
noncomputable section
set_option maxHeartbeats 2000000

theorem native_wall_at_first_degree_after_restart {R : Rows}
    (hR : presents (·≤2) false R)  (n : Nat) :
    let a := RnTernaryVeblen.sec (n+1) (point+1)
    let d := cutGrid R a (muVal R a) (a*((n+1:Nat):O)+1)
    lhVal a=d ∧ lh2 R (nuVal R a (muVal R a))=d := by
  let a := RnTernaryVeblen.sec (n+1) (point+1)
  let q := muVal R a
  let d := cutGrid R a q (a*((n+1:Nat):O)+1)
  obtain ⟨M,Mu⟩ := native_first_degree_after_restart hR n
  obtain ⟨T,AH,E,Low⟩ := M.1
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Q : DotWilkenBridgeDisjointRankReflection.Q R (n+1) (nuVal R a q) d := by
    have L : (ω:O)^(a*((n+1:Nat):O)+1)≤muVal R a :=
      ((phase_power E (n+1) 1).symm).trans_le Low
    have H := DotWilkenBridgeSuccessorDegreeReverse.power_supplies_disjoint_fan_then_successors
      hR aA E n 0 (by simpa only [Nat.zero_add,Nat.cast_one] using L)
    have Eq : (ω:O)^(a*((n+1:Nat):O)+1)=q :=
      ((phase_power E (n+1) 1).symm).trans Mu.symm
    let e := a*((n+1:Nat):O)+1
    have F : DotWilkenBridgeDisjointRankReflection.Q R (n+1) (nuVal R a ((ω:O)^e))
        (cutGrid R a ((ω:O)^e) e) := by
      simpa only [e,Nat.zero_add,Nat.cast_one,DotWilkenBridgeDisjointRank.PatSucc,
        DotWilkenBridgeDisjointRank.PatLim] using H
    change (ω:O)^e=q at Eq
    rw [Eq] at F
    exact F
  have NU := (nuVal_mem_nuSet hR a1 aA ai (ξ:=q) le_rfl).1
  have DW := (isLhK_two_lh2_of_mem_compI hR aA NU).2 d Q.rowTwo
  have W := (nuVal_le_lh2_le_lhVal hR a1 aA ai (ξ:=q) le_rfl).2.1
  have UB : lhVal a≤d := le_of_not_gt fun N=>by
    obtain ⟨Y,t,TA,ZT,Marker⟩ := finite_roofed_marker_between hR aA E K T
    have D := roofed_seed_is_finite hR Y
    obtain ⟨x,H⟩ := Marker.1
    obtain ⟨X,XT,XR⟩ := D.1 x t H
    have DD : cutGrid R a (phase a (n+1) 1) (a*((n+1:Nat):O)+1)<lhVal a := by
      rw [←Mu]
      exact N
    obtain ⟨r,d',Ra,Da,Pack,Chart,Disj⟩ := terminal_phase_supplies_disjoint_packet_when_room
      hR aA E K Mu DD X XT TA XR
    obtain ⟨S,_,_,SB,SC⟩ := D.2 x t H
    have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
      Chart p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
    have WW := SC (r+·) ⟨fun p pS q qS=>(Z p pS q qS).1.2,
      fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
    obtain ⟨u,UA,H⟩ := reflect_finite_guard_before_host hR D aA K Ra Da
      (disjoint_finite_guard (Nat.succ_pos n)) Pack Disj WW
    obtain ⟨b,BA,BD⟩ := disjoint_decorated_yields_earlier_phase_donor hR D Marker AH.le UA
      (Nat.succ_pos n) H
    exact BA.not_ge (M.2 ⟨ZT.trans BD.1,BD.2⟩)
  exact ⟨UB.antisymm (DW.trans W), (W.trans UB).antisymm DW⟩

theorem first_post_restart_degree_lambda (n : Nat) :
    let a := sec (n+1) (point+1)
    lambdaOp stdΩ (baseΩ a) a=a*(a*((n+1:Nat):O)) := by
  let t := point
  let a := sec (n+1) (t+1)
  let Δ := card1*(card1*((n+1:Nat):O))
  have E := DotWilkenBridgePolyDerivative.positive_section_epsilon n (t+1)
  obtain ⟨LS,Mu⟩ := repaired_first_degree_after_restart n
  have A : degreeTheta (n+1) t=a := degree_theta_after_restart_eq_next_section n
  have U : a<towerID 1 := A ▸ LS.1.2.1
  have wΩ : (ω:O)<card1 := omega0_lt_Ω₁
  have TW := point_lt_BHO.trans (towerID_lt_W 1)
  have tΩ := TW.trans (oneInf_lt stdLadder)
  have aW := U.trans (towerID_lt_W 1)
  have hT0 := isTheta0_of_eps_lt_oneInf E aW
  have DD : card1∣Δ := dvd_mul_right _ _
  have Dom : degreeArg (n+1) t<thetaLimSup stdΩ 1 := by
    let l : List O := [((n+1:Nat):O),0]
    have C : ∀ x∈l,x<card1 := by
      intro x X
      simp only [l,List.mem_cons,List.not_mem_nil,or_false] at X
      rcases X with rfl|rfl
      · exact (natCast_lt_omega0 _).trans wΩ
      · exact stdLadder.pos 1
    have repr : poly l t=degreeArg (n+1) t := by
      simp [l,poly_cons,HeightThetaSvo.poly_allzero,opow_one,mul_assoc,degreeArg]
    have D := (poly_lt_opow_omega C tΩ).trans ((isNormal_opow
      (one_lt_omega0.trans wΩ)).strictMono wΩ)
    have D' := D.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
    exact repr ▸ D'.trans_le (Ordinal.le_iSup (fun m=>thetaSup stdΩ (m+2) 1) 0)
  have Arg : arg0 stdΩ a=Δ+t := by
    rw [←A,degreeTheta,arg0_thetaLim stdLadder Dom]
    rfl
  have Split := lvl_split0 stdLadder DD tΩ
  have D0 : argD stdΩ a=Δ := by
    change lvl stdΩ 0 (arg0 stdΩ a)=Δ
    rw [Arg]; exact Split.1
  have E0 : argE stdΩ a=t := by
    change arg0 stdΩ a%card1=t
    rw [Arg]; exact Split.2
  have DP : 0<Δ := mul_pos (stdLadder.pos 1)
    (mul_pos (stdLadder.pos 1) (by exact_mod_cast Nat.succ_pos n))
  have DN : argD stdΩ a≠0 := D0.trans_ne DP.ne'
  have SP : IsSupPt stdΩ (argD stdΩ a) (argE stdΩ a) := by
    rw [D0,E0]
    intro z Z
    have J := arithmetic_degreeTheta_inside_cycle point_eps TW
      point_repaired_cycle_lower Z (Nat.succ_pos n)
    exact J.2.1.le
  have Z := zetaDeg_eq_zero_iff.2 (.inl SP)
  let L := baseLadder (.inr E)
  have Repaired := (paired_first_degrees_after_restart RnWilken313.presents_rows n).2.2.2
  change lambdaOp stdΩ (baseΩ a) a=_
  rw [(lemma_3_14a stdLadder L (baseΩ_zero a) hT0 DN).2,Z,add_zero]
  have M : muOp stdΩ (baseΩ a) a=(ω:O)^(a*((n+1:Nat):O)+1) := by
    simpa only [muBase,baseΩ_one] using Repaired.trans (phase_power E (n+1) 1)
  rw [M]
  have H := wilken_rho_cycle_ordinal E n (one_lt_of_eps E)
    (mu_log_pow (a*((n+1:Nat):O)+1))
  simpa only [Ordinal.sub_self,add_zero] using H

theorem four_way_agreement_at_first_degree_after_restart {R : Rows}
    (hR : presents (·≤2) false R) (n : Nat) :
    let a := sec (n+1) (point+1)
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧
      lhVal a=(trackingPair [] a).total := by
  let a := sec (n+1) (point+1)
  have E := DotWilkenBridgePolyDerivative.positive_section_epsilon n (point+1)
  obtain ⟨NMin,AMin,M,Q⟩ := paired_first_degrees_after_restart hR n
  have AB := AMin.1.2.1
  have AH := NMin.1.2.1
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have N (j : O) (J : j≤muVal R a) :=
    native_repaired_nu_entire_common_domain hR aA E AB.le K j J (J.trans_eq M)
  have ηL := (exponent_lt_corridor E (n+1) (one_lt_of_eps E)).le
  have ηP : 0<a*((n+1:Nat):O)+1 := (lt_add_one _).bot_lt
  have Power : (ω:O)^(a*((n+1:Nat):O)+1)=muVal R a :=
    (phase_power E (n+1) 1).symm.trans (M.trans Q).symm
  have Value := nuVal_power_exact_through_first_cycles hR aA E ηL ηP Power.le
  rw [Power,K] at Value
  have MU1 : (1:O)<muBase 1 a := by
    have X : (ω:O)^(0:O)<(ω:O)^(a*((n+1:Nat):O)+1) :=
      (isNormal_opow one_lt_omega0).strictMono ηP
    have V : (1:O)<muVal R a := by simpa only [opow_zero,Power] using X
    exact V.trans_eq M
  have Lam := finite_phase_lambda_total E AB.le n (first_post_restart_degree_lambda n)
  have AA : a+a*muVal R a=a*muVal R a := by
    have H : (1:O)+muVal R a=muVal R a := by
      rw [←Power]
      exact (isPrincipal_add_omega0_opow _).add_eq_right (MU1.trans_eq M.symm |>.trans_eq Power.symm)
    calc
      a+a*muVal R a=a*(1+muVal R a) := by rw [mul_add,mul_one]
      _=a*muVal R a := by rw [H]
  have Wall := global_epsilon_wall_formula E (eps_first_sector_bho_inf AB.le) MU1
  rw [←M,←N _ le_rfl,Value,Lam,first_sector_epsilon_grid_identity E AB.le,←add_assoc,AA] at Wall
  have Native := (native_wall_at_first_degree_after_restart hR n).1
  rw [cutGrid,K,Value] at Native
  exact ⟨K.trans (first_sector_epsilon_grid_identity E AB.le).symm,M,N,Native.trans Wall.symm⟩


#print axioms native_wall_at_first_degree_after_restart
#print axioms first_post_restart_degree_lambda
#print axioms four_way_agreement_at_first_degree_after_restart
end
end LogicUnity.CrossRepo.DotWilkenBridgeWideRestartFullLandmarks
