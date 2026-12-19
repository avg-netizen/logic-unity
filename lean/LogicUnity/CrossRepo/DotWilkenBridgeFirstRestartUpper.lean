import LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerMu
import LogicUnity.CrossRepo.AnswerCoreFirstChainThreshold
import LogicUnity.CrossRepo.DotWilkenBridgeWilkenExactFanLandmarks
import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenBridgeSecondTowerTheta
open DotWilkenBridgeSecondTowerMu
open DotWilkenBridgeWilkenExactFanLandmarks (first_relative_theta_low)
open HeightThetaSvo (omega0_lt_Ω₁ bigTheta_std_two_three_one svo_lt_oneInf theta_std_two_one_mul_add)
open Wilken2021W22Witness
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 3600000

private def d : O := Ω*(Ω*ω)

private theorem arg_step : arg=d+Ω := by
  change Ω^(2:O)*ω+Ω=Ω*(Ω*ω)+Ω
  rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_assoc]

private theorem d_expr : thetaLim stdΩ 1 (Ω+1)=d := by
  let L := stdLadder
  have T : Ω+1<dom stdΩ 2 1 := by
    rw [dom,if_neg (by decide : ¬ 1+1<(2:ℕ))]
    exact L.add_one_lt (L.lt_succ 1)
  rw [thetaLim_eq_of_lt_dom L (by decide : (1:ℕ)<2) T]
  have U := theta_std_two_one_mul_add (L.one_lt 0) (L.one_lt 0)
  simpa only [mul_one,opow_add,opow_one,d,mul_assoc] using U

private theorem arg_closed : UpperClosed stdΩ 0 arg := by
  have D : UpperClosed stdΩ 0 d := by
    rw [←d_expr]
    exact .theta (by decide)
      ((stdLadder.add_one_lt (stdLadder.lt_succ 1)).trans (Omega_lt_thetaLimSup stdLadder 1))
      (.sum (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide)) (.small le_rfl))
  rw [arg_step]
  exact .sum D (UpperClosed.omega stdLadder (by decide))

private theorem arg_lt_sup : arg<thetaSup stdΩ 2 1 := by
  have T : ∀ c∈([ω,1] : List O),c<Ω := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact omega0_lt_Ω₁
    · exact one_lt_omega0.trans omega0_lt_Ω₁
  have Q : arg<Ω^Ω := by
    rw [arg_poly]
    exact (HeightThetaSvo.poly_lt_opow_omega T (stdLadder.pos 1)).trans
      ((isNormal_opow (stdLadder.one_lt 0)).strictMono omega0_lt_Ω₁)
  exact Q.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)

private theorem arg0_lt_anchor {b : O} (E : IsEps b) (h : b<point) :
    arg0 stdΩ b<arg := by
  let L := stdLadder
  have I : point < infOp 1 := by
    rw [infOp_one]
    exact point_lt_smallVeblen.trans svo_lt_oneInf
  have b1 := one_lt_of_eps E
  have H : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) b1.le (h.trans I)
  obtain ⟨bd,_,bv⟩ := H.spec L
  have B : arg<thetaLimSup stdΩ 1 := arg_lt_sup.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have eval : thetaLim stdΩ 0 arg=point := by
    rw [thetaLim_eq L (by decide) arg_lt_sup,point_exact_theta]
  have T := arg_closed.tlimZero L
  have star := UpperClosed.star_le L arg_closed (TLim_mono L T 1 (by decide))
  have C := (thetaLim_lt_thetaLim_iff L bd B).1 (bv.trans_lt (h.trans_eq eval.symm))
  exact (C.resolve_right (fun X=>b1.not_ge (bv.symm.trans_le (X.trans star)))).1

private theorem argD_le_anchor {b : O} (E : IsEps b) (h : b<point) :
    argD stdΩ b≤d := by
  have L : argD stdΩ b<d+Ω := (le_self_add.trans (argD_add_argE b).le).trans_lt
    ((arg0_lt_anchor E h).trans_eq arg_step)
  let i := Ω*ω
  obtain ⟨j,J⟩ := (lvl_dvd 0 (arg0 stdΩ b) : Ω∣argD stdΩ b)
  by_contra! G
  have k : i<j := (mul_lt_mul_iff_right₀ (stdLadder.pos 1)).1 (by
    change Ω*i<Ω*j
    rw [←J]; exact G)
  have K := mul_le_mul_right (Order.add_one_le_of_lt k) Ω
  rw [mul_add_one,←J] at K
  exact L.not_ge K

private theorem chi_mark_mul_omega {b : O} (E : IsEps b) :
    chi (baseΩ b) (b*ω)=0 := by
  let M := baseLadder (.inr E)
  have aL : b+1<(baseΩ b) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
  have C : ω^(b+1)=b*ω := by rw [opow_add_one,E]
  rw [←C,chi_opow M E aL,chi_add M _ one_ne_zero]
  exact chi_of_lt (by simpa only [baseΩ_zero] using one_lt_of_eps E)

private theorem iota_omega_shift {b : O} (E : IsEps b) :
    ∃ n, IT stdΩ (baseΩ b) n (Ω*ω) (b*ω) := by
  let M := baseLadder (.inr E)
  refine ⟨1,?_⟩
  have x := IT.theta (n:=0) (k:=0) (Ω:=stdΩ) (Ωα:=baseΩ b)
    ((stdLadder.one_lt 0).trans ((stdLadder.lt_succ 1).trans (Omega_lt_thetaLimSup stdLadder 1)))
    (IT.par (by simpa only [baseΩ_zero] using one_lt_of_eps E))
  rw [thetaLim_one_general stdLadder,thetaLim_one_general M,baseΩ_zero] at x
  exact x

private theorem iota_d_shift {b : O} (E : IsEps b) (H : b<oneInf stdΩ) :
    ∃ n, IT stdΩ (baseΩ b) n d (b*(b*ω)) := by
  let M := baseLadder (.inr E)
  have I : baseΩ b 0<oneInf stdΩ := by rwa [baseΩ_zero]
  have T : IT stdΩ (baseΩ b) 1 Ω b := by
    simpa only [baseΩ_zero] using IT_Omega_shift stdLadder M 0
  have U : IT stdΩ (baseΩ b) 0 1 1 := IT.par (by simpa only [baseΩ_zero] using one_lt_of_eps E)
  obtain ⟨n,N⟩ := IT.add_dom stdLadder M I 1 T U
  have R := IT.theta (k:=0) ((stdLadder.add_one_lt (stdLadder.lt_succ 1)).trans
    (Omega_lt_thetaLimSup stdLadder 1)) N
  have BL : b+1<nextEps b := by
    have Q := nextEps_isEps b
    exact (Q ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps Q).pos : IsSuccLimit (nextEps b)).add_one_lt
      (lt_nextEps b)
  rw [d_expr,first_relative_theta_low E _ BL,opow_add_one,E] at R
  exact ⟨_,R⟩

theorem earlier_arithmetic_does_not_restart {b : O} (E : IsEps b) (h : b<point) :
    muBase 1 b≤b^ω := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have bi : b<oneInf stdΩ := h.trans (point_lt_smallVeblen.trans svo_lt_oneInf)
  have I : baseΩ b 0<oneInf stdΩ := by rwa [baseΩ_zero]
  have bI : b < infOp 1 := by rwa [infOp_one]
  have b1 := one_lt_of_eps E
  have H : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) b1.le bI
  have nz := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E b1
    (by simpa only [baseΩ_one] using H)
  rw [baseΩ_one] at nz
  have U : (ω:O)^(b*ω)=b^ω := by rw [opow_mul,E]
  rcases (argD_le_anchor E h).lt_or_eq with D|D
  · obtain ⟨n,T⟩ := iota_d_shift E bi
    have lo : stdΩ 0≤baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact b1.le
    have tr : TRestr stdΩ (baseΩ b 0) (argD stdΩ b) := by
      simpa only [baseΩ_zero] using argD_mem_TRestr L H
    have J := (iotaT_lt_iff L M I lo tr (T.tsub L M I)).2 D
    rw [iotaT_eq L M I T] at J
    obtain ⟨x,k,_,_,F,G⟩ := mu_normal L M (baseΩ_zero b) H nz
    rw [F] at J
    have F' : x+(k:O)<b*ω := (mul_lt_mul_iff_right₀ b1.pos).1 J
    have W : IsSuccLimit (b*ω) := isSuccLimit_mul_left
      (E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow b1.pos) omega0_pos
    have J' : x+((k+chi (baseΩ b) x:ℕ):O)<b*ω := by
      rw [Nat.cast_add,←add_assoc]
      have C : (↑(chi (baseΩ b) x):O)≤1 := by exact_mod_cast chi_le_one (Ω:=baseΩ b) x
      exact (add_le_add_right C _).trans_lt (W.add_one_lt F')
    rw [muBase,baseΩ_one,G,←U]
    exact ((isNormal_opow one_lt_omega0).strictMono J').le
  · obtain ⟨n,T⟩ := iota_omega_shift E
    have Y : argD stdΩ b/Ω=Ω*ω := by
      rw [D,d,Ordinal.mul_div_cancel _ (L.pos 1).ne']
    have dv : (ω:O)∣Ω*ω := by
      exact dvd_mul_of_dvd_left
        (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (L.principal 1)
          (L.pos 1).ne' omega0_lt_Ω₁.le) _
    have Z := Ordinal.mod_eq_zero_of_dvd dv
    have lp : limPart (Ω*ω)=Ω*ω := by simpa only [Z,add_zero] using limPart_add_mod (Ω*ω)
    rw [muBase,baseΩ_one,muOp,Y,lp,iotaT_eq L M I T,chi_mark_mul_omega E,Nat.cast_zero,add_zero,Z,add_zero,U]

theorem first_arithmetic_restart_is_point :
    IsLeast {a : O | IsEps a ∧ a^ω<muBase 1 a} point := by
  refine ⟨⟨point_eps,?_⟩,?_⟩
  · rw [point_wilken_mu]
    have p : 0<point^ω := opow_pos _ (one_lt_of_eps point_eps).pos
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 p
  · intro b B
    by_contra! L
    exact B.2.not_ge (earlier_arithmetic_does_not_restart B.1 L)

theorem first_native_restart_le_point {R : Rows} (hR : presents (·≤2) false R) :
    FirstChartBeyondCycle R≤point := by
  by_cases H : point≤nativeChainIndex 1
  · have T := DotWilkenBridgeNativeSecondTower.nextCheck_native_second_tower hR H
    have T' : point^ω*ω≤muVal R point := T
    have E : (ω:O)^(point*ω)=point^ω := by rw [opow_mul,point_eps]
    have J : point^ω<point^ω*ω := by
      simpa only [mul_one] using
        (mul_lt_mul_of_pos_left one_lt_omega0 (opow_pos ω (one_lt_of_eps point_eps).pos))
    exact (firstChartBeyondCycle_spec hR).2
      ⟨H.trans_lt (nativeChainIndex_lt_A 1),point_eps,E.trans_lt (J.trans_le T')⟩
  · exact (firstChartBeyondCycle_lt_nativeChainIndex_one hR).le.trans (lt_of_not_ge H).le

theorem first_native_restart_vs_point {R : Rows} (hR : presents (·≤2) false R) :
    (FirstChartBeyondCycle R=point ∧ muVal R point=muBase 1 point) ∨
      (FirstChartBeyondCycle R<point ∧
        muBase 1 (FirstChartBeyondCycle R)<muVal R (FirstChartBeyondCycle R)) := by
  let b := FirstChartBeyondCycle R
  obtain ⟨_,E,H⟩ := (firstChartBeyondCycle_spec hR).1
  rcases (first_native_restart_le_point hR).lt_or_eq with J|J
  · have N := earlier_arithmetic_does_not_restart E J
    have U : (ω:O)^(b*ω)=b^ω := by rw [opow_mul,show (ω:O)^b=b from E]
    exact .inr ⟨J,N.trans_lt (U.symm.trans_lt H)⟩
  · have N := (firstChartBeyondCycle_muVal_eq hR).1
    change muVal R b=(ω:O)^(b*ω+1) at N
    have J' : b=point := J
    rw [J',opow_add_one,opow_mul,point_eps,←point_wilken_mu] at N
    exact .inl ⟨J,N⟩

#print axioms first_arithmetic_restart_is_point
#print axioms first_native_restart_le_point
#print axioms first_native_restart_vs_point

#print axioms earlier_arithmetic_does_not_restart
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper

