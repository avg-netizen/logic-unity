import LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
import LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact

namespace LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerMu
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open HeightThetaSvo (omega0_lt_Ω₁ bigTheta_std_two_three_one svo_lt_oneInf)
open HeightStopsTernaryVeblen Wilken2021W22Witness
open DotWilkenBridgeSecondTowerTheta (Ω point arg arg_poly point_exact_theta point_eps point_lt_BHO point_lt_smallVeblen)
open NativeMuFirstLevel (nativeChainIndex_one_data)
open DotWilkenHeight (nativeChainIndex)
open RnCarlsonRow2Recurrence (muVal)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 1100000

theorem point_wilken_mu : muBase 1 point=point^ω*ω := by
  let L := stdLadder
  have E : IsEps point := point_eps
  let M := baseLadder (.inr E)
  have hlt : arg<Ω^Ω := by
    have p : arg<Ω^ω := by
      rw [arg_poly]
      apply HeightThetaSvo.poly_lt_opow_omega
      · intro c h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · exact omega0_lt_Ω₁
        · exact one_lt_omega0.trans omega0_lt_Ω₁
      · exact L.pos 1
    exact p.trans ((isNormal_opow (L.one_lt 0)).strictMono omega0_lt_Ω₁)
  have A2 : arg<thetaSup stdΩ 2 1 :=
    hlt.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 3)
  have dD : arg<thetaLimSup stdΩ 1 := A2.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have eval : thetaLim stdΩ 0 arg=point := by
    rw [thetaLim_eq L (by decide) A2,point_exact_theta]
  have form : arg=Ω*(Ω*ω+1) := by
    change Ω^(2:O)*ω+Ω=_
    rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_add_one,mul_assoc]
  have argD_eq : argD stdΩ point=arg := by
    rw [←eval]
    have U := theta0_argD L (s:=0) (d:=arg) (by simpa only [add_zero] using dD)
      (form ▸ dvd_mul_right Ω (Ω*ω+1)) (L.pos 1)
    simpa only [add_zero] using U
  have aI : point<oneInf stdΩ := point_lt_smallVeblen.trans svo_lt_oneInf
  have a1 := one_lt_of_eps E
  have P : ∃ n, IT stdΩ (baseΩ point) n (Ω*ω) (point*ω) := by
    refine ⟨1,?_⟩
    have x := IT.theta (n:=0) (k:=0) (Ω:=stdΩ) (Ωα:=baseΩ point)
      ((L.one_lt 0).trans ((L.lt_succ 1).trans (Omega_lt_thetaLimSup L 1)))
      (IT.par (by simpa only [baseΩ_zero] using a1))
    rw [thetaLim_one_general L,thetaLim_one_general M,baseΩ_zero] at x
    exact x
  obtain ⟨n,H⟩ := P
  have iota := iotaT_eq L M aI H
  have ch : chi (baseΩ point) (point*ω)=0 := by
    have aL : point+1<(baseΩ point) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have C : ω^(point+1)=point*ω := by rw [opow_add_one,E]
    rw [←C,chi_opow M E aL,chi_add M _ one_ne_zero]
    exact chi_of_lt (by simpa only [baseΩ_zero] using a1)
  have div : arg/Ω=Ω*ω+1 := by rw [form,Ordinal.mul_div_cancel _ (L.pos 1).ne']
  have DV : (ω:O)∣Ω*ω := by
    exact dvd_mul_of_dvd_left
      (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (L.principal 1)
        (L.pos 1).ne' omega0_lt_Ω₁.le) _
  have md : (Ω*ω+1)%ω=1 := by
    obtain ⟨q,Q⟩ := DV
    rw [Q,Ordinal.mul_add_mod_self,Ordinal.mod_eq_of_lt one_lt_omega0]
  have lp : limPart (Ω*ω+1)=Ω*ω := by
    have Q := limPart_add_mod (Ω*ω+1)
    rw [md,←Order.succ_eq_add_one,←Order.succ_eq_add_one] at Q
    exact Order.succ_injective Q
  unfold muBase
  rw [baseΩ_one,muOp,argD_eq,div]
  change ω^(iotaT stdΩ (baseΩ point) (limPart (Ω*ω+1)) +
    ↑(chi (baseΩ point) (iotaT stdΩ (baseΩ point) (limPart (Ω*ω+1)))) + (Ω*ω+1)%ω)=_
  rw [lp,iota,ch,Nat.cast_zero,add_zero,md,opow_add_one,opow_mul,E]

theorem native_point_lower_or_earlier_mismatch {R : Rows} (hR : presents (·≤2) false R) :
    muBase 1 point≤muVal R point ∨
    (nativeChainIndex 1<point ∧ muBase 1 (nativeChainIndex 1)<muVal R (nativeChainIndex 1)) := by
  by_cases H : point≤nativeChainIndex 1
  · left
    rw [point_wilken_mu]
    exact DotWilkenBridgeNativeSecondTower.nextCheck_native_second_tower hR H
  · have J : nativeChainIndex 1<point := lt_of_not_ge H
    right
    refine ⟨J,?_⟩
    have T := nativeChainIndex_one_data hR
    have E : (ω:O)^nativeChainIndex 1=nativeChainIndex 1 :=
      (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
    rw [T.2.1]
    exact HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E (J.trans point_lt_BHO)

#print axioms point_wilken_mu
#print axioms native_point_lower_or_earlier_mismatch
end
end LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerMu
