import LogicUnity.CrossRepo.DotWilkenBridgePairedFanLandmarks
import LogicUnity.CrossRepo.DotWilkenBridgeGammaTracking

namespace LogicUnity.CrossRepo.DotWilkenBridgePairedGammaFan
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgeFirstHostFanSupremum DotWilkenBridgeExactNativeGridFanCut DotWilkenBridgeExactRelativeGridFan
open DotWilkenBridgePairedFanLandmarks DotWilkenBridgeBHOArithmeticDonors
open RnTernaryVeblen (sec sec_one_eq_gamma gamma0_lt_phiOmega00 phiOmega00_le_valueIndex_chain2)
noncomputable section
set_option maxHeartbeats 1350000

theorem first_paired_arithmetic_base_is_gamma : donor 2=(Γ₀:O) := by
  have A1 : arg 1=Ω := by
    rw [arg,bigTheta_top (by decide : ¬1+1<2),Function.iterate_one,theta_zero (by decide : 1<2) stdLadder]
  have A2 : arg 2=Ω^(2:O) := by
    have F : arg 2=theta stdΩ 2 1 (arg 1) := by
      change arg (1+1)=_
      rw [arg,arg,bigTheta_top (by decide : ¬1+1<2),bigTheta_top (by decide : ¬1+1<2),Function.iterate_succ_apply']
    rw [F,A1]
    simpa only [Nat.cast_one,one_mul,mul_one,show (1 : Nat)+1=2 from rfl,Nat.cast_two] using
      HeightThetaSvo.theta_std_two_one_mul_nat 1
  change bigTheta stdΩ 2 2 0=_
  rw [bigTheta_of_lt (by decide : 0+1<2),show bigTheta stdΩ 2 2 (0+1)=arg 2 from rfl,A2]
  have T := HeightStopsTernaryVeblen.theta_std_two_zero_opow_two_mul_nat 0
  simpa only [Nat.zero_add,Nat.cast_one,mul_one,sec_one_eq_gamma] using T

theorem first_paired_native_base_is_gamma {R : Rows} (hR : presents (·≤2) false R) :
    fanIndex R 1=(Γ₀:O) := by
  have E := RnGammaZero.omega0_opow_gamma0
  have gH := gamma0_lt_phiOmega00.trans_le phiOmega00_le_valueIndex_chain2
  have gA := gH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR gH.le E
  have F : GridFanHere R (Γ₀:O) 0 := (native_grid_fan_exact_cut hR gA E K 0).2 (by
    have N := DotWilkenBridgeGammaTracking.gamma_mu_exact hR
    rw [N,show rootPower (Γ₀:O) 0=(Γ₀:O) from rfl,E,opow_add_one,E])
  obtain ⟨ξ,X,l,len,G,Y⟩ := F
  have P : FanHost R 1 (Γ₀:O) := ⟨gA,E,ξ,X,l,len,G,fun x hx=>
    ⟨_,Y x hx,(Ordinal.add_sub_cancel _ _).symm⟩⟩
  obtain ⟨M,aH⟩ := minimum_fan_host hR 1
  refine (M.2 P).antisymm ?_
  by_contra! L
  let a := fanIndex R 1
  have A' : a<A := M.1.1
  have Ae : (ω:O)^a=a := M.1.2.1
  have Ka := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le Ae
  have S : GridFanHere R a 0 := by
    obtain ⟨i,I,l,len,C,F⟩ := M.1.2.2
    exact ⟨i,I,l,len,C,fun x hx=>by
      obtain ⟨y,hy,rfl⟩ := F x hx
      rw [Ordinal.add_sub_cancel_of_le (DotWilkenBridgeNativeCellFold.in_bar_lower hy)]
      exact hy⟩
  obtain ⟨i,I,Ls,Le,C,Fp⟩ := S
  have two : ∃ x y,Ls=[x,y] := by
    cases Ls with
    | nil => simp at Le
    | cons x l =>
      cases l with
      | nil => simp at Le
      | cons y l =>
        have N : l=[] := List.length_eq_zero_iff.1 (by simp only [List.length_cons] at Le; omega)
        exact ⟨x,y,by rw [N]⟩
  obtain ⟨x,y,rfl⟩ := two
  have xy := (List.pairwise_cons.1 C.1).1 y (by simp)
  have xc := C.2 x (by simp)
  have yc := C.2 y (by simp)
  obtain ⟨u,U⟩ := xc.2
  obtain ⟨w,W⟩ := yc.2
  let v := nuVal R a i
  obtain ⟨a1,ai⟩ := admissible_epsilon Ae
  have V := (nuVal_mem_nuSet hR a1 A' ai I).2.1
  have r2 (z : O) (hz : z∈[x,y]) : R 2 v (v+z) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 A' ai I).2
      ⟨Fp z hz,dvd_add V (Ka.symm ▸ (C.2 z hz).2)⟩
  have up : 0<u := pos_iff_ne_zero.2 (fun e=>xc.1.ne' (by rw [U,e,mul_zero]))
  have T : v+kappaVal R a*w+0∈blockJBar R a i := by rw [Ka,add_zero,←W]; exact Fp y (by simp)
  have R1 := (native_grid_to_residual hR A' Ae I (i:=u) (j:=w) (s:=0) up
    (by rw [Ka]; exact a1.pos) T).1.2
  rw [show kIndex (0:O)=0 from by simpa using kIndex_nat 0,add_zero,←U,←W] at R1
  rw [Ka,←U,←W,add_zero] at R1
  have G := RnGammaZero.gamma0_le_g0 hR (lt_add_of_pos_right v xc.1)
    ((add_lt_add_iff_left v).2 xy.1) (r2 x (by simp)) (R1 xy.2) (r2 y (by simp))
  have vL := (nuVal_mem_nuSet hR a1 A' ai I).1.2
  have lt := lhVal_lt_kappaVal_of_lt hR L gA
  rw [K] at lt
  exact (vL.trans_lt lt).not_ge G

#print axioms first_paired_arithmetic_base_is_gamma
#print axioms first_paired_native_base_is_gamma
end
end LogicUnity.CrossRepo.DotWilkenBridgePairedGammaFan
