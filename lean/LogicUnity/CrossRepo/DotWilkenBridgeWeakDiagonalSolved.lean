import LogicUnity.CrossRepo.DotWilkenBridgeWeakDiagonalBootstrap
import LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact

namespace LogicUnity.CrossRepo.DotWilkenBridgeWeakDiagonalSolved
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeWeakDiagonalBootstrap
open DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal G_admits_limit)
open DotWilkenBridgeNativeCycleLimitRoom (idx_power)
open DotWilkenBridgeMixedRoomReduction
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapExact DotWilkenBridgeRankedCapRaw
open WilkenBridgeGeneralRoomClimbing (sec_omega_succ_second_tower)
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSuccZero_eq_V secOmegaSucc_lt_svo)
open private omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open HeightThetaSvo hiding O
open DotWilkenHeight Wilken2021W22Witness
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open RnTernaryVeblen
open FiniteArityVeblen
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 4500000

theorem arithmetic_diagonal_eq_derivative_zero :
    secOmegaSuccZero=deriv (fun α=>veblenWith G α 0) 0 := by
  have H : Sec 1 RnTernaryVeblen.F (ω+1)=deriv (fun α=>veblenWith G α 0) := by
    rw [sec_eq_rangeHierarchy,LogicUnity.Lanes.AstraA6.rangeHierarchy_succ,←sec_eq_rangeHierarchy]
    rfl
  exact congrFun H 0

theorem arithmetic_before_diagonal_is_proper :
    ∀ δ<secOmegaSuccZero,δ<veblenWith G δ 0 := by
  have N : IsNormal (fun α=>veblenWith G α 0) :=
    isNormal_veblenWith_zero G_normal (admissible_epsilon (G_eps 0)).1.pos
  intro δ DH
  have L : δ≤veblenWith G δ 0 := N.strictMono.id_le δ
  refine L.lt_of_ne fun J=>?_ 
  obtain ⟨i,I⟩ := (mem_range_deriv N).2 J.symm
  have U := ((isNormal_deriv _).monotone (zero_le : (0:O) ≤ i)).trans_eq I
  exact DH.not_ge (arithmetic_diagonal_eq_derivative_zero.trans_le U)

theorem arithmetic_diagonal_below_native_host :
    secOmegaSuccZero<nativeChainIndex 1 := by
  rw [HeightChainUpper.host,towerID_eq_thetaSup,secOmegaSuccZero_eq_V]
  have S := secOmegaSucc_lt_svo (η:=0) (omega0_pos.trans omega_lt_svo)
  exact S.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem arithmetic_diagonal_eps : IsEps secOmegaSuccZero := by
  have N : IsNormal (fun α=>veblenWith G α 0) :=
    isNormal_veblenWith_zero G_normal (admissible_epsilon (G_eps 0)).1.pos
  have E : veblenWith G secOmegaSuccZero 0=secOmegaSuccZero := by
    rw [arithmetic_diagonal_eq_derivative_zero]
    exact deriv_fp N 0
  exact (congrArg ((ω:O)^·) E.symm).trans
    ((WilkenBridgeGeneralRoomClimbing.veblen_G_eps secOmegaSuccZero 0).trans E)

theorem actual_weak_order_through_first_diagonal {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ b^(ω+1)≤muVal R b} secOmegaSuccZero ∧
      ∀ b≤secOmegaSuccZero,WeakCycle R b ↔ b∈Set.range G := by
  have SH := arithmetic_diagonal_below_native_host
  have SE := arithmetic_diagonal_eps
  have SM := sec_omega_succ_second_tower hR 0 SH.le
  let P := {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ b^(ω+1)≤muVal R b}
  let T := sInf P
  have M : IsLeast P T := isLeast_csInf ⟨secOmegaSuccZero,SH.le,SE,SM⟩
  have TS : T≤secOmegaSuccZero := M.2 ⟨SH.le,SE,SM⟩
  have TH' := TS.trans_lt SH
  obtain ⟨TH,TE,TM⟩ := M.1
  have t1 := one_lt_of_eps TE
  have TW : WeakCycle R T := ⟨TH,TE,((isNormal_opow t1).monotone (lt_add_one ω).le).trans TM⟩
  obtain ⟨j,_,⟨e⟩⟩ := exists_weak_cycle_order R T
  have Native (b : O) (A : b≤T) (W : WeakCycle R b) : b∈Set.range G := by
    let q : WeakCycleUpTo R T := ⟨b,A,W⟩
    have Z := (first_diagonal_host_weak_branch_and_seeds hR TH' TW
      (fun b BT E M0=>BT.not_ge (M.2 ⟨BT.le.trans TH,E,M0⟩)) e q).1
    exact ⟨(e q).1,Z.symm⟩
  have Weak (b : O) (B : b≤T) : WeakCycle R b ↔ b∈Set.range G := by
    refine ⟨Native b B,?_⟩
    rintro ⟨i,rfl⟩
    have AH := B.trans TH
    exact ⟨AH,G_eps i,(idx_power (G_eps i)).symm.trans_le (G_admits_limit hR i AH)⟩
  have Eq : T=secOmegaSuccZero := TS.eq_of_not_lt fun Early=>by
    have L := NativeMuFirstLevel.eps_limit TE t1.pos
    have Pow : (ω:O)^(T*ω+T)=T^(ω+1) := by
      rw [←mul_add_one,opow_mul,show (ω:O)^T=T from TE]
    have F : T∈Set.range (veblenWith G T) := by
      apply (mem_range_veblenWith G_normal t1.pos.ne').2
      intro δ DT
      have DT1 := L.add_one_lt DT
      have M0 : MixedHost R (δ+1) T := by
        refine ⟨DT1,TH,TE,?_⟩
        exact ((isNormal_opow one_lt_omega0).monotone
          ((add_le_add_iff_left (T*ω)).2 DT1.le)).trans (Pow.trans_le TM)
      exact (mixed_veblen_range_succ_iff_fixed δ T).1
        ((weak_order_exact_suffices_for_all_mixed_coefficients hR TH Weak arithmetic_before_diagonal_is_proper
          (δ+1) (DT1.trans Early) T le_rfl).1 M0)
    obtain ⟨i,I⟩ := F
    have Lw : veblenWith G T 0≤T := ((isNormal_veblenWith G_normal T).monotone zero_le).trans_eq I
    exact (arithmetic_before_diagonal_is_proper T Early).not_ge Lw
  exact ⟨Eq ▸ M,Eq ▸ Weak⟩

#print axioms arithmetic_diagonal_eq_derivative_zero
#print axioms arithmetic_before_diagonal_is_proper
#print axioms arithmetic_diagonal_below_native_host
#print axioms actual_weak_order_through_first_diagonal
end
end LogicUnity.CrossRepo.DotWilkenBridgeWeakDiagonalSolved
