import LogicUnity.CrossRepo.DotWilkenCubeInnerRooms

/-! A signed cube-inner mark cannot fake the terminal grid in an earlier ν bar. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeInnerRead
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open AnswerCoreFirstChainThreshold
open DotWilkenCubeInnerGeometry DotWilkenCubeInnerWidths
open DotWilkenQuaternaryCubeGeometry (earlier_cube_bar_width)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ack_cap_previous)
open DotWilkenQuaternaryIntervalRepair (cubeMode cubeGrid)
open WilkenLocation (modeExp modeExp_lt)
open DotWilkenCubeInnerRooms (cubeMode_strict)
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open private one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
noncomputable section
set_option maxHeartbeats 6100000

def cubeGridExp (a δ : O) : O := ackExp a+2+δ

theorem cube_grid_def (a δ : O) : cubeGrid a δ=a*cubeGridExp a δ := rfl

theorem widthOff_le_gridOff {c δ : O} (C : c<modeExp δ) : widthOff c≤2+δ := by
  rcases lt_or_ge δ ω with D|D
  · have L : c≤δ := Order.lt_add_one_iff.1 (by simpa only [modeExp,if_pos D] using C)
    have T : δ+2=2+δ := by obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 D; exact_mod_cast Nat.add_comm n 2
    exact ((widthOff_bounds c).2.trans (add_le_add L le_rfl)).trans_eq T
  · have L : c<δ := by simpa only [modeExp,if_neg D.not_gt] using C
    rw [two_add_of_omega_le D]
    rcases lt_or_ge c ω with X|X
    · have J := isSuccLimit_omega0.add_one_lt (isSuccLimit_omega0.add_one_lt X)
      rw [add_assoc,show (1:O)+1=2 by norm_num] at J
      exact (widthOff_bounds c).2.trans (J.le.trans D)
    · rw [widthOff,if_neg X.not_gt]
      exact add_one_le_of_lt L

theorem cube_inner_earlier_width {R : Rows} (hR : presents (·≤2) false R)
    {a δ ξ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (Low : ackQ a≤muVal R a) (Small : muVal R a≤cubeMode a δ)
    (P : 0<ξ) (T : ξ<muVal R a) : nuWidth R a ξ≤cubeGrid a δ := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨u,n,J⟩ := exact_last_power P
  have Q : (ω:O)^u≤ξ := by
    rw [J]
    simpa only [mul_one] using mul_le_mul_right (one_le_iff_pos.2 (lt_add_one n).bot_lt) ((ω:O)^u)
  have B := (opow_lt_opow_iff_right one_lt_omega0).1 (Q.trans_lt (T.trans_le Small))
  have W := powerWidthIdx_mul hR AA E (Q.trans_lt T)
  rw [K] at W
  change powerCap R a u=nuWidth R a ((ω:O)^u) at W
  have Xt : ξ=(ω:O)^u*n+(ω:O)^u := J.trans (mul_add_one _ _)
  rw [Xt,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (Xt ▸ T),←W]
  rcases lt_or_ge u (ackExp a) with L|L
  · have S : (ω:O)^ackExp a<muVal R a :=
      ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le Low
    exact ((powerCap_strict hR AA E L S).le.trans_eq (ack_cap_previous hR AA E Low)).trans
      (mul_le_mul_right le_self_add a)
  · obtain ⟨e,E0⟩ := exists_add_of_le L
    have EL : e<modeExp δ := (add_lt_add_iff_left _).1 (E0.symm.trans_lt B)
    have EA : e<a := EL.trans (modeExp_lt E D)
    rw [E0,cube_power_width hR AA E e EA ((congrArg ((ω:O)^·) E0).symm.trans_lt (Q.trans_lt T)),cubeGrid,add_assoc]
    exact mul_le_mul_right ((add_le_add_iff_left _).2 (widthOff_le_gridOff EL)) a

theorem cube_inner_grid_read {R : Rows} (hR : presents (·≤2) false R)
    {a δ ξ p j : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (Low : ackQ a≤muVal R a) (Small : muVal R a≤cubeMode a δ)
    (Q : ξ≤muVal R a) (P : R 2 (nuVal R a ξ) p)
    (G : p=nuVal R a ξ+kappaVal R a*j) :
    j≤cubeGridExp a δ ∧ (j=cubeGridExp a δ→ξ=muVal R a ∧ muVal R a=cubeMode a δ) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 P
  rcases Q.lt_or_eq with NT|T
  · have J : j<cubeGridExp a δ := by
      rcases eq_zero_or_pos ξ with rfl|XP
      · have Z := lh2_nuVal_zero hR a1 AA ai
        have Y := (isLhK_two_lh2_of_mem_compI hR AA (nuVal_mem_nuSet hR a1 AA ai NT.le).1).2 _ P
        have G' := G
        rw [nuVal_zero hR a1 AA ai] at G'
        rw [Z,G'] at Y
        have Eq : j=0 := nonpos_iff_eq_zero.1 ((mul_le_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
          ((add_le_add_iff_left _).1 (by rw [mul_zero,add_zero]; exact Y)))
        rw [Eq]
        exact (lt_add_of_pos_right _ (by norm_num : (0:O)<2)).bot_lt.trans_le le_self_add
      · have U := PB.1
        rw [blockJBar,if_pos NT,←nuWidth_endpoint hR AA E NT] at U
        have W := cube_inner_earlier_width hR AH E D Low Small XP NT
        have Z := U.2.trans_le ((add_le_add_iff_left _).2 W)
        rw [G,K,cube_grid_def] at Z
        exact (mul_lt_mul_iff_right₀ a1.pos).1 ((add_lt_add_iff_left _).1 Z)
    exact ⟨J.le,fun Z=>(J.ne Z).elim⟩
  obtain ⟨u,UP,M⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have Lo : ackExp a+1≤u := F.le_iff_le.1 (Low.trans_eq M)
  have Hi : u≤ackExp a+modeExp δ := F.le_iff_le.1 (M.symm.trans_le Small)
  obtain ⟨e,U⟩ := exists_add_of_le ((le_self_add : ackExp a≤ackExp a+1).trans Lo)
  have L : 1≤e := (add_le_add_iff_left _).1 (Lo.trans_eq U)
  let d := e-1
  have Y : modeExp d=e := (one_add_eq_modeExp d).symm.trans (Ordinal.add_sub_cancel_of_le L)
  have Me : muVal R a=cubeMode a d := M.trans (congrArg ((ω:O)^·) (U.trans
    (congrArg (ackExp a+·) Y.symm)))
  have DA : d≤δ := (cubeMode_strict a).le_iff_le.1 (Me.symm.trans_le Small)
  obtain ⟨r,R0,W⟩ := cube_inner_terminal hR AH E (DA.trans_lt D) Me
  have W0 : lhVal a=v+a*cubeGridExp a d+r := by
    rw [W,cubeCrest,cube_grid_def,←Me,←T]
  have P' : p≤lhVal a := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,PB.1⟩).2
  have B : p<v+a*(cubeGridExp a d+1) := P'.trans_lt
    (W0.trans_lt (by rw [mul_add_one,←add_assoc]; exact (add_lt_add_iff_left _).2 R0))
  rw [G,K] at B
  have J := Order.lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ a1.pos).1 ((add_lt_add_iff_left _).1 B))
  refine ⟨J.trans ((add_le_add_iff_left _).2 DA),?_⟩
  intro Z
  have DD : δ≤d := (add_le_add_iff_left _).1 (Z.symm.trans_le J)
  exact ⟨T,(DA.antisymm DD) ▸ Me⟩

#print axioms cube_inner_earlier_width
#print axioms cube_inner_grid_read
end
end LogicUnity.CrossRepo.DotWilkenCubeInnerRead

