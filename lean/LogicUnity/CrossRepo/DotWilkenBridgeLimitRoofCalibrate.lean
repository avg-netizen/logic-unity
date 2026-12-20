import LogicUnity.CrossRepo.DotWilkenBridgeLimitRoofNormalize

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitRoofCalibrate
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RnSerialCalibration (rows2_rows1)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeCycleLimitAssembly (nu_limit_power)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeFirstOrdinaryLimitFull
open DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open DotWilkenBridgeLeastPureTail (Tail4 exact_power_tail_lower)
open DotWilkenBridgePureLimitTail (grid_root_pure_limit_tail_gate)
open DotWilkenBridgePacketDescent (LocalIso no_proper_three_chain_below_native_first_host)
open DotWilkenBridgeLimitRoofHead DotWilkenBridgeLimitRoofNormalize
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open Wilken2021 (IsEps one_lt_of_eps)
open private finite_native_logend omega_native_logend from
  LogicUnity.CrossRepo.DotWilkenBridgeFirstOrdinaryLimitFull
noncomputable section
set_option maxHeartbeats 2800000

theorem exact_cycle_grid_roof_after_four_points {R : Rows} (hR : presents (·≤2) false R)
    {a x y z s e : O} (AB : a<FirstChartBeyondCycle R) (E : IsEps a)
    (C : x∈CompI R a) (D : kappaVal R a∣x) (T : RoofTail R x y z s e) :
    ExactCycle R a ∧ Room R a 2 := by
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Lo := (grid_root_pure_limit_tail_gate hR aA E).2 ⟨x,C,D,y,z,s,T.1⟩
  have M : muVal R a=idx a := Lo.antisymm' (le_of_not_gt fun U=>
    AB.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨aA,E,U⟩))
  have Kx := (RnKappaIndex.laws hR).between (kappaVal_spec hR aA).2.1.1 C.1 C.2
  have wall := (kappaVal_spec hR aA).2.1.2 ((RnKappaIndex.laws hR).trans Kx T.2.2)
  have U := exact_power_tail_lower hR aA E M C D T.1
  rw [M,K] at U
  have L := (Order.add_one_le_of_lt (U.trans_lt T.2.1)).trans wall
  have twoa : (2:O)<a :=
    (natCast_lt_omega0 2).trans_le (Wilken2021.omega0_le_of_opow_self E)
  rw [add_assoc,one_add_one_eq_two] at L
  exact ⟨⟨AB,E,M.trans (idx_power E)⟩,twoa,by simpa only [offset,←add_assoc] using L⟩

theorem no_room_two_before_first_ordinary_limit {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (L : a<G ω) (C : ExactCycle R a) :
    ¬Room R a 2 := by
  obtain ⟨B,E,M⟩ := C
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  obtain ⟨i,J⟩ := first_limit_ordinary_no_extras hR a L AH E M
  have iω := G_normal.strictMono.lt_iff_lt.1 (J.trans_lt L)
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 iω
  subst a
  intro RM
  obtain ⟨K,_,_,W⟩ := ordinary_full_nu_and_actual_wall_formula hR (natCast_lt_omega0 n).le
  rw [finite_native_logend,lhVal_zero,add_zero] at W
  have I : idx (G (n:O))≤muVal R (G (n:O)) := ((idx_power E).trans M.symm).le
  have V := nu_limit_power hR aA E K I
  have P := RM.2
  rw [V,offset,←add_assoc,W,add_le_add_iff_left] at P
  exact one_lt_two.not_ge P

theorem first_ordinary_limit_has_room_two {R : Rows} (hR : presents (·≤2) false R) :
    Room R (G ω) 2 := by
  obtain ⟨B,E,M⟩ := ordinary_mu_through_first_limit hR (i:=ω) le_rfl
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  obtain ⟨K,_,_,W⟩ := ordinary_full_nu_and_actual_wall_formula hR (i:=ω) le_rfl
  have I : idx (G ω)≤muVal R (G ω) := ((idx_power E).trans M.symm).le
  have V := nu_limit_power hR aA E K I
  rw [omega_native_logend,lhVal_one,one_add_one_eq_two] at W
  exact ⟨(natCast_lt_omega0 2).trans_le (Wilken2021.omega0_le_of_opow_self E),
    by rw [V,W,offset,←add_assoc]⟩

theorem first_ordinary_limit_has_physical_head {R : Rows} (hR : presents (·≤2) false R) :
    LimitHead R 0 (lhVal (G ω)) := by
  have RM := first_ordinary_limit_has_room_two hR
  obtain ⟨B,E,M⟩ := ordinary_mu_through_first_limit hR (i:=ω) le_rfl
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  obtain ⟨K,_,_,W⟩ := ordinary_full_nu_and_actual_wall_formula hR (i:=ω) le_rfl
  have I : idx (G ω)≤muVal R (G ω) := ((idx_power E).trans M.symm).le
  have V := nu_limit_power hR aA E K I
  have Q := room_two_supplies_genuine_roof_head hR ⟨B,E,M⟩ RM
  rw [omega_native_logend,lhVal_one,one_add_one_eq_two] at W
  have Eq : nuVal R (G ω) (idx (G ω))+offset (G ω) 2=lhVal (G ω) := by
    rw [V,offset,←add_assoc,W]
  exact Eq ▸ Q

/-- The original first cell at any bounded occurrence admits a translated
positive interval of length at least the first ordinary limit. -/
theorem roof_tail_transfers_first_cell {R : Rows} (hR : presents (·≤2) false R)
    {x y z s e : O} (B : e<FirstChartBeyondCycle R) (T : RoofTail R x y z s e) :
    x+G ω≤y ∧ ∀ p q : O,0<p → p≤q → q<G ω →
      (R 1 (x+p) (x+q) ↔ R 1 p q) ∧ (R 2 (x+p) (x+q) ↔ R 2 p q) := by
  obtain ⟨a,AB,E,d,DX,L,C,D,EL,EW⟩ := normalize_roof_tail hR e B T
  have T' := roofTail_map (f:=fun t : O=>t-d) T L
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨AC,RM⟩ := exact_cycle_grid_roof_after_four_points hR AB E C D T'
  have aL : G ω≤a := le_of_not_gt fun J=>no_room_two_before_first_ordinary_limit hR J AC RM
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨i,I,Bar⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 C
  have S := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨Bar,D⟩
  have V : nuVal R a i=x-d := (in_bar_lower Bar).antisymm (le_of_not_gt fun J=>
    no_proper_three_chain_below_native_first_host hR
      ((T'.1.2.1.trans (T'.1.2.2.1.trans T'.2.1)).trans_le EL |>.trans
        (B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)))
      J T'.1.1 S T'.1.2.2.2.1)
  have Y := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 (V.symm ▸ T'.1.2.2.2.1)).2
  obtain ⟨j,J⟩ := D
  obtain ⟨k,W⟩ := Y
  have JK := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR aA E).pos).1
    (J.symm.trans_lt (T'.1.1.trans_eq W))
  have Q : x-d+a≤y-d := by
    conv_lhs => rw [J]
    have Kx : kappaVal R a*j+a=kappaVal R a*(j+1) := by rw [mul_add_one,K]
    rw [Kx,W]
    exact (isNormal_mul_right (native_kappa_gt_one hR aA E).pos).monotone (Order.add_one_le_of_lt JK)
  have xe := T.1.1.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1))
  have X := Ordinal.add_sub_cancel_of_le DX
  have YY := Ordinal.add_sub_cancel_of_le (DX.trans T.1.1.le)
  have ax : x+a≤y := by
    have Z := (add_le_add_iff_left d).2 Q
    rwa [←add_assoc,X,YY] at Z
  refine ⟨(add_le_add_iff_left _).2 aL |>.trans ax,?_⟩
  intro p q P PQ QG
  have Qa := QG.trans_le aL
  have Xp : x≤x+p := le_self_add
  have Xq : x≤x+q := le_self_add
  have Pe : x+p≤e :=
    ((add_lt_add_iff_left _).2 (PQ.trans_lt Qa)).le.trans (ax.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1)).le)
  have Qe : x+q≤e :=
    ((add_lt_add_iff_left _).2 Qa).le.trans (ax.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1)).le)
  have shift (t : O) : (x+t)-d=(x-d)+t := by
    have Z := Ordinal.add_sub_cancel_of_le (DX.trans (le_self_add (a:=x) (b:=t)))
    have V : d+((x+t)-d)=d+((x-d)+t) := by rw [Z,←add_assoc,X]
    exact ((add_le_add_iff_left d).1 V.le).antisymm ((add_le_add_iff_left d).1 V.ge)
  have Native := smallInterval_recurrence hR a1 aA ai j p q P PQ (Qa.le.trans_eq K.symm)
  rw [←J] at Native
  obtain ⟨_,E1,E2⟩ := L (x+p) (x+q) Xp Pe Xq Qe
  dsimp only at E1 E2
  rw [shift p,shift q] at E1 E2
  exact ⟨E1.symm.trans Native.1,E2.symm.trans Native.2⟩

#print axioms exact_cycle_grid_roof_after_four_points
#print axioms no_room_two_before_first_ordinary_limit
#print axioms first_ordinary_limit_has_physical_head
#print axioms roof_tail_transfers_first_cell
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitRoofCalibrate
