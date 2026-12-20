import LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
import LogicUnity.CrossRepo.DotWilkenBridgeLeastNativeRoomWall
import LogicUnity.CrossRepo.DotWilkenBridgeNativeWallCoordinate

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeResidualUsesEarlierWall
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit room_by_omega_index)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeBeforeFirstRestartBranch
open private i_lt_G_before_fixed from LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeNativeWallCoordinate DotWilkenBridgeLeastNativeRoomWall
open DotWilkenBridgeRestartResidualSeed
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 1700000

theorem ordinary_cycle_wall_residual_is_earlier_wall {R : Rows}
    (hR : presents (·≤2) false R) {a : O}
    (B : a<FirstChartBeyondCycle R) (E : IsEps a) (T : muVal R a=a^ω) :
    ∃ x<a, 0<lhVal x ∧ lhVal a=a^ω+a*(a*ω+1)+lhVal x ∧
      ∀ r, Room R a r ↔ r≤lhVal x := by
  have aH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have M : idx a=muVal R a := (idx_power E).trans T.symm
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  let v := nuVal R a (idx a)
  let w := v+a*(a*ω+1)
  have V : v=a^ω := nu_limit_power hR aA E K M.le
  have Lower : w+1≤lhVal a := by
    simpa only [offset,w,add_assoc] using (room_of_one hR aA E K M.le).2
  have vL := (nuVal_mem_nuSet hR a1 aA ai M.le).1.2
  have Upper : lhVal a<w+a := by
    by_contra! H
    have Eq : liftChart R a v (a*(a*ω+2))=w+a := by
      rw [←add_zero (a*(a*ω+2)),lift_mul_add ap,kappaVal_zero hR,add_zero,K]
      change v+a*(a*ω+2)=v+a*(a*ω+1)+a
      rw [show a*ω+2=(a*ω+1)+1 by rw [add_assoc,one_add_one_eq_two],mul_add_one,add_assoc]
    rw [←Eq] at H
    have D := (chart_adjunction hR aA E vL).1 H
    have S := (terminalCap_cycle_limit_exact_bounds hR aA E M).2
    change a*(a*ω+2)≤lowerChart R a (nuVal R a (idx a)) (lhVal a) at D
    exact S.not_ge D
  obtain ⟨q,x,xa,Wh⟩ := lhVal_decomp_mul_add_lhVal hR ap aA
  rw [K] at Wh
  have xl : lhVal x<a := (lhVal_lt_kappaVal_of_lt hR xa aA).trans_eq K
  have wd : a∣w := dvd_add (K ▸ (nuVal_mem_nuSet hR a1 aA ai M.le).2.1)
    (dvd_mul_right _ _)
  obtain ⟨j,J⟩ := wd
  have D : lhVal a/a=j := division_cell_exact ap (by rw [←J]; exact le_self_add.trans Lower)
    (by rw [mul_add_one,←J]; exact Upper)
  have D' : lhVal a/a=q := by rw [Wh,Ordinal.mul_add_div _ ap.ne',
    Ordinal.div_eq_zero_of_lt xl,add_zero]
  have Eq : lhVal a=w+lhVal x := by rw [J,←D,D',←Wh]
  have xpos : 0<lhVal x := by
    have Z : w<w+lhVal x := ((lt_add_one w).trans_le Lower).trans_eq Eq
    exact (add_lt_add_iff_left w).1 (by simpa only [add_zero] using Z)
  refine ⟨x,xa,xpos,?_,?_⟩
  · rw [Eq]; change (v+a*(a*ω+1))+lhVal x=_; rw [V]
  ·
    intro r
    rw [Room,offset,←add_assoc,Eq]
    change (r<a ∧ w+r≤w+lhVal x) ↔ r≤lhVal x
    rw [add_le_add_iff_left]
    exact ⟨And.right,fun U=>⟨U.trans_lt xl,U⟩⟩


theorem room_at_native_root_iff_room_at_native_wall {R : Rows}
    (hR : presents (·≤2) false R) {a x : O}
    (B : a<FirstChartBeyondCycle R) (E : IsEps a)
    (T : muVal R a=a^ω) (xp : 0<x) (xa : x<a) :
    Room R a (kappaVal R x) ↔ Room R a (lhVal x) := by
  have aH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have M : idx a=muVal R a := (idx_power E).trans T.symm
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  constructor
  · intro S
    have xA := xa.trans aA
    have lxa := (lhVal_lt_kappaVal_of_lt hR xa aA).trans_eq K
    let v := nuVal R a (idx a)
    let w := v+a*(a*ω+1)
    have vD := (nuVal_mem_nuSet hR a1 aA ai M.le).2.1
    have wd : a∣w := dvd_add (K ▸ vD) (dvd_mul_right _ _)
    obtain ⟨j,J⟩ := wd
    have J' : w=kappaVal R a*j := K.symm ▸ J
    have kL := kappaVal_le_lhVal hR xA
    have R0 : R 1 (kappaVal R x) (lhVal x) := (kappaVal_spec hR xA).2.1.1
    have R1 : R 1 (w+kappaVal R x) (w+lhVal x) := by
      rw [J']
      exact (smallInterval_recurrence hR a1 aA ai j _ _ (xp.trans_le (le_kappaVal hR xA))
        kL (lxa.le.trans_eq K.symm)).1.2 R0
    have V : a≤v := K.symm.trans_le (nuVal_mem_nuSet hR a1 aA ai M.le).1.1
    have lo : a≤w+kappaVal R x := V.trans (le_self_add.trans le_self_add)
    have hi : w+kappaVal R x≤lhVal a := by simpa only [offset,w,add_assoc] using S.2
    have base : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
    rw [K] at base
    have R2 : R 1 a (w+kappaVal R x) := (RnKappaIndex.laws hR).between
      base lo hi
    have R3 := (RnKappaIndex.laws hR).trans R2 R1
    have R4 : R 1 (kappaVal R a) (w+lhVal x) := K.symm ▸ R3
    exact ⟨lxa,by simpa only [offset,w,add_assoc] using (kappaVal_spec hR aA).2.1.2 R4⟩
  · intro S
    have xA := xa.trans aA
    have U := kappaVal_le_lhVal hR xA
    exact ⟨U.trans_lt S.1,(add_le_add_right (add_le_add_right U _) _).trans S.2⟩


theorem least_room_host_of_root_eq_wall {R : Rows}
    (hR : presents (·≤2) false R) {x : O} (xp : 0<x) (X : x<FirstChartBeyondCycle R) :
    leastRoomHost R (kappaVal R x)=leastRoomHost R (lhVal x) := by
  have bA := (firstChartBeyondCycle_spec hR).1.1
  have xA := X.trans bA
  have K := (firstChartBeyondCycle_is_native_wall hR).1
  have L : lhVal x<FirstChartBeyondCycle R :=
    (lhVal_lt_kappaVal_of_lt hR X bA).trans_eq K
  have Q := (kappaVal_le_lhVal hR xA).trans_lt L
  obtain ⟨a,ma⟩ := least_room_host hR Q
  obtain ⟨b,mb⟩ := least_room_host hR L
  change ExactCycleRoom R (kappaVal R x) _ at a
  change ExactCycleRoom R (lhVal x) _ at b
  have xa := (le_kappaVal hR xA).trans_lt a.2.2.2.1
  have xb := ((le_kappaVal hR xA).trans (kappaVal_le_lhVal hR xA)).trans_lt b.2.2.2.1
  exact (ma ⟨b.1,b.2.1,b.2.2.1,(room_at_native_root_iff_room_at_native_wall
    hR b.1 b.2.1 b.2.2.1 xp xb).2 b.2.2.2⟩).antisymm
    (mb ⟨a.1,a.2.1,a.2.2.1,(room_at_native_root_iff_room_at_native_wall
      hR a.1 a.2.1 a.2.2.1 xp xa).1 a.2.2.2⟩)

theorem least_native_wall_room_le_branch_at_root_power {R : Rows}
    (hR : presents (·≤2) false R) {x : O} (xp : 0<x) (X : x<FirstChartBeyondCycle R) :
    leastRoomHost R (lhVal x) ≤ G ((ω:O)^(kappaVal R x)) := by
  let i := (ω:O)^(kappaVal R x)
  let a := G i
  have bA := (firstChartBeyondCycle_spec hR).1.1
  have xA := X.trans bA
  have K := (firstChartBeyondCycle_is_native_wall hR).1
  have L : lhVal x<FirstChartBeyondCycle R :=
    (lhVal_lt_kappaVal_of_lt hR X bA).trans_eq K
  obtain ⟨b,M⟩ := least_room_host hR L
  change ExactCycleRoom R (lhVal x) _ at b
  by_cases A' : a<FirstChartBeyondCycle R
  · have H := A'.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
    have Eq := exact_mu_along_G_below_first_native_restart hR i A'
    have ap : a<point := A'.trans_le (DotWilkenBridgeFirstRestartUpper.first_native_restart_le_point hR)
    have Ea := G_eps i
    have T : muVal R a=a^ω := Eq.trans (ordinary_G_branch_cycle_limit_wilken ap)
    have ix : i<a := i_lt_G_before_fixed ap
    have X' : kappaVal R x<a := ((isNormal_opow one_lt_omega0).strictMono.le_apply).trans_lt ix
    have U := room_by_omega_index hR G G_normal G_eps (G_admits_limit hR)
      (kappaVal R x) i X' H.le dvd_rfl (fun _=>opow_pos _ omega0_pos)
    have R := (room_at_native_root_iff_room_at_native_wall hR A' Ea T xp
      ((le_kappaVal hR xA).trans_lt X')).1 U
    exact M ⟨A',Ea,T,R⟩
  · exact b.1.le.trans (le_of_not_gt A')

#print axioms ordinary_cycle_wall_residual_is_earlier_wall
#print axioms room_at_native_root_iff_room_at_native_wall
#print axioms least_room_host_of_root_eq_wall
#print axioms least_native_wall_room_le_branch_at_root_power
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeResidualUsesEarlierWall
