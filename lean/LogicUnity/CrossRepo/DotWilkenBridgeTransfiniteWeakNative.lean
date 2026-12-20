import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakOrder
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNativeWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakNative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomClassification
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeWeakCycleRoomOrder DotWilkenBridgeTransfiniteWeakOrder
open DotWilkenBridgeHighStarts
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2200000

theorem strict_at_G_iff_fixed {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (I : i≤secondCoefficientPoint) :
    (G i)^ω<muVal R (G i) ↔ i=G i := by
  let j : Set.Iio (secondCoefficientPoint+1) := ⟨i,Order.lt_add_one_iff.2 I⟩
  let e := G_weak_cycle_order hR
  have H := weak_cycle_strict_iff_position_eq_base hR e.symm (e j)
  rw [e.symm_apply_apply] at H
  exact H

theorem exact_weak_cycle_native_wall {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (I : i≤secondCoefficientPoint) (P : i<G i) :
    let a := G i
    let d := RnWilken2006Veblen.logend i
    muVal R a=a^ω ∧ d<a ∧ lhVal a=a^ω+a*(a*ω+1)+(1+lhVal d) := by
  let a := G i
  let j : Set.Iio (secondCoefficientPoint+1) := ⟨i,Order.lt_add_one_iff.2 I⟩
  let e := G_weak_cycle_order hR
  let b := e j
  have BE : b.1=a := rfl
  have EI : (e.symm b).1=i := by dsimp only [b]; rw [e.symm_apply_apply]
  let d := RnWilken2006Veblen.logend i
  obtain ⟨BH,E,T⟩ := G_weak_through_second_coefficient hR I
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have M := (le_of_not_gt fun X=>(P.ne ((strict_at_G_iff_fixed hR I).1 X))).antisymm T
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  have D : d<a := (RnWilken2006Veblen.logend_le_self i).trans_lt P
  have b1 := one_lt_of_eps E
  have Lim := NativeMuFirstLevel.eps_limit E b1.pos
  have D0 : 1+d<a := (principal_of_eps E) b1 D
  have D1 : 1+(d+1)<a := by rw [←add_assoc]; exact Lim.add_one_lt D0
  have iff (η : O) (L : 1+η<a) : Room R a (kappaVal R (1+η)) ↔ η≤d := by
    change Room R b.1 (kappaVal R (1+η)) ↔ η≤d
    rw [weak_cycle_room_iff_position_divisibility hR e.symm η b L,EI,
      RnWilken2006Veblen.le_logend_iff]
    rcases eq_zero_or_pos η with rfl|L
    · simp
    · simp only [L.ne',false_or]
      exact ⟨fun ⟨Q,W⟩=>⟨W,fun _=>Q⟩,fun ⟨W,Q⟩=>⟨Q L,W⟩⟩
  have Lo := (weak_cycle_room_at_root_iff_room_at_wall hR BH E T
    (zero_lt_one.trans_le le_self_add) D0).1 ((iff d D0).2 le_rfl)
  have Hi : lhVal a≤crest R a+lhVal (1+d) := le_of_not_gt fun N=>by
    have P0 : crest R a+(lhVal (1+d)+1)≤lhVal a := by
      rw [←add_assoc]; exact add_one_le_of_lt N
    have X : (1:O)+(d+1)=(1+d)+1 := by rw [add_assoc]
    have E0 := kappaVal_succ hR ((X.symm.trans_lt D1).trans bA)
    have Q : Room R a (kappaVal R (1+(d+1))) := by
      refine ⟨(kappaVal_strictMono hR D1 bA).trans_eq K,?_⟩
      rw [X,E0]
      simpa only [crest,offset,add_zero,add_assoc] using P0
    exact (lt_add_one d).not_ge ((iff (d+1) D1).1 Q)
  have W : lhVal a=crest R a+lhVal (1+d) :=
    Hi.antisymm (by simpa only [crest,offset,add_zero,add_assoc] using Lo.2)
  have Pow := idx_power E
  have Nu := nuVal_power_exact_through_first_cycles hR bA E
    (le_rfl : a*ω≤a*ω) (mul_pos b1.pos omega0_pos) (Pow.trans_le T)
  change (ω:O)^(a*ω)=a^ω at Pow
  rw [K,Pow] at Nu
  have Abs : a*a^ω=a^ω := by
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
  have Eq : nuVal R a (idx a)=a^ω := by rw [idx_power E]; exact Nu.trans Abs
  rw [crest,offset,add_zero,Eq,lhVal_add (b1.trans bA) (D.trans bA),lhVal_one] at W
  exact ⟨M,D,W⟩

#print axioms strict_at_G_iff_fixed
#print axioms exact_weak_cycle_native_wall
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakNative
