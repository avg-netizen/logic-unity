import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictAdvance

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakOrder
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomClassification
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeTransfiniteOrdinaryAdvance
open DotWilkenBridgeFiniteStrictAdvance DotWilkenBridgeFiniteStrictIndex
open DotWilkenBridgeFiniteStrictClassification
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2800000

theorem G_second_coefficient_fixed : G secondCoefficientPoint=secondCoefficientPoint := by
  have Fix : deriv G secondCoefficientPoint=secondCoefficientPoint := deriv_fp (isNormal_deriv G) 0
  simpa only [Fix] using deriv_fp G_normal secondCoefficientPoint

theorem weak_carrier_is_on_G_through_second_coefficient {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (AU : a≤secondCoefficientPoint)
    (A : WeakCycle R a) : a∈Set.range G := by
  have End := first_native_overshoot_is_second_coefficient hR
  rcases AU.lt_or_eq with AU|rfl
  · obtain ⟨j,_,⟨e⟩⟩ := exists_strict_cycle_order R secondCoefficientPoint
    have strictRep {b : O} (BU : b<secondCoefficientPoint) (B : StrictCycle R b) :=
      strict_order_before_overshoot_is_derivative hR End e (e ⟨b,BU.le,B⟩)
        (by simpa only [e.symm_apply_apply] using BU)
    by_cases AS : a^ω<muVal R a
    · let b : StrictCycleUpTo R secondCoefficientPoint := ⟨a,AU.le,A.1,A.2.1,AS⟩
      have E := (strictRep AU b.2.2).1
      change (e.symm (e b)).1=deriv G (e b).1 at E
      rw [e.symm_apply_apply] at E
      exact ⟨a,by rw [show a=deriv G (e b).1 from E,deriv_fp G_normal]⟩
    · have AM : muVal R a=a^ω := (le_of_not_gt AS).antisymm A.2.2
      by_cases AP : a<point
      · exact no_extra_ordinary_cycles_below_first_arithmetic_restart hR AP
          (AU.trans_le End.1.1.1) A.2.1 AM
      · have pH := firstChartBeyondCycle_lt_nativeChainIndex_one hR
        have pS := (firstChartBeyondCycle_spec hR).1.2.2
        rw [first_strict_native_restart_eq_arithmetic hR] at pH pS
        rw [opow_mul,point_eps] at pS
        let B := {b : O | b≤a ∧ StrictCycle R b}
        have BN : B.Nonempty := ⟨point,le_of_not_gt AP,pH.le,point_eps,pS⟩
        have BB : BddAbove B := ⟨a,fun _ hb=>hb.1⟩
        let c := sSup B
        have L : IsLUB B c := isLUB_csSup BN BB
        have CA : c≤a := L.2 (fun _ hb=>hb.1)
        have C : StrictCycle R c := by
          by_cases C : StrictCycle R c
          · exact C
          · have CP : 0<c := (one_lt_of_eps point_eps).pos.trans_le
                (L.1 (show point∈B from ⟨le_of_not_gt AP,pH.le,point_eps,pS⟩))
            apply strict_cycle_of_cofinal_cycles hR CP (CA.trans A.1)
            intro z Z
            have D : ∃ b∈B,z<b := by
              by_contra! N
              exact Z.not_ge (L.2 N)
            obtain ⟨b,HB,ZB⟩ := D
            exact ⟨b,ZB,(L.1 HB).lt_of_ne (fun X=>C (X ▸ HB.2)),HB.2⟩
        have CL : c<a := CA.lt_of_ne (fun X=>AS (X ▸ C.2.2))
        let b : StrictCycleUpTo R secondCoefficientPoint := ⟨c,CA.trans AU.le,C⟩
        obtain ⟨E,⟨Anch,Seed⟩⟩ := strictRep (CL.trans AU) b.2.2
        change (e.symm (e b)).1=deriv G (e b).1 at E
        rw [e.symm_apply_apply] at E
        rw [e.symm_apply_apply] at Anch Seed
        have EQ : c=deriv G (e b).1 := E
        have cH := CL.trans_le A.1
        have cS := C.2.2
        rw [EQ] at cH cS
        have M0 := native_next_strict_after_derivative hR cH cS
          (EQ ▸ (show Nonempty (DotWilkenBridgeWideSeedFamily.WideSeed R c) from ⟨Seed⟩))
          (EQ ▸ (show Nonempty (DotWilkenBridgeAfterRestartAnchor.RestartAnchor R c) from ⟨Anch⟩))
        let s := deriv G ((e b).1+1)
        have M : IsLeast {x : O | NextStrictAfter R c x} s := EQ.symm ▸ M0
        have AS' : a<s := lt_of_not_ge fun SA=> by
          rcases M.1 with ⟨CS,SH,SS⟩
          exact CS.not_ge (L.1 (show s∈B from ⟨SA,SH.1,SH.2.1,SS⟩))
        obtain ⟨k,_,⟨f⟩⟩ := exists_weak_cycle_order R s
        let u : WeakCycleUpTo R s := ⟨c,CL.le.trans AS'.le,C.1,C.2.1,C.2.2.le⟩
        let v : WeakCycleUpTo R s := ⟨a,AS'.le,A⟩
        have F : (f u).1=c := (weak_cycle_strict_iff_position_eq_base hR f u).1 C.2.2
        have P : c≤(f v).1 := F ▸ f.monotone (show u≤v from CA)
        have GC : G c=c := by rw [EQ,deriv_fp G_normal]
        have T := (ordinary_branch_at_all_positions_between_stricts hR M GC C.2.2
          ⟨Seed⟩ ⟨Anch⟩ f (f v) P (by simpa only [f.symm_apply_apply] using AS')).1
        rw [f.symm_apply_apply] at T
        exact ⟨(f v).1,T.symm⟩
  · exact ⟨secondCoefficientPoint,G_second_coefficient_fixed⟩

theorem G_weak_through_second_coefficient {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (I : i≤secondCoefficientPoint) : WeakCycle R (G i) := by
  have End := first_native_overshoot_is_second_coefficient hR
  have A := (G_normal.monotone I).trans (G_second_coefficient_fixed.le.trans End.1.1.1)
  exact ⟨A,G_eps i,(idx_power (G_eps i)).symm.trans_le (G_admits_limit hR i A)⟩

def G_weak_cycle_order {R : Rows} (hR : presents (·≤2) false R) :
    Set.Iio (secondCoefficientPoint+1) ≃o WeakCycleUpTo R secondCoefficientPoint :=
  { toEquiv := (Equiv.ofBijective
    (fun (i : Set.Iio (secondCoefficientPoint+1)) =>
      (⟨G i.1,(G_normal.monotone (Order.lt_add_one_iff.1 i.2)).trans G_second_coefficient_fixed.le,
        G_weak_through_second_coefficient hR (Order.lt_add_one_iff.1 i.2)⟩ :
        WeakCycleUpTo R secondCoefficientPoint))
    ⟨fun _ _ Q=>Subtype.ext (G_normal.strictMono.injective (congrArg Subtype.val Q)),
      fun b=>by
        obtain ⟨i,E⟩ := weak_carrier_is_on_G_through_second_coefficient hR b.2.1 b.2.2
        have I : i≤secondCoefficientPoint := by
          by_contra! L
          exact (E.le.trans b.2.1).not_gt (G_second_coefficient_fixed ▸ G_normal.strictMono L)
        exact ⟨⟨i,Order.lt_add_one_iff.2 I⟩,Subtype.ext E⟩⟩)
    map_rel_iff' := fun {i j} => show G i.1≤G j.1 ↔ i.1≤j.1 from G_normal.strictMono.le_iff_le }

#print axioms G_weak_cycle_order
#print axioms weak_carrier_is_on_G_through_second_coefficient
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakOrder
