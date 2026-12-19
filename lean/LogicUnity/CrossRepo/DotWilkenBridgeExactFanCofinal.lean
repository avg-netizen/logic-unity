import LogicUnity.CrossRepo.DotWilkenBridgeExactNativeGridFanCut

namespace LogicUnity.CrossRepo.DotWilkenBridgeExactFanCofinal
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeExactRelativeGridFan DotWilkenBridgeExactNativeGridFanCut
open HeightStopsTerminalCaps (nextEps nextEps_isEps nextEps_le_of_lt_eps)
noncomputable section
set_option maxHeartbeats 900000

theorem rootPower_sup_next_epsilon {a : O} (E : (ω:O)^a=a) :
    (⨆ n : Nat,rootPower a n)=nextEps a := by
  let c := ⨆ n : Nat,rootPower a n
  have a1 := (admissible_epsilon E).1
  have E1 : rootPower a 1=a*a := by change a*(ω:O)^a=_; rw [E]
  have ac : a<c := ((mul_one a).symm.trans_lt
    (mul_lt_mul_of_pos_left a1 a1.pos)).trans_eq E1.symm |>.trans_le (Ordinal.le_iSup _ 1)
  have C : (ω:O)^c=c := by
    refine le_antisymm ?_ (Ordinal.right_le_opow c one_lt_omega0)
    unfold c
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun n=>?_ 
    have R : (ω:O)^rootPower a n≤rootPower a (n+1) :=
      (one_mul _).symm.trans_le (mul_le_mul_left a1.le _)
    exact R.trans (Ordinal.le_iSup (rootPower a) (n+1))
  exact (Ordinal.iSup_le (fun n=>(rootPower_below E n).le)).antisymm (nextEps_le_of_lt_eps ac C)

theorem all_finite_grid_fans_iff_next_epsilon {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a) :
    (∀ n,GridFanHere R a n) ↔ nextEps a≤muVal R a := by
  constructor
  · intro F
    rw [←rootPower_sup_next_epsilon E]
    refine Ordinal.iSup_le fun n=>?_ 
    have P := (native_grid_fan_exact_cut hR aA E K n).1 (F n)
    exact (Ordinal.right_le_opow _ one_lt_omega0).trans
      ((le_self_add : (ω:O)^rootPower a n≤(ω:O)^rootPower a n+1).trans
        ((Ordinal.right_le_opow _ one_lt_omega0).trans P))
  · intro H n
    have C := nextEps_isEps a
    have Q := ((isNormal_opow one_lt_omega0).strictMono (rootPower_below E n)).trans_eq C
    have B := (principal_of_eps C) Q (admissible_epsilon C).1
    exact (native_grid_fan_exact_cut hR aA E K n).2
      (((isNormal_opow one_lt_omega0).strictMono B).trans_eq C |>.le.trans H)

theorem first_native_host_is_least_unbounded_grid_fan_base {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {a | a<A ∧ (ω:O)^a=a ∧ kappaVal R a=a ∧ ∀ n,GridFanHere R a n}
      (nativeChainIndex 1) := by
  have aA := nativeChainIndex_lt_A 1
  have E := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
  have P := NativeMuFirstLevel.nativeChainIndex_one_data hR
  refine ⟨⟨aA,E,P.1,(all_finite_grid_fans_iff_next_epsilon hR aA E P.1).2 P.2.1.ge⟩,?_⟩
  intro b HB
  exact (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).2
    ⟨HB.1,HB.2.1,(all_finite_grid_fans_iff_next_epsilon hR HB.1 HB.2.1 HB.2.2.1).1 HB.2.2.2⟩

#print axioms rootPower_sup_next_epsilon
#print axioms all_finite_grid_fans_iff_next_epsilon
#print axioms first_native_host_is_least_unbounded_grid_fan_base
end
end LogicUnity.CrossRepo.DotWilkenBridgeExactFanCofinal
