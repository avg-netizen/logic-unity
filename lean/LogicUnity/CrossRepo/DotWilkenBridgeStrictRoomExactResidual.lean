import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOrder
import LogicUnity.CrossRepo.DotWilkenBridgeCycleOrderCofinality

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomExactResidual
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder DotWilkenBridgeStrictRoomSuccessor
open AnswerCoreFirstChainThreshold
noncomputable section

theorem exact_strict_wall_from_order_position {R : Rows} (hR : presents (·≤2) false R)
    {a j : O} (e : StrictCycleUpTo R a ≃o Set.Iio j) (b : StrictCycleUpTo R a)
    (M : muVal R b.1=restartIndex b.1) :
    let d := RnWilken2006Veblen.logend (e b).1
    d<b.1 ∧ lhVal b.1=restartCrest R b.1+lhVal d := by
  let i := (e b).1
  let d := RnWilken2006Veblen.logend i
  obtain ⟨BH,E,S⟩ := b.2.2
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  have IB : i<b.1 := (strict_cycle_position_le_base e b).lt_of_ne fun Eq=>
    M.not_gt ((strict_cycle_overshoot_iff_position_eq_base hR e b).2 Eq)
  have D : d<b.1 := (RnWilken2006Veblen.logend_le_self i).trans_lt IB
  have D1 : d+1<b.1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
  have iff (η : O) (ηB : η<b.1) :
      RestartRoom R b.1 (kappaVal R η) ↔ η≤d := by
    rw [strict_cycle_room_iff_position_divisibility hR e η b ηB,RnWilken2006Veblen.le_logend_iff]
    rcases eq_zero_or_pos η with rfl|L
    · simp
    · simp only [L.ne',false_or]
      exact ⟨fun ⟨A,B⟩=>⟨B,fun _=>A⟩,fun ⟨B,A⟩=>⟨A L,B⟩⟩
  have L := (restart_room_at_root_iff_room_at_wall hR BH E S D).1 ((iff d D).2 le_rfl)
  have U : lhVal b.1≤restartCrest R b.1+lhVal d := le_of_not_gt fun N=>by
    have P : restartCrest R b.1+(lhVal d+1)≤lhVal b.1 := by
      rw [←add_assoc]; exact add_one_le_of_lt N
    have E0 := kappaVal_succ hR (D1.trans bA)
    have T : RestartRoom R b.1 (kappaVal R (d+1)) := by
      refine ⟨(kappaVal_strictMono hR D1 bA).trans_eq K,?_⟩
      rwa [E0]
    exact (lt_add_one d).not_ge ((iff (d+1) D1).1 T)
  exact ⟨D,U.antisymm L.2⟩

#print axioms exact_strict_wall_from_order_position
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomExactResidual
