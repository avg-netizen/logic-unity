import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomFrameNormal

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootIndex
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open AnswerCoreFirstChainThreshold
noncomputable section

def Overshoot (R : Rows) (a : O) : Prop := StrictCycle R a ∧ restartIndex a<muVal R a

theorem restart_index_lt_next_eps {a : O} (E : IsEps a) : restartIndex a<nextEps a := by
  have B := nextEps_isEps a
  have L := lt_nextEps a
  have X := (epsMult₁₉ B).1 L ((omega0_le_of_opow_self E).trans_lt L)
  exact ((isNormal_opow one_lt_omega0).strictMono
    ((NativeMuFirstLevel.eps_limit B (one_lt_of_eps B).pos).add_one_lt X)).trans_eq B

theorem first_overshoot_exists {R : Rows} (hR : presents (·≤2) false R) :
    ∃ a,IsLeast {b : O | Overshoot R b} a := by
  let a := nativeChainIndex 1
  have E : IsEps a := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
  have B : restartIndex a<muVal R a := (restart_index_lt_next_eps E).trans_eq
    (NativeMuFirstLevel.nativeChainIndex_one_data hR).2.1.symm
  have P : a^ω<restartIndex a := by
    rw [restartIndex,←show (ω:O)^(a*ω)=a^ω by rw [opow_mul,E]]
    exact (isNormal_opow one_lt_omega0).strictMono (lt_add_one _)
  exact ⟨_,isLeast_csInf ⟨a,⟨le_rfl,E,P.trans B⟩,B⟩⟩

theorem exact_first_restart_power_before_overshoot {R : Rows} (hR : presents (·≤2) false R)
    {s a : O} (M : IsLeast {b : O | Overshoot R b} s) (AS : a<s)
    (W : StrictCycle R a) : muVal R a=restartIndex a :=
  (le_of_not_gt (fun LT=>AS.not_ge (M.2 ⟨W,LT⟩))).antisymm
    (restart_index_admitted hR (W.1.trans_lt (nativeChainIndex_lt_A 1)) W.2.1 W.2.2)

#print axioms first_overshoot_exists
#print axioms exact_first_restart_power_before_overshoot
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootIndex
