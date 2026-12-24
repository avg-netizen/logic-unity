import LogicUnity.CrossRepo.RoadCrossRootTailTest
import LogicUnity.CrossRepo.RoadCrossRootStandInsSquare
/-!
# CROSS-ROOT: tails of rows (h,j,·,·)/1, 7: tapes with four and with seven rows

* **`seven_in`**: the 23 tapes of `same_rank` and `same_rank_square` are in `OrdG`; so `OrdE` is a proper part of `OrdG` (`proper`).
* `four_outG`: the four tapes with four rows outside `OrdE` are outside `OrdG` too.
* `sevenG_out`: a stable valid tape with seven rows outside `OrdG`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawStableFrontier RawBLPWellFormed LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.BOPath.Above.Product
theorem seven_in : (∀ p ∈ StandIns.pairs, OrdG (StandIns.head p.1)) ∧ ∀ p ∈ StandIns.pairs1, OrdG p.1 := by
  constructor
  · intro p m
    obtain ⟨k,_,h⟩ := (by decide +kernel : ∀ p ∈ StandIns.pairs, ∃ k ∈ [4,6,8,10], inGT k (StandIns.head p.1) = some true) p m
    exact yesG h
  · intro p m
    obtain ⟨k,_,h⟩ := (by decide +kernel : ∀ p ∈ StandIns.pairs1, ∃ k ∈ [4,6,8,10], inGT k p.1 = some true) p m
    exact yesG h
theorem proper : (∀ P, OutsideFour.OrdE P → OrdG P) ∧ ∃ P, OrdG P ∧ ¬ OutsideFour.OrdE P := by
  refine ⟨fun _ => toG,?_⟩
  have m : ∃ p, p ∈ StandIns.pairs1 := List.exists_mem_of_ne_nil _ (by decide)
  obtain ⟨p,m⟩ := m
  exact ⟨p.1,seven_in.2 p m,(StandIns.same_rank_square.2 p m).2.2.1⟩
theorem four_outG {P : Pat} (h : P ∈ Count.out4) : ¬ OrdG P :=
  noG (k:=5) (of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : Count.out4.all (fun P => decide (inGT 5 P = some false)) = true) P h))
/-- `S (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (3,4,5,6,7)/2 (0,1,2,5,7,8)/3`. -/
def outG : Pat := stem ++ [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,4,5,6,7],2),([0,1,2,5,7,8],3)]
theorem sevenG_out : outG.length = 7 ∧ Valid outG ∧ Stable outG ∧ ¬ OrdG outG :=
  ⟨rfl,valid_iff_syntax.mpr (by decide),stable_of_local (by decide),noG (k:=7) (by decide +kernel)⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.seven_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.proper
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.four_outG
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.sevenG_out
