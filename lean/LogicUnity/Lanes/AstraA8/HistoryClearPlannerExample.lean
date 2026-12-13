import LogicUnity.Lanes.AstraA8.HistoryClearPlanner
import LogicUnity.Lanes.AstraA8.HistoryPaymentDependenciesExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.PaymentExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
open Example (P₉)

def rebindTape : Pat := P₉++[nodeRow 6 10]

/-- A requested cut 7 really needs an earlier cut not mentioned in
the request. In this fixture both resulting rank tests also pass. -/
theorem repairable_clear_plan :
    clearAugment rebindTape [5,4,3] {7}={6,7} ∧
    Worlds.Plan Tape rebindTape [5,4,3] [6,7] := by
  have syn : Tape rebindTape := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have all : Real [10,9,8,7,6,5,4,3] rebindTape := by
    apply Worlds.Real.cons policy Example.paid (by decide : 2≤P₉.length)
      (simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide)
    exact syn
  have packed : Real [7,6,5,4,3] rebindTape := all.tail.tail.tail
  have baseWorld : Real [5,4,3] rebindTape := packed.tail.tail
  have bounds : ∀ i∈([6,7]:List ℕ),3 ≤ i ∧ i≤rebindTape.length ∧ ∀ j∈([5,4,3]:List ℕ),j < i := by
    intro i mi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl|rfl <;> decide
  refine ⟨by decide,?_⟩
  exact (baseWorld.plan_iff syn.1 (clean_stable syn.1 syn.2) (by decide) bounds).mpr packed

/-- With no old saves the same nonsource is free at cut 4.
Tightening would add 3 unnecessarily; after committing 4 the
least Clear plan for 5 needs that now-fenced older name. -/
theorem strict_advantage_of_clear :
    clearAugment tape [] {4}={4} ∧ supportAugment tape [] {4}={3,4} ∧
    clearAugment tape [4] {5}={3,5} ∧ ¬∃ T,AppendClearSchedule tape [4] {5} T := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro possible
  have necessary := (append_clear_schedule_iff (W:=tape) (Γ:=[4]) (S:={5})
    (by intro x hx; obtain rfl:=Finset.mem_singleton.mp hx;decide)).mp possible
  exact (by decide : ¬ (4:ℕ) < 3) (necessary 3 (by decide) 4 (by decide))

#print axioms repairable_clear_plan
#print axioms strict_advantage_of_clear
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.PaymentExample
