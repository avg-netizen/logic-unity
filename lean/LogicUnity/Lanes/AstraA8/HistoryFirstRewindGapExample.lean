import LogicUnity.Lanes.AstraA8.HistoryFirstRewindGap
import LogicUnity.Lanes.AstraA8.HistoryRewindPlannerExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.PaymentExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed

/-- The computed first-gap schedule is [4]. Test it only on the
literal prefix ending before the old cut 5; restore rank 5 without
rerunning its full receiving-world test. -/
theorem first_gap_is_only_one_local_test :
    firstGap (replayFamily rewindTape [5,3] {6}) [3] 5=[4] ∧
    Worlds.Plan Tape (rewindTape.take (5-1)) [3] [4] ∧ Real [5,4,3] rewindTape := by
  have r := nonempty_minimum_rewind
  have v : Tape rewindTape := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have valid : ∀ x∈({6}:Finset ℕ),3≤x ∧ x≤rewindTape.length := by
    intro x m
    obtain rfl := Finset.mem_singleton.mp m
    decide
  have no : replayKeep [5,3] (replayFamily rewindTape [5,3] {6})≠[5,3] := by decide
  obtain ⟨P,a,form,_,restore⟩ := minimum_rewind_first_gap r.1 v valid no
  rw [r.2.2.1] at form restore
  have eqLength := congrArg List.length form
  simp only [List.length_append,List.length_cons,List.length_nil] at eqLength
  have empty : P=[] := List.length_eq_zero_iff.mp (by omega)
  rw [empty,List.nil_append] at form
  have atFive : a=5 := by simp at form;exact form.symm
  subst a
  have schedule : firstGap (replayFamily rewindTape [5,3] {6}) [3] 5=[4] := by cbv
  have plan : Worlds.Plan Tape (rewindTape.take (5-1)) [3] [4] := by
    refine ⟨?_,trivial⟩
    change Block [3] 4 [nodeRow 0 4]
    exact simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  rw [schedule] at restore
  exact ⟨schedule,plan,restore plan⟩

#print axioms first_gap_is_only_one_local_test
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.PaymentExample
