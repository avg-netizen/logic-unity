import LogicUnity.Lanes.AstraA8.HistoryRewindSplice
import LogicUnity.Lanes.AstraA8.HistoryRewindPlannerExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.PaymentExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed

/-- On the literal rewind control, the work at new cut 4 is one
easy row. Rank 5 is reused after checking the exact tail guard. -/
theorem reuse_later_rank_after_rewind :
    Block [3] 4 (rewindTape.drop (4-1)) ∧ Real [5,4,3] rewindTape := by
  have old := nonempty_minimum_rewind.1
  have pay₅ : Block [3] 5 (rewindTape.drop (5-1)) := (Worlds.pushed.mp old).2.2.2.2
  have guard : ¬NewlyFenced [3] 4 5 (rewindTape.drop (5-1)) := by
    rintro ⟨t,mt,x,mx,low,hi,_,no⟩
    change x < 4 at hi
    have e : x=3 := by omega
    exact no (by simp [e])
  have tiny : (rewindTape.drop (4-1)).take (5-4)=[nodeRow 0 4] := by decide
  have small : Block [3] 4 ((rewindTape.drop (4-1)).take (5-4)) := by
    rw [tiny]
    apply simple_row (Or.inl (by decide))
    unfold Clear
    decide
  have cert := (block_splice_at_saved policy (i:=4) (a:=5) (by decide) (by decide) pay₅ guard).mpr small
  have s : Tape rewindTape := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have new : Real [4,3] rewindTape := (old.tail.saveAbove s.1 (clean_stable s.1 s.2)
    (by decide) (by decide) (by decide)).mpr cert
  have tail : Block [4,3] 5 (rewindTape.drop (5-1)) :=
    block_add_newest (E:=[4]) pay₅ ((clear_expanded_tail_iff (by decide) pay₅.1).mpr guard)
  exact ⟨cert,(new.saveAbove s.1 (clean_stable s.1 s.2) (by decide) (by decide) (by decide)).mpr tail⟩

#print axioms reuse_later_rank_after_rewind
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.PaymentExample
