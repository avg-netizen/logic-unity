import LogicUnity.Lanes.AstraA8.HistoryCleanMatchedDebt
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.CleanMatchedDebtExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₉)
set_option maxHeartbeats 1000000

def tag : R := ([3,4,5,8,10,11],2)

/-- The exact older Fresh target occurs in a literal Clean Six call.
The rank of this caller is certified independently; support debt
by itself is not a negative answer to I-1. -/
theorem literal_old_fresh :
    Real Unbounded.Tape [5,4,3] P₉ ∧
    Unbounded.Tape (P₉++[tag]) ∧ Clear [5,4,3] 10 [tag] ∧
    ¬MovedOldSourcesPaid [5,4,3] P₉ [] tag ∧
    M (P₉++[tag])=some (P₉++[nodeRow 5 10,nodeRow 8 11,nodeRow 0 12]) ∧
    Ranked (P₉++[tag]) := by
  have s : Unbounded.Tape P₉ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have t : Unbounded.Tape (P₉++[tag]) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have fit := fits_of_copy t.1 (by decide) (by decide)
  refine ⟨Unbounded.Example.paid.tail.tail.tail.tail,t,by unfold Clear;decide,?_,by decide,
    (Unbounded.wide Unbounded.Example.paid s t.1 (by decide) fit (by unfold Simple;decide) (by decide)).1⟩
  intro guard
  exact (by decide : 8∉([5,4,3]:List ℕ))
    (guard (nodeRow 4 6) (by decide) (by decide) (by decide) (by decide))

#print axioms literal_old_fresh
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.CleanMatchedDebtExample
