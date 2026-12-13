import LogicUnity.Lanes.AstraA8.HistoryProfileArchiveFinish

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open SeamExample

/-- The abstract saves and their order alone do not determine a profile.
Both tapes are admitted worlds with the same two saves. This control
does not purport to be an edge between unranked obstructions. -/
theorem labels_do_not_determine_receipts :
    Unbounded.Real [4,3] left ∧ Unbounded.Real [4,3] right ∧
    Unbounded.Carries [4,3] id ∧ Receipts left [4,3]≠Receipts right [4,3] := by
  have u₀ : Unbounded.Real [] base := ⟨by decide,(ranked_iff_acc
    (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩⟩
  have u₁ : Unbounded.Real [3] (base++[nodeRow 0 3]) := by
    exact u₀.cons Unbounded.policy (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  refine ⟨?_,?_,fun _ _ _ _ h=>h,by decide⟩
  · exact u₁.cons Unbounded.policy (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  exact u₁.cons Unbounded.policy (by decide)
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide)
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩

#print axioms labels_do_not_determine_receipts
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
