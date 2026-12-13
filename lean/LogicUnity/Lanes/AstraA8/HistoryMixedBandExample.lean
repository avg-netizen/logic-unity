import LogicUnity.Lanes.AstraA8.HistoryMixedBand
import LogicUnity.Lanes.AstraA8.HistoryProtectedBandExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.DemandedExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide SeamExample

def mixedStart : Pat := right++[t,q,nodeRow 5 7]
def afterE : Pat := right++[t,q,([0,3,4,7,8],2),([7,8,9],1)]
def afterEM : Pat := right++[t,q,([0,3,4,7,8],2),([0,3,4,8,9],2)]

/-- Both internal E and the following genuine moving M are actual
literal tests over the old context with mismatching full archive. -/
theorem live_mixed_run :
    ¬ArchiveMap left right id (fun _=>True) ∧
    Valid mixedStart ∧ Raw.case mixedStart=.limit ∧
    TestStep right afterE mixedStart ∧
    Raw.case afterE=.M ∧ TestStep right afterEM afterE := by
  refine ⟨clipped_old_context.2,valid_iff_syntax.mpr (by decide),by decide,?_,by decide,?_⟩
  · apply Or.inl
    exact limit_in_full_region (K:=right) (C:=[t,q]) (t:=nodeRow 5 7) (by decide)
      (by decide) (by decide) ⟨0,by decide⟩
  apply Or.inl
  exact ⟨[t,q,([0,3,4,7,8],2)],([7,8,9],1),rfl,⟨0,by decide⟩,
    .inr (.inl ⟨by decide,by decide⟩)⟩

#print axioms live_mixed_run
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.DemandedExample
