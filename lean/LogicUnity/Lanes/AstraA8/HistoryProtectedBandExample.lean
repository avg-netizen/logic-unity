import LogicUnity.Lanes.AstraA8.HistoryProtectedBand
import LogicUnity.Lanes.AstraA8.HistoryDemandedAccessExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.DemandedExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide SeamExample

theorem clipped_old_context : ClippedArchive left right id 3 ∧
    ¬ArchiveMap left right id (fun _=>True) := by
  refine ⟨?_,mirror_with_wrong_archive.1⟩
  intro x above low
  have size : left.length=4 := by decide
  have e : x=4 := by omega
  subst x
  decide

/-- The verified pair with a false full archive satisfies the
uniform band check for arbitrarily long internal continuations
of any accessible band donor. -/
theorem changed_band_access {D : Pat}
    (v : Valid (left++D)) (w : Valid (right++D.map (mapRow id)))
    (st : Stable (left++D)) (leftS : Stable left) (rightS : Stable right)
    (band : Band 3 D) (rank : Ranked (left++D)) :
    Acc (TestStep right) (right++D.map (mapRow id)) := by
  have sameLen : left.length=right.length := by decide
  have shift : ∀ x,left.length<x → id x=x+(right.length-left.length) := by
    intro x _
    change x=x+(right.length-left.length)
    omega
  have F : Ren left.length right.length (fun _=>true=true) id :=
    ⟨by decide,by decide,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,shift,fun _ _ h=>h⟩
  have hv : Valid left := valid_iff_syntax.mpr (by decide)
  have kv : Valid right := valid_iff_syntax.mpr (by decide)
  have table := clipped_archive_frontier F hv kv (fun _ (_ : 3≤_)=>rfl) clipped_old_context.1
  exact protected_test_accessible F (by decide) (by decide) v w st leftS rightS
    (fun _ _ _ _=>rfl) band (fun _ _=>rfl) table rank

#print axioms clipped_old_context
#print axioms changed_band_access
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.DemandedExample
