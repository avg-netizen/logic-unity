import LogicUnity.Lanes.AstraA8.HistoryInvertPaddedCaller
import LogicUnity.Lanes.AstraA8.HistoryRootPaddedWorldsExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₆)
set_option maxHeartbeats 1500000

def q₀ : R := ([3,4,5,6,9,10],2)
def q₁ : R := ([3,4,5,7,9,10],2)
def callerTape := P₆++[nodeRow 0 7,nodeRow 0 8]
def predicted : R := ([3,4,5,6,7,8],2)

/-- Both genuine fitted width-six callers have the same
owner and step. The first pulls back since its four old
references are owned. Changing only the Fresh image to
the root gap 7 makes the exact lift impossible, although
the actual high copy is still fitted. -/
theorem exact_promotable_width_six :
    projectedCaller id 6 q₀=predicted ∧
    Fits predicted (spanRows P₆ predicted) ∧
    (∃ r, RowAt 7 r ∧ roleRow (retargetOwner id 6 9) r=q₀) ∧
    Fits q₁ (spanRows callerTape q₁) ∧
    ¬(∃ r, RowAt 7 r ∧ roleRow (retargetOwner id 6 9) r=q₁) := by
  have v : Unbounded.Tape P₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape (callerTape++[q₀]) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have sh : RoleShadow id P₆ callerTape := by
    refine ⟨fun _ _ a=>a,fun _ _=>rfl,?_⟩
    intro j hj
    have eq : roleRow id P₆[j]=P₆[j] := role_self v.1 (fun _ _=>rfl) hj
    change (j+1)≤callerTape.length ∧ callerTape.getD (j+1-1) ([],0)=_
    simp only [callerTape]
    rw [Nat.add_sub_cancel,List.getD_append _ _ _ _ hj,List.getD_eq_getElem _ _ hj,eq]
    exact ⟨by rw [List.length_append];omega,rfl⟩
  have cover : NativeRefs id 6 q₀ := by
    intro x m
    change x∈[3,4,5,6] at m
    refine ⟨x,?_,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    omega
  have map : projectedCaller id 6 q₀=predicted := by decide
  have fit := fits_of_copy w.1 (by decide) (by decide)
  have p := projected_high_caller sh v w (by decide) cover fit
  change _ ∧ _ ∧ Fits (projectedCaller id 6 q₀) (spanRows P₆ (projectedCaller id 6 q₀)) ∧ _ at p
  have row2 : Valid (callerTape++[q₁]) := valid_iff_syntax.mpr (by decide)
  have b : RowAt 9 q₁ := rowAt_last row2
  have no : ¬ NativeRefs id 6 q₁ := by
    intro r
    obtain ⟨i,il,eq⟩ := r 7 (by decide)
    change i=7 at eq
    omega
  refine ⟨map,?_,(padded_caller_iff (g:=id) (fun _ _ a=>a) (rowAt_last w.1) (by decide)).mp cover,
    fits_of_copy row2 (by decide) (by decide),(no ∘ (padded_caller_iff (g:=id) (fun _ _ a=>a) b (by decide)).mpr)⟩
  simpa only [map] using p.2.2.1

#print axioms exact_promotable_width_six
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
