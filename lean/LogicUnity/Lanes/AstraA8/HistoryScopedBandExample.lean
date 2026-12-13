import LogicUnity.Lanes.AstraA8.HistoryScopedBand
import LogicUnity.Lanes.AstraA8.HistoryPacketReturnExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide

def sparseDonor : R := ([0,4,7,8,9],2)
def sparseOld : Pat := (control false).take 7++[sparseDonor]++(control false).drop 8
def sparsePrefix : Pat := sparseOld++built.take 2
def sparseH : Pat := sparsePrefix.take (cutLo returning-1)

theorem sparse_control_guard :
    Valid (sparsePrefix++[returning]) ∧ Raw.case (sparsePrefix++[returning])=.M ∧
    inputArchiveGuard sparsePrefix returning=false ∧
    admitted_name returning 5=false ∧ admitted_name returning 6=false ∧
    scopedGuard sparseH sparsePrefix (admitted_name returning) (act returning) 4=true ∧
    MixedBand 4 (spanRows sparsePrefix returning) := by
  refine ⟨valid_iff_syntax.mpr (by decide),by decide,by decide,by decide,by decide,by decide,?_⟩
  have slice : spanRows sparsePrefix returning=[sparseDonor,nodeRow 0 9] := by decide
  rw [slice]
  intro r mr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mr
  rcases mr with rfl|rfl
  · exact .inl (by unfold sparseDonor;decide)
  exact .inr ⟨by decide,.inl ⟨by decide,by decide⟩,by unfold nodeRow;decide⟩

/-- A genuine old-only M rebind is compatible with clipped sparse
support even though the old full guard fails and there are gaps
in the admitted band. -/
theorem sparse_literal_clip : ScopedClip sparseH sparsePrefix (Dom returning) (act returning) 4 := by
  have checked := (scopedGuard_iff (S:=admitted_name returning)).mp sparse_control_guard.2.2.2.2.2.1
  have shape : (fun x=>admitted_name returning x=true)=Dom returning := by
    funext x
    exact propext admitted_name_iff
  exact shape ▸ checked

#print axioms sparse_control_guard
#print axioms sparse_literal_clip
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
