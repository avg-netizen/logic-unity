import LogicUnity.Lanes.AstraA8.HistorySparseCut

/-! Split the native donor at a cut in its affine tail. Once the saved
family aligns, the literal mapped suffix inherits the native block
certificate, even when the action compresses earlier gaps. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {Γ Δ : List ℕ} {H C K Z : Pat} {i j n k p : ℕ} {f g : ℕ→ℕ} {L : ℕ→Prop}

theorem Ren.recut (F : Ren i n L f) (le : i≤j) : Ren j (j+(n-i)) L f := by
  refine ⟨F.baseLen.trans le,by omega,F.small,F.fix,
    fun x h=>F.high _ (lt_of_le_of_lt le h),?_,F.lt⟩
  intro x h
  rw [F.shift _ (lt_of_le_of_lt le h),Nat.add_sub_cancel_left]

theorem mapped_native_cut (F : Ren H.length K.length L f)
    (save : ∀ x∈Γ,L x) (rows : OnRows L C)
    (cert : Block Γ (H.length+1+k) (C.drop k)) :
    Block (Γ.map f) (K.length+1+k) (Suffix (K++C.map (mapRow f)) (K.length+1+k)) := by
  have a := Ren.recut F (show H.length≤H.length+1+k-1 by omega)
  have mov := cert.map_ren a (by have := F.baseLen;omega) save
    (fun t mt=>rows t (List.mem_of_mem_drop mt))
  have e : f (H.length+1+k)=K.length+1+k := by
    rw [F.shift _ (by omega)];have := F.le;omega
  rw [e] at mov
  rw [Suffix,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,
    ←List.map_drop,show K.length+1+k-1-K.length=k by omega]
  exact mov

/-- A mapped native certificate may be used in a larger world when the
additional newest saves do not invalidate the read's support. -/
theorem mapped_native_cut_in_world (F : Ren H.length K.length L f)
    (save : ∀ x∈Γ,L x) (rows : OnRows L C)
    (cert : Block Γ (H.length+1+k) (C.drop k))
    (clear : Clear (Δ++Γ.map f) (K.length+1+k)
      (Suffix (K++C.map (mapRow f)) (K.length+1+k))) :
    Block (Δ++Γ.map f) (K.length+1+k) (Suffix (K++C.map (mapRow f)) (K.length+1+k)) :=
  (mapped_native_cut F save rows cert).addNewest clear

#print axioms Ren.recut
#print axioms mapped_native_cut
#print axioms mapped_native_cut_in_world
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
