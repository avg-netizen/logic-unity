import LogicUnity.Lanes.AstraA8.HistoryReflectPaddedBlock

/-! Root-only shadowing preserves and reflects the full
nested saved world when the declared native addresses
are actual owners, not arbitrary future coordinates. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {g : ℕ→ℕ} {P Q : Pat} {Γ : List ℕ}

theorem root_padded_worlds_reverse
    (h : RoleShadow g P Q) (roots : RootPadding g P Q)
    (v : Unbounded.Tape P) (w : Unbounded.Tape Q) (inside : ∀ i∈Γ,i≤P.length)
    (cert : Unbounded.Real (Γ.map g) Q) : Unbounded.Real Γ P := by
  induction Γ generalizing P Q with
  | nil => exact ⟨v.1.base_len,
      root_padded_reverse_rank ⟨P,Q,g,h,v,w⟩ roots (Worlds.Real.base cert).2⟩
  | cons i Γ ih =>
    rw [List.map_cons] at cert
    obtain ⟨received,lo,hi,archive,block⟩ := Worlds.pushed.mp cert
    have low : 3≤ i := by
      by_contra! sm
      rw [h.fix _ (by omega)] at lo
      omega
    have high := inside i (by simp)
    obtain ⟨preSh,prePad,nLen,qLen⟩ := prefixes_at_owner h roots (by omega : 0 < i) high
    let H := P.take (i-1)
    let K := Q.take (g i-1)
    let D := P.drop (i-1)
    let E := Q.drop (g i-1)
    have pe : H++D=P := List.take_append_drop ..
    have qe : K++E=Q := List.take_append_drop ..
    have hlen : 2≤H.length := by unfold H;omega
    have klen : 2≤K.length := by unfold K;omega
    have cut : g (H.length+1)=K.length+1 := by
      unfold H K
      rw [nLen,qLen,Nat.sub_add_cancel (by omega : 1 ≤ i),Nat.sub_add_cancel (by omega : 1≤g i)]
    have inH : ∀ a∈Γ,a≤H.length := by
      intro a mem
      have z := all_saved_bound archive (g a) (List.mem_map_of_mem mem)
      rw [qLen] at z
      have m := h.mono.lt_iff_lt.mp (show g a<g i by omega)
      unfold H
      omega
    have vH := Unbounded.closed.pre v (List.take_prefix ..)
      (List.prefix_of_prefix_length_le v.1.starts (List.take_prefix ..) hlen)
    have wK := Unbounded.closed.pre w (List.take_prefix ..)
      (List.prefix_of_prefix_length_le w.1.starts (List.take_prefix ..) klen)
    have full := ih h roots v w (fun a z=>inside a (List.mem_cons_of_mem _ z)) received
    have prior := ih preSh prePad vH wK inH archive
    have e : K.length+1=g i := by unfold K;omega
    have c : Worlds.Block Unbounded.Tape (Γ.map g) (K.length+1) E := by rwa [e]
    have r := root_shadow_block_reflect
      ((pe.symm ▸ qe.symm ▸ h) : RoleShadow g (H++D) (K++E)) cut
      (pe.symm ▸ v) (qe.symm ▸ w) hlen (pe.symm ▸ qe.symm ▸ roots) inH c
    have eqH : H.length+1=i := by unfold H;omega
    rw [eqH] at r
    exact Worlds.pushed.mpr ⟨full,low,high,prior,r⟩

theorem root_padded_worlds_iff
    (h : RoleShadow g P Q) (roots : RootPadding g P Q)
    (v : Unbounded.Tape P) (w : Unbounded.Tape Q) (inside : ∀ i∈Γ,i≤P.length) :
    Unbounded.Real (Γ.map g) Q ↔ Unbounded.Real Γ P :=
  ⟨root_padded_worlds_reverse h roots v w inside,root_padded_worlds h roots v w⟩

#print axioms root_padded_worlds_iff
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
