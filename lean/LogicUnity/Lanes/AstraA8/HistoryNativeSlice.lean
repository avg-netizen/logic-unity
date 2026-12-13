import LogicUnity.Lanes.AstraA8.HistorySuffixExit

/-! In a tested exit, a cut in the new area has a literal preimage in a
strict native donor descendant. The transported base context is not
claimed to agree with the native base context. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient RawCallOrder
variable {Γ Δ : List ℕ} {H D W Z : Pat} {q r : R} {g f : ℕ→ℕ} {n p : ℕ}

theorem ExitTrace.slice (t : ExitTrace H D n f g Z r) (lo : g (n+1)≤p)
    (hi : p≤Z.length) :
    ∃ C, TransGen (StepR rawStep) (H++C) (H++D) ∧ Valid (H++C) ∧ Clean (H++C) ∧
      p-g (n+1)<C.length ∧ Suffix Z p=(C.drop (p-g (n+1))).map (mapRow (g∘f)) := by
  obtain ⟨K,C,u,len,rfl,_,path,v,c⟩ := t
  rw [List.length_append,List.length_map] at hi
  refine ⟨C,path,v,c,by omega,?_⟩
  unfold Suffix
  rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,←List.map_drop,
    show p-1-K.length=p-g (n+1) by omega]

/-- If the first paid exit still has a missing receiver, that receiver's
suffix is a translated suffix of a strict native donor descendant. This
does not claim that later tests preserve the same donor. -/
theorem Boundary.immediate_native (b : Boundary Δ W q g Z r)
    (move : Move (W.length+1) g) (o : Obstruction Γ W q) (m : Missing Γ W q)
    (paid : receiving q∈Δ) (z : Horizon Δ q)
    (out : Obstruction (Δ.map g) Z r) (hz : Horizon (Δ.map g) r) (miss : Missing (Δ.map g) Z r) :
    let H := W.take (cutLo q-1)
    g (W.length+1)≤receiving r ∧
      ∃ C, TransGen (StepR rawStep) (H++C) (H++spanRows W q) ∧
        Valid (H++C) ∧ Clean (H++C) ∧ receiving r-g (W.length+1)<C.length ∧
        Suffix Z (receiving r)=(C.drop (receiving r-g (W.length+1))).map (mapRow (g∘act q)) := by
  intro H
  have fence := paid_fence (rowAt_last o.2.2.six.1) (o.wide m).1 z paid
  obtain ⟨_,new⟩ := b.transport move.mono move.fix le_rfl fence
  obtain ⟨width,c⟩ := out.wide miss
  have s := out.2.2.six
  have h := out.moving.1
  have d := targetData out.1 s out.2.1 h width (copyFits s h c) (need_of_missing out hz miss)
  have onRow : receiving r∈r.1 := by
    rw [receiving,List.getD_eq_getElem _ _ (by omega : 3<r.1.length)]
    exact List.getElem_mem _
  have above : g (W.length+1)≤receiving r := by
    by_contra! lo
    exact (d.target_new _ (new _ onRow d.target_hi lo)).false
  exact ⟨above,b.native.slice above d.target_le⟩

#print axioms ExitTrace.slice
#print axioms Boundary.immediate_native
end LogicUnity.Lanes.AstraA8.Transform.History
