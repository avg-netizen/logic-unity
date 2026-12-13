import LogicUnity.Lanes.AstraA8.HistorySparseClosure

/-! Moving the right endpoint of a saved world backwards is sound if no save is
lost. This is a statement about the past of the world, not a suffix transport. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves RawAffineTransient
variable {Γ Δ : List ℕ} {P W K D : Pat} {i : ℕ}

theorem Real.restrictRight (u : Real Γ W) (s : Six W) (sub : P <+: W)
    (len : 2 ≤ P.length) (save : ∀ x∈Γ, x≤P.length) : Real Γ P := by
  induction Γ generalizing P W with
  | nil =>
    have bp  : Raw.base <+: P :=
      List.prefix_of_prefix_length_le s.1.starts sub (by simpa [Raw.base] using len)
    exact ⟨len, acc_pre s.1 s.2.1 u.base.2 bp sub⟩
  | cons i Γ ih =>
    obtain ⟨r,low,hi,past,more⟩ := pushed.mp u
    have here : i≤P.length := save i (by simp)
    refine pushed.mpr ⟨ih r s sub len (fun x hx => save x (List.mem_cons_of_mem _ hx)),
      low,here,?_,?_⟩
    · have e : P.take (i-1)=W.take (i-1) := by
        obtain ⟨T,rfl⟩ := sub
        exact (List.take_append_of_le_length (by omega)).symm
      rwa [e]
    · apply more.pre
      obtain ⟨T,rfl⟩ := sub
      rw [List.drop_append_of_le_length (by omega)]
      exact List.prefix_append ..

theorem Real.saveAbove (u : Real Γ W) (s : Six W) (lo : 3 ≤ i) (hi : i≤W.length)
    (old : ∀ x∈Γ, x < i) :
    Real (i::Γ) W ↔ Block Γ i (W.drop (i-1)) := by
  constructor
  · exact fun r => (pushed.mp r).2.2.2.2
  intro b
  have past := u.restrictRight s (List.take_prefix (i-1) W)
    (by rw [List.length_take];omega)
    (by intro x hx; have := old x hx; rw [List.length_take];omega)
  exact pushed.mpr ⟨u,lo,hi,past,b⟩

/-- Extra newest saves can be ignored by a test, provided the stronger
world still admits the names read by the block. -/
theorem Real.dropNewest (u : Real (Δ++Γ) K) : Real Γ K := by
  induction Δ with
  | nil => exact u
  | cons a Δ ih => exact ih u.tail

theorem SparseMove.dropNewest {f : ℕ→ℕ} (m : SparseMove (Δ++Γ) i D f) :
    SparseMove Γ i D f := by
  have incl : ∀ x, Names Γ i D x → Names (Δ++Γ) i D x := by
    rintro x (lo|h|hi|h)
    · exact .inl lo
    · exact .inr (.inl (List.mem_append_right _ h))
    · exact .inr (.inr (.inl hi))
    exact .inr (.inr (.inr h))
  refine ⟨m.positive,m.nonshrinking,m.fix,m.tail,?_⟩
  intro x y hx hy lt
  exact m.lt (incl _ hx) (incl _ hy) lt

theorem Block.addNewest (b : Block Γ i D) (c : Clear (Δ++Γ) i D) :
    Block (Δ++Γ) i D := by
  refine ⟨c,?_⟩
  intro B p f m K e u s
  rw [List.map_append] at u
  exact b.2 _ p _ (SparseMove.dropNewest m) _ e u.dropNewest s

#print axioms Real.restrictRight
#print axioms Real.saveAbove
#print axioms Block.addNewest
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
