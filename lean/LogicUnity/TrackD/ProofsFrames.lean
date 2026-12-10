import LogicUnity.TrackD.ProofsSeeded

/-!
# LogicUnity.TrackD.ProofsFrames

Track D, round 2 (notes D-R02): the first kill-test for D-II.

1. `AlgebraicEpistemicFrame` as supplied constrains nothing (`frame_unconstrained`).
2. Collapse along application without a condition on the sentence is degenerate on every
   seeded table: all indices know the same (`collapse_right_degenerate`,
   `collapse_left_degenerate`).  No law is used.
3. `ElementaryFrame`: application moves index *and* sentence,
   `K_{a*b}(a·φ) ↔ K_b φ`.  If the action on sentences is coherent
   (`a·(b·ψ) = (a*b)·(a·ψ)`), the indices `a*(b*c)` and `(a*b)*(a*c)` know the same
   sentences `a·(b·ψ)` (`elementary_ld_agree`): left self-distributivity is the law this
   schema asks of the indices.
4. The finite wall.  In a seeded left self-distributive table, row `0` is the identity
   and row `−1` is constant (`ld_row_zero`, `ld_row_top`).  Hence a relation on the
   indices that is invariant under every left translation is constant
   (`self_knowledge_trivial`), and such a table is not left cancellative
   (`ld_not_cancellative`).  In a left cancellative structure equality is invariant
   (`eq_invariant_of_cancel`), and so is every relation in a table whose left
   translations are injective — e.g. addition (`add_invariant_eq`).
-/

namespace LogicUnity.TrackD

/-! ### 1. The supplied interface -/

/-- Any left self-distributive operation and any knowledge predicate whatever form an
`AlgebraicEpistemicFrame`: the interface does not link `rel` to `op`. -/
def frame_unconstrained {Idx Sent : Type} (op : Idx → Idx → Idx) (ld : IsLeftDistributive op)
    (knows : Idx → Sent → Prop) : AlgebraicEpistemicFrame Idx Sent :=
  ⟨op, ld, Eq, knows, by rintro a b φ rfl; rfl⟩

/-! ### 2. Unconditional collapse along application -/

variable {N : ℕ} {hpos : 0 < N}

/-- If `K_a φ ↔ K_{a*b} φ` for all `a, b`, all indices of a seeded table agree. -/
theorem collapse_right_degenerate {Sent : Type} (T : SeededTable N hpos)
    (knows : Fin N → Sent → Prop)
    (h : ∀ a b φ, knows a φ ↔ knows (T.op a b) φ) : ∀ a b φ, knows a φ ↔ knows b φ := by
  have key : ∀ φ a, knows a φ ↔ knows (zero hpos) φ := by
    intro φ
    refine cyc_ind_down (hpos := hpos) (zero hpos) Iff.rfl ?_
    intro a ih
    rw [← ih, ← seed_eq T a]
    exact h a (one hpos) φ
  intro a b φ
  rw [key φ a, key φ b]

/-- If `K_b φ ↔ K_{a*b} φ` for all `a, b`, all indices of a seeded table agree. -/
theorem collapse_left_degenerate {Sent : Type} (T : SeededTable N hpos)
    (knows : Fin N → Sent → Prop)
    (h : ∀ a b φ, knows b φ ↔ knows (T.op a b) φ) : ∀ a b φ, knows a φ ↔ knows b φ := by
  have key : ∀ φ a, knows a φ ↔ knows (one hpos) φ := by
    intro φ a
    obtain ⟨a', rfl⟩ := S_surjective (hpos := hpos) a
    rw [← seed_eq T a']
    exact (h a' (one hpos) φ).symm
  intro a b φ
  rw [key φ a, key φ b]

/-! ### 3. Elementary frames -/

/-- Application moves the index and the sentence together. -/
structure ElementaryFrame (Idx Sent : Type) where
  op : Idx → Idx → Idx
  act : Idx → Sent → Sent
  knows : Idx → Sent → Prop
  elem : ∀ a b φ, knows (op a b) (act a φ) ↔ knows b φ

/-- With a coherent action on sentences, the two sides of the left self-distributive law
know the same sentences of the form `a·(b·ψ)`. -/
theorem elementary_ld_agree {Idx Sent : Type} (F : ElementaryFrame Idx Sent)
    (hcoh : ∀ a b ψ, F.act a (F.act b ψ) = F.act (F.op a b) (F.act a ψ)) (a b c : Idx) (ψ : Sent) :
    F.knows (F.op a (F.op b c)) (F.act a (F.act b ψ)) ↔
      F.knows (F.op (F.op a b) (F.op a c)) (F.act a (F.act b ψ)) := by
  rw [F.elem a (F.op b c), F.elem b c, hcoh, F.elem (F.op a b) (F.op a c), F.elem a c]

/-- A relation on the indices is *invariant* when every left translation preserves and
reflects it: the elementary frame of a structure acting on itself. -/
def Invariant {α : Type} (op : α → α → α) (R : α → α → Prop) : Prop :=
  ∀ a b c, R (op a b) (op a c) ↔ R b c

/-- The self-frame of an invariant relation. -/
def selfFrame {α : Type} (op : α → α → α) (R : α → α → Prop) (h : Invariant op R) :
    ElementaryFrame α α := ⟨op, op, R, h⟩

/-- The self-frame is coherent exactly by left self-distributivity. -/
theorem selfFrame_coherent {α : Type} (op : α → α → α) (R : α → α → Prop) (h : Invariant op R)
    (hld : IsLeftDistributive op) (a b ψ : α) :
    (selfFrame op R h).act a ((selfFrame op R h).act b ψ) =
      (selfFrame op R h).act ((selfFrame op R h).op a b) ((selfFrame op R h).act a ψ) :=
  hld a b ψ

theorem eq_invariant_of_cancel {α : Type} (op : α → α → α)
    (hc : ∀ a b c, op a b = op a c → b = c) : Invariant op Eq :=
  fun a b c => ⟨hc a b c, fun h => by rw [h]⟩

/-! ### 4. The finite wall -/

section wall

variable (T : SeededTable N hpos) (hld : IsLeftDistributive T.op)

include hld in
theorem ld_step (a b : Fin N) : T.op a (S hpos b) = T.op (T.op a b) (S hpos a) := by
  have h := hld a b (one hpos)
  simp only [seed_eq] at h
  exact h

include hld in
/-- Row `0` of a seeded left self-distributive table is the identity. -/
theorem ld_row_zero (b : Fin N) : T.op (zero hpos) b = b := by
  refine cyc_ind (hpos := hpos) (Q := fun b => T.op (zero hpos) b = b) (one hpos) ?_ ?_ b
  · rw [seed_eq, S_zero]
  · intro b ih
    rw [ld_step T hld, ih, S_zero, seed_eq]

include hld in
/-- Row `−1` of a seeded left self-distributive table is constant, with value `0`. -/
theorem ld_row_top {z : Fin N} (hz : S hpos z = zero hpos) (b : Fin N) :
    T.op z b = zero hpos := by
  refine cyc_ind (hpos := hpos) (Q := fun b => T.op z b = zero hpos) (one hpos) ?_ ?_ b
  · rw [seed_eq, hz]
  · intro b ih
    rw [ld_step T hld, ih, hz, ld_row_zero T hld]

include hld in
/-- **The finite wall**: on a seeded left self-distributive table, a relation invariant
under all left translations is constant. -/
theorem self_knowledge_trivial (R : Fin N → Fin N → Prop) (hR : Invariant T.op R) :
    ∀ b c, R b c ↔ R (zero hpos) (zero hpos) := by
  obtain ⟨z, hz⟩ := S_surjective (hpos := hpos) (zero hpos)
  intro b c
  have h := hR z b c
  rw [ld_row_top T hld hz, ld_row_top T hld hz] at h
  exact h.symm

include hld in
/-- A seeded left self-distributive table with `N ≥ 2` is not left cancellative. -/
theorem ld_not_cancellative (hN : 2 ≤ N) :
    ¬ ∀ a b c, T.op a b = T.op a c → b = c := by
  intro hc
  obtain ⟨z, hz⟩ := S_surjective (hpos := hpos) (zero hpos)
  have h := hc z (S hpos (zero hpos)) (zero hpos)
    (by rw [ld_row_top T hld hz, ld_row_top T hld hz])
  exact S_ne hN _ h

end wall

/-- Contrast: in the associative seeded table with right identity (addition), equality is an
invariant relation, so its self-frame is not trivial. -/
theorem add_invariant_eq (hN : 2 ≤ N) (T : SeededTable N hpos) (ha : IsAssociative T.op)
    (hz : ∀ a, T.op a (zero hpos) = a) : Invariant T.op Eq := by
  apply eq_invariant_of_cancel
  -- left translations of a flat table are injective: use `a * b = a + b`
  have hadd := associative_cyclic_table_is_add hpos hN T ha hz
  intro a b c h
  have hv : (a.val + b.val) % N = (a.val + c.val) % N := by rw [← hadd, ← hadd, h]
  ext
  have hb := b.isLt
  have hc := c.isLt
  have ha' := a.isLt
  -- reduce both sides by cases on wrap-around
  rcases Nat.lt_or_ge (a.val + b.val) N with h1 | h1 <;>
  rcases Nat.lt_or_ge (a.val + c.val) N with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod h2,
      Nat.mod_eq_of_lt (by omega)] at hv; omega

end LogicUnity.TrackD

#print axioms LogicUnity.TrackD.collapse_right_degenerate
#print axioms LogicUnity.TrackD.elementary_ld_agree
#print axioms LogicUnity.TrackD.ld_row_top
#print axioms LogicUnity.TrackD.self_knowledge_trivial
#print axioms LogicUnity.TrackD.ld_not_cancellative
#print axioms LogicUnity.TrackD.add_invariant_eq
