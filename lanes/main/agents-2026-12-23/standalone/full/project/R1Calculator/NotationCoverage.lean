-- Origin: logic-lineages-papers, module R1Calculator.NotationCoverage; 37 of 116 lines, cut by cut.py.
-- Author: no record of the author.
import Mathlib.SetTheory.Ordinal.Notation

/-! # NotationCoverage

4 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace R1Calculator:
`exists_nf_repr_of_lt`, `exists_nf_repr_of_le`, `exists_nonote_repr_of_lt`, `exists_nonote_repr_of_le`.
-/

namespace R1Calculator

/-- Initial-segment coverage for ACTUAL ordinals, not merely smaller notations. -/
theorem exists_nf_repr_of_lt : ∀ {b : ONote}, b.NF →
    ∀ {δ : Ordinal.{0}}, δ < b.repr → ∃ a : ONote, a.NF ∧ a.repr = δ := by
  intro b
  refine (InvImage.wf ONote.repr Ordinal.lt_wf).induction
    (C := fun b => b.NF → ∀ {δ : Ordinal.{0}}, δ < b.repr →
      ∃ a : ONote, a.NF ∧ a.repr = δ) b ?_
  intro b ih hb δ hδ
  have hs := ONote.fundamentalSequence_has_prop b
  rcases hfs : b.fundamentalSequence with (⟨_ | a⟩ | f) <;>
    rw [hfs, ONote.FundamentalSequenceProp] at hs
  · subst b
    simp at hδ
  · obtain ⟨hrep, hnf⟩ := hs
    have hab : a.repr < b.repr := by
      rw [hrep]
      exact Order.lt_succ _
    rw [hrep] at hδ
    rcases lt_or_eq_of_le (Order.le_of_lt_succ hδ) with hlt | heq
    · exact ih a hab (hnf hb) hlt
    · exact ⟨a, hnf hb, heq.symm⟩
  · obtain ⟨i, hi⟩ := hs.2.2 δ hδ
    exact ih (f i) (hs.2.1 i).2.1 ((hs.2.1 i).2.2 hb) hi

/-- Including the upper endpoint adds the original normal notation itself. -/
theorem exists_nf_repr_of_le {b : ONote} (hb : b.NF) {δ : Ordinal.{0}}
    (hδ : δ ≤ b.repr) : ∃ a : ONote, a.NF ∧ a.repr = δ := by
  rcases lt_or_eq_of_le hδ with hlt | heq
  · exact exists_nf_repr_of_lt hb hlt
  · exact ⟨b, hb, heq.symm⟩

theorem exists_nonote_repr_of_lt (b : NONote) {δ : Ordinal.{0}}
    (hδ : δ < b.repr) : ∃ a : NONote, a.repr = δ := by
  obtain ⟨a, ha, hrepr⟩ := exists_nf_repr_of_lt b.2 hδ
  exact ⟨⟨a, ha⟩, hrepr⟩

theorem exists_nonote_repr_of_le (b : NONote) {δ : Ordinal.{0}}
    (hδ : δ ≤ b.repr) : ∃ a : NONote, a.repr = δ := by
  obtain ⟨a, ha, hrepr⟩ := exists_nf_repr_of_le b.2 hδ
  exact ⟨⟨a, ha⟩, hrepr⟩

end R1Calculator
