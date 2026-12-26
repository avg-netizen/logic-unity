-- Origin: alexander-open-problems-results, module Alexander313.Carlson.Exactness; 46 of 160 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.GeneratingRules

/-! # Exactness

8 of the 18 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Str:
`initialSpan`, `mem_initialSpan`, `initialSpan_isSub`, `kCorrect_one_iff_no_crossing`,
`initialSpan_correct_iff`, `Exact`, `Exact.isSub`, `Exact.source_pattern`.
-/

noncomputable section

namespace Alexander313.Carlson.Str

variable {α : Type*} [LinearOrder α]

/-- The initial span through a finite carrier, including its empty case. -/
def initialSpan (Q : Str α) (U : Finset α) : Str α :=
  Q.restrict (Q.U.filter (fun x => ∃ p ∈ U, x ≤ p))

@[simp] theorem mem_initialSpan {Q : Str α} {U : Finset α} {x : α} :
    x ∈ (Q.initialSpan U).U ↔ x ∈ Q.U ∧ ∃ p ∈ U, x ≤ p := by
  simp [initialSpan, restrict]

theorem initialSpan_isSub (Q : Str α) (U : Finset α) : IsSub (Q.initialSpan U) Q :=
  Q.restrict_isSub (Finset.filter_subset _ _)

/-- For an initial subcarrier, correctness says exactly that no first
edge can cross its boundary. -/
theorem kCorrect_one_iff_no_crossing {Q : Str α} {U : Finset α}
    (hU : U ⊆ Q.U)
    (hlower : ∀ x ∈ Q.U, ∀ p ∈ U, x ≤ p → x ∈ U) :
    KCorrect (Q.restrict U) Q .one ↔
      ∀ x ∈ U, ∀ y ∈ Q.U, Q.r₁ x y → y ∈ U := by
  constructor
  · intro hc x hx y hy hxy
    by_cases hle : y ≤ x
    · exact hlower y hy x hx hle
    · obtain ⟨p, hp, _⟩ := hc x x y (hU hx) hy
        ⟨hx, le_rfl, fun _ _ h => h⟩ (lt_of_not_ge hle) hxy
      exact hlower y hy p hp.1 hp.2.1
  · intro hclosed p x y hx hy hp hpy hxy
    have hxU := hlower x hx p hp.1 hp.2.1
    have hpx : p = x := hp.unique ⟨hxU, le_rfl, fun _ _ h => h⟩
    subst p
    have hyU := hclosed x hxU y hy hxy
    exact ⟨y, ⟨hyU, le_rfl, fun _ _ h => h⟩, hxy⟩

theorem initialSpan_correct_iff (Q : Str α) (U : Finset α) :
    KCorrect (Q.initialSpan U) Q .one ↔
      ∀ x ∈ (Q.initialSpan U).U, ∀ y ∈ Q.U, Q.r₁ x y →
        y ∈ (Q.initialSpan U).U :=
  kCorrect_one_iff_no_crossing (Finset.filter_subset _ _)
    (fun x hx p hp hxp => by
      obtain ⟨_, q, hq, hpq⟩ := mem_initialSpan.mp hp
      exact mem_initialSpan.mpr ⟨hx, q, hq, hxp.trans hpq⟩)

/-- Carlson's Definition 15.5, with the initial span avoiding an
undefined maximum for the empty pattern. -/
structure Exact (P Q : Str α) : Prop where
  pattern : Q.IsPattern
  generates : Generates P (Q.initialSpan P.U)
  correct : KCorrect (Q.initialSpan P.U) Q .one

namespace Exact

variable {P Q R : Str α}

/-- Lemma 15.6(3): exactness includes an actual induced subpattern. -/
theorem isSub (h : Exact P Q) : IsSub P Q :=
  h.generates.isSub.trans (Q.initialSpan_isSub P.U)

theorem source_pattern (h : Exact P Q) : P.IsPattern := h.generates.source_pattern

end Exact

end Alexander313.Carlson.Str

end
