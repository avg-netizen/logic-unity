-- Origin: alexander-open-problems-results, module Alexander313.Carlson.CoveringRigidity; 37 of 87 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.Rules

/-! # CoveringRigidity

3 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Str:
`Valid.le_of_coversInto`.
-/

noncomputable section

namespace Alexander313.Carlson

namespace Str

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A covering into a finite structure composes with an ordinal covering of
that structure. -/
theorem CoversInto.comp_coveringR {P : Str α} {Q : Str β}
    {f : α → β} {g : β → Ordinal.{0}}
    (hf : CoversInto P Q f) (hg : CoveringR Q g) :
    CoveringR P (g ∘ f) :=
  hf.2.comp
    (fun x hx y hy => hg.1 (f x) (hf.1 x hx) (f y) (hf.1 y hy))
    (fun x hx y hy => hg.2.1 (f x) (hf.1 x hx) (f y) (hf.1 y hy))
    (fun x hx y hy => hg.2.2 (f x) (hf.1 x hx) (f y) (hf.1 y hy))

/-- At any specified point, some ordinal covering attains the least image
among all ordinal coverings of a covered structure. -/
theorem Covered.exists_minimal_at {P : Str α} (hP : Covered P) (x : α) :
    ∃ h : α → Ordinal.{0}, CoveringR P h ∧
      ∀ g : α → Ordinal.{0}, CoveringR P g → h x ≤ g x := by
  obtain ⟨h₀, hh₀⟩ := hP
  let S : Set Ordinal.{0} :=
    {ξ | ∃ h : α → Ordinal.{0}, CoveringR P h ∧ h x = ξ}
  obtain ⟨ξ, ⟨h, hh, hξ⟩, hmin⟩ :=
    Ordinal.lt_wf.has_min S ⟨h₀ x, h₀, hh₀, rfl⟩
  refine ⟨h, hh, fun g hg => ?_⟩
  rw [hξ]
  exact not_lt.mp (hmin (g x) ⟨g, hg, rfl⟩)

/-- Lemma 14.6 in its stronger validity form: every covering of a covered
structure into a valid extension is pointwise inflationary on the base. -/
theorem Valid.le_of_coversInto {P Q : Str α} (hv : Valid P Q)
    (hP : Covered P) {f : α → α} (hf : CoversInto P Q f)
    {x : α} (hx : x ∈ P.U) : x ≤ f x := by
  by_contra hnot
  have hfx : f x < x := not_le.mp hnot
  obtain ⟨h, hh, hmin⟩ := hP.exists_minimal_at x
  obtain ⟨g, hg, hext⟩ := hv.2 h hh
  have hlt : (g ∘ f) x < h x := by
    change g (f x) < h x
    rw [← hext x hx]
    exact hg.1 (f x) (hf.1 x hx) x (hv.1.1 hx) hfx
  exact (not_lt.mpr (hmin (g ∘ f) (hf.comp_coveringR hg))) hlt

end Str

end Alexander313.Carlson

end
