-- Origin: alexander-open-problems-results, module Alexander313.Carlson.FiniteIsomorphism; 14 of 64 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.PatternTransport

/-! # FiniteIsomorphism

2 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Str:
`IsIso.injOn`, `IsIso.comp`.
-/

noncomputable section

namespace Alexander313.Carlson.Str

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

variable {P : Str α} {Q : Str β} {T : Str γ}

variable {f : α → β} {g : β → γ}

theorem IsIso.injOn (e : IsIso P Q f) : Set.InjOn f P.U := by
  intro x hx y hy hxy
  exact le_antisymm ((e.le_iff hx hy).mp hxy.le) ((e.le_iff hy hx).mp hxy.ge)

/-- Composition retains every carrier, order and relation requirement. -/
theorem IsIso.comp (d : IsIso Q T g) (e : IsIso P Q f) :
    IsIso P T (g ∘ f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.image_image, e.1, d.1]
  · intro x hx y hy hxy
    exact d.2.1 (f x) (e.mem hx) (f y) (e.mem hy) (e.2.1 x hx y hy hxy)
  · intro x hx y hy
    have h := e.2.2 x hx y hy
    have h' := d.2.2 (f x) (e.mem hx) (f y) (e.mem hy)
    exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩

end Alexander313.Carlson.Str

end
