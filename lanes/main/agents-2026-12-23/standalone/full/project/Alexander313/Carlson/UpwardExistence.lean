-- Origin: alexander-open-problems-results, module Alexander313.Carlson.UpwardExistence; 64 of 145 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.DownwardExistence
import Alexander313.Carlson.Upward

/-! # UpwardExistence

1 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Str.UpData:
`exists_rat`.
-/

noncomputable section

namespace Alexander313.Carlson

namespace Str

namespace UpData

variable {α : Type*} [LinearOrder α]

variable {P Q : Str α} {a b : α} {N : Finset α} {g : α → α}

/-- The source hypotheses suffice to place an upward copy on rational labels. -/
theorem exists_rat {P Q : Str ℚ} {a b : ℚ}
    (hQ : Q.IsPattern) (hcont : Continuous P Q) (hext : ExtensionAt P Q a)
    (hb : b ∈ P.U) (hab : a < b) (hrel : P.r₂ a b) :
    ∃ (N : Finset ℚ) (g : ℚ → ℚ), UpData P Q a b N g := by
  classical
  let X := Q.U \ P.U
  have hXne : X.Nonempty := by
    obtain ⟨x, hxQ, hxP⟩ := hext.2.2.1
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxQ, hxP⟩⟩
  have hXa (x : ℚ) (hx : x ∈ X) : x < a := by
    obtain ⟨hxQ, hxP⟩ := Finset.mem_sdiff.mp hx
    exact (hext.2.2.2 x hxQ hxP).2.1
  let m := X.min' hXne
  have hma : m < a := hXa m (X.min'_mem hXne)
  let f : ℚ → ℚ := fun x => b + (x - m)
  let c : ℚ := b + (a - m)
  let Y := X.image f
  have hbc : b < c := by
    dsimp only [c]
    linarith
  have hY (y : ℚ) (hy : y ∈ Y) : b ≤ y ∧ y < c := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hmx : m ≤ x := X.min'_le x hx
    have hxa : x < a := hXa x hx
    change b ≤ b + (x - m) ∧ b + (x - m) < b + (a - m)
    constructor <;> linarith
  obtain ⟨N, g', hbelow, himage, hmono⟩ := exists_copy_justBelow_rat P.U Y hb hbc hY
  let g : ℚ → ℚ := fun n => m + (g' n - b)
  have hundo (x : ℚ) : m + (f x - b) = x := by
    dsimp only [f]
    ring
  refine ⟨N, g, hQ, hcont, hext, hb, hab, hrel, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact (hbelow n hn).not_mem
  · intro n hn
    exact (hbelow n hn).2.1
  · intro n hn
    exact (hbelow n hn).2.2
  · change N.image g = X
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      have hgn : g' n ∈ Y := by
        rw [← himage]
        exact Finset.mem_image_of_mem g' hn
      obtain ⟨z, hz, hzg⟩ := Finset.mem_image.mp hgn
      change m + (g' n - b) ∈ X
      rw [← hzg, hundo]
      exact hz
    · intro hx
      have hfx : f x ∈ N.image g' := by
        rw [himage]
        exact Finset.mem_image_of_mem f hx
      obtain ⟨n, hn, hnfx⟩ := Finset.mem_image.mp hfx
      refine Finset.mem_image.mpr ⟨n, hn, ?_⟩
      change m + (g' n - b) = x
      rw [hnfx, hundo]
  · intro x hx y hy hxy
    change m + (g' x - b) < m + (g' y - b)
    have hxy' := hmono x hx y hy hxy
    linarith

end UpData

end Str

end Alexander313.Carlson

end
