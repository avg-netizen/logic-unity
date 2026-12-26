-- Origin: alexander-open-problems-results, module Alexander313.Carlson.DownwardExistence; 72 of 162 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Alexander313.Carlson.Downward

/-! # DownwardExistence

2 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Str:
`exists_copy_justBelow_rat`, `DownData.exists_rat`.
-/

noncomputable section

namespace Alexander313.Carlson

namespace Str

/-- A finite set in `[a, b)` has an increasing copy just below `a` relative to
any finite set of rational labels containing `a`. -/
theorem exists_copy_justBelow_rat (S X : Finset ℚ) {a b : ℚ}
    (ha : a ∈ S) (hab : a < b)
    (hX : ∀ x ∈ X, a ≤ x ∧ x < b) :
    ∃ (N : Finset ℚ) (g : ℚ → ℚ),
      (∀ n ∈ N, JustBelow S a n) ∧ N.image g = X ∧
      (∀ x ∈ N, ∀ y ∈ N, x < y → g x < g y) := by
  classical
  let L := S.filter (· < a)
  have lower_bound : ∃ c : ℚ, c < a ∧ ∀ q ∈ S, q < a → q ≤ c := by
    by_cases hL : L.Nonempty
    · refine ⟨L.max' hL, (Finset.mem_filter.mp (L.max'_mem hL)).2, ?_⟩
      intro q hq hqa
      exact L.le_max' q (Finset.mem_filter.mpr ⟨hq, hqa⟩)
    · refine ⟨a - 1, by linarith, ?_⟩
      intro q hq hqa
      exact (hL ⟨q, Finset.mem_filter.mpr ⟨hq, hqa⟩⟩).elim
  obtain ⟨c, hca, hc⟩ := lower_bound
  have hden : 0 < b - a + 1 := by linarith
  let t : ℚ := (a - c) / (b - a + 1)
  have ht : 0 < t := div_pos (sub_pos.mpr hca) hden
  have htden : t * (b - a + 1) = a - c := by
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  let f : ℚ → ℚ := fun x => c + t * (x - a + 1)
  let g : ℚ → ℚ := fun y => a - 1 + (y - c) / t
  have hgf (x : ℚ) : g (f x) = x := by
    dsimp only [g, f]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (ne_of_gt ht)]
    ring
  have hf (x : ℚ) (hx : x ∈ X) : c < f x ∧ f x < a := by
    obtain ⟨hax, hxb⟩ := hX x hx
    have hpos : 0 < t * (x - a + 1) := mul_pos ht (by linarith)
    have hlt : t * (x - a + 1) < t * (b - a + 1) :=
      mul_lt_mul_of_pos_left (by linarith) ht
    rw [htden] at hlt
    change c < c + t * (x - a + 1) ∧ c + t * (x - a + 1) < a
    constructor <;> linarith
  let N := X.image f
  refine ⟨N, g, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨ha, (hf x hx).2, fun q hq hqa => (hc q hq hqa).trans_lt (hf x hx).1⟩
  · apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
      rwa [hgf]
    · intro hx
      exact Finset.mem_image.mpr ⟨f x, Finset.mem_image_of_mem f hx, hgf x⟩
  · intro x _ y _ hxy
    change a - 1 + (x - c) / t < a - 1 + (y - c) / t
    have hdiv : (x - c) / t < (y - c) / t :=
      div_lt_div_of_pos_right (sub_lt_sub_right hxy c) ht
    linarith

namespace DownData

variable {α : Type*} [LinearOrder α]

variable {P : Str α} {k : Lvl} {a b : α} {X N : Finset α} {g : α → α}

/-- On rational labels the source hypotheses suffice to construct all of the
placement data for downward reflection; no copy is assumed in advance. -/
theorem exists_rat {P : Str ℚ} {k : Lvl} {a b : ℚ} {X : Finset ℚ}
    (hP : P.IsPattern) (ha : a ∈ P.U) (hb : b ∈ P.U) (hab : a < b)
    (hrel : P.rel k a b) (hX : ∀ x ∈ X, x ∈ P.U ∧ a ≤ x ∧ x < b)
    (hXne : X.Nonempty) : ∃ (N : Finset ℚ) (g : ℚ → ℚ), DownData P k a b X N g := by
  obtain ⟨N, g, hbelow, himage, hmono⟩ :=
    exists_copy_justBelow_rat P.U X ha hab (fun x hx => (hX x hx).2)
  refine ⟨N, g, hP, ha, hb, hab, hrel, hX, hXne, ?_, ?_, ?_, himage, hmono⟩
  · intro n hn
    exact (hbelow n hn).not_mem
  · intro n hn
    exact (hbelow n hn).2.1
  · intro n hn
    exact (hbelow n hn).2.2

end DownData

end Str

end Alexander313.Carlson

end
