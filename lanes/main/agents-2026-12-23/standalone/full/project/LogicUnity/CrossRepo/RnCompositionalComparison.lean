-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCompositionalComparison; 62 of 380 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnCompositionalCode

/-! # RnCompositionalComparison

9 of the 33 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCompositionalComparison:
`Realizes`, `top`, `value_attained`, `value_le`.
-/

namespace LogicUnity.CrossRepo.RnCompositionalComparison

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnCompositionalCode

open Proofs.N61

/-- The same serial positive covers on the explicit `3*k+n` carrier. -/
def Realizes (rows : Rows) (k n : ℕ) (f : Fin (3 * k + n) → Ord) : Prop :=
  StrictMono f ∧
    (∀ i j, first k i.val j.val → rows 1 (f i) (f j)) ∧
    (∀ i j, second k i.val j.val → rows 2 (f i) (f j))

/-- The last index, designated solely by the ordinary finite order. -/
def top (k n : ℕ) (h : 0 < 3 * k + n) : Fin (3 * k + n) :=
  ⟨3 * k + n - 1, by omega⟩

theorem top_greatest (k n : ℕ) (h : 0 < 3 * k + n) (i : Fin (3 * k + n)) :
    i ≤ top k n h := by
  have := i.isLt
  change i.val ≤ 3 * k + n - 1
  omega

def toCodeIndex (k n : ℕ) (i : Fin (3 * k + n)) : Fin (size (serialCode k n)) :=
  ⟨i.val, by rw [serialCode_size]; exact i.isLt⟩

def fromCodeIndex (k n : ℕ) (i : Fin (size (serialCode k n))) : Fin (3 * k + n) :=
  ⟨i.val, by rw [← serialCode_size]; exact i.isLt⟩

theorem realizes_of_covers {rows : Rows} {k n : ℕ}
    {f : Fin (size (serialCode k n)) → Ord} (hf : covers rows 2 (serialCode k n) f) :
    Realizes rows k n (f ∘ toCodeIndex k n) := by
  refine ⟨fun i j hij => hf.1 hij, ?_, ?_⟩
  · intro i j h
    exact hf.2 1 (by decide) _ _ ((serialCode_first i.isLt j.isLt).2 h)
  · intro i j h
    exact hf.2 2 le_rfl _ _ ((serialCode_second i.isLt j.isLt).2 h)

theorem covers_of_realizes {rows : Rows}
    (hzero : ∀ a b, rows 0 a b ↔ a ≤ b) {k n : ℕ}
    {f : Fin (3 * k + n) → Ord} (hf : Realizes rows k n f) :
    covers rows 2 (serialCode k n) (f ∘ fromCodeIndex k n) := by
  refine ⟨fun i j hij => hf.1 hij, ?_⟩
  intro r hr i j hij
  have hi : i.val < 3 * k + n := (fromCodeIndex k n i).isLt
  have hj : j.val < 3 * k + n := (fromCodeIndex k n j).isLt
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hle : fromCodeIndex k n i ≤ fromCodeIndex k n j := by
      simpa [rel, fromCodeIndex] using hij
    exact (hzero _ _).2 (hf.1.monotone hle)
  · exact hf.2.1 _ _ ((serialCode_first hi hj).1 hij)
  · exact hf.2.2 _ _ ((serialCode_second hi hj).1 hij)

/-- Some explicit-carrier cover attains the original unmarked value. -/
theorem value_attained {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hpos : 0 < 3 * k + n) :
    ∃ f, Realizes rows k n f ∧ f (top k n hpos) = value k n := by
  obtain ⟨g, hg, hmax⟩ := (value_spec hR hpos).1
  let f := g ∘ toCodeIndex k n
  have hf : Realizes rows k n f := realizes_of_covers hg
  refine ⟨f, hf, le_antisymm (hmax.2 ⟨_, rfl⟩) ?_⟩
  obtain ⟨i, hi⟩ := hmax.1
  have hle := hf.1.monotone (top_greatest k n hpos (fromCodeIndex k n i))
  change g i ≤ f (top k n hpos) at hle
  exact hi ▸ hle

/-- Every explicit-carrier cover bounds the original unmarked value. -/
theorem value_le {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hpos : 0 < 3 * k + n)
    {f : Fin (3 * k + n) → Ord} (hf : Realizes rows k n f) :
    value k n ≤ f (top k n hpos) := by
  apply (value_spec hR hpos).2
  refine ⟨f ∘ fromCodeIndex k n, covers_of_realizes hR.1 hf, ?_, ?_⟩
  · exact ⟨toCodeIndex k n (top k n hpos), rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hf.1.monotone (top_greatest k n hpos _)

end LogicUnity.CrossRepo.RnCompositionalComparison
