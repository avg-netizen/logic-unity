-- Origin: logic-unity, module LogicUnity.CrossRepo.RnExtentSuccessor; 46 of 166 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnCorrespondenceCap

/-! # RnExtentSuccessor

7 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnExtentSuccessor:
`leastVal_attained`, `leastVal_le`, `leastVal_isLeast_extent`, `appendMap`, `appendMap_castSucc`,
`appendMap_last`, `appendMap_strictMono`.
-/

namespace LogicUnity.CrossRepo.RnExtentSuccessor

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnCorrespondenceCap

/-- The infimum used for a least coordinate is realized by some cover. This does
not assert that all coordinatewise infima occur in one common cover. -/
theorem leastVal_attained {rows : Rows} {P : Pat2} (d : Fin P.n)
    (hne : ∃ f, Cov rows P f) :
    ∃ f, Cov rows P f ∧ f d = leastVal rows P d := by
  obtain ⟨f, hf⟩ := hne
  exact csInf_mem (s := {x | ∃ g, Cov rows P g ∧ g d = x}) ⟨f d, f, hf, rfl⟩

theorem leastVal_le {rows : Rows} {P : Pat2} (d : Fin P.n)
    {f : Fin P.n → Ord} (hf : Cov rows P f) : leastVal rows P d ≤ f d :=
  csInf_le' ⟨f, hf, rfl⟩

/-- A designated greatest index reads the least attainable maximum, which is the
extent convention, independently of any pointwise-minimal-cover property. -/
theorem leastVal_isLeast_extent {rows : Rows} {P : Pat2} (d : Fin P.n)
    (hd : ∀ i, i ≤ d) (hne : ∃ f, Cov rows P f) :
    IsLeast {x | ∃ f, Cov rows P f ∧ IsGreatest (Set.range f) x}
      (leastVal rows P d) := by
  obtain ⟨f, hf, hfd⟩ := leastVal_attained d hne
  constructor
  · refine ⟨f, hf, ?_⟩
    rw [← hfd]
    refine ⟨⟨d, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hf.1.monotone (hd i)
  · rintro x ⟨g, hg, hx⟩
    exact (leastVal_le d hg).trans (hx.2 ⟨d, rfl⟩)

/-- Extend a labeling by the prescribed value of the new last point. -/
def appendMap {n : ℕ} (f : Fin n → Ord) (top : Ord) (i : Fin (n + 1)) : Ord :=
  if hi : i.val < n then f ⟨i.val, hi⟩ else top

@[simp] theorem appendMap_castSucc {n : ℕ} (f : Fin n → Ord) (top : Ord) (i : Fin n) :
    appendMap f top i.castSucc = f i := by
  simp [appendMap, i.isLt]

@[simp] theorem appendMap_last {n : ℕ} (f : Fin n → Ord) (top : Ord) :
    appendMap f top (Fin.last n) = top := by
  simp [appendMap]

theorem appendMap_strictMono {n : ℕ} {f : Fin n → Ord} (hf : StrictMono f)
    {top : Ord} (htop : ∀ i, f i < top) : StrictMono (appendMap f top) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simp only [appendMap, dif_pos hi, dif_pos hj]
      exact hf hij
    · simp only [appendMap, dif_pos hi, dif_neg hj]
      exact htop _
  · have hji := j.isLt
    omega

end LogicUnity.CrossRepo.RnExtentSuccessor
