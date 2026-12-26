-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCodedMinima; 79 of 240 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnWrappingMinima
import Proofs.N61.OrderTwoSourceBridge

/-! # RnCodedMinima

10 of the 22 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCodedMinima:
`codeValue`, `code_coverable_of_pattern`, `codeValue_valueIs`, `codeValue_eq_canonical`.
-/

namespace LogicUnity.CrossRepo.RnCodedMinima

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnExtentSuccessor

open LogicUnity.CrossRepo.RnWrappingMinima

open Proofs.N27 Proofs.N61

/-- Retain the original size and positive row constraints on their finite carrier. -/
def codePat (c : ℕ) : Pat2 where
  n := size c
  rel k i j := OriginalProblems.Patterns.rel c k i.val j.val

/-- The adapter preserves exactly the original positive covering condition
at level two. Row zero follows from strict increase and its presentation. -/
theorem cov_codePat_iff {rows : Rows}
    (hzero : ∀ a b, rows 0 a b ↔ a ≤ b) (c : ℕ)
    (f : Fin (size c) → Ord) :
    Cov rows (codePat c) f ↔ covers rows 2 c f := by
  constructor
  · rintro ⟨hf, hrel⟩
    refine ⟨hf, ?_⟩
    intro k hk i j hij
    by_cases hk0 : k = 0
    · subst k
      have hindex : i ≤ j := by
        simpa [OriginalProblems.Patterns.rel] using hij
      exact (hzero _ _).2 (hf.monotone hindex)
    · have hk12 : k = 1 ∨ k = 2 := by omega
      exact hrel k hk12 i j hij
  · rintro ⟨hf, hrel⟩
    refine ⟨hf, ?_⟩
    intro k hk i j hij
    exact hrel k (by rcases hk with rfl | rfl <;> decide) i j hij

/-- The last carrier index is determined by the unmarked finite order. -/
def codeTop (c : ℕ) (hc : 0 < size c) : Fin (size c) :=
  ⟨size c - 1, by omega⟩

theorem codeTop_greatest (c : ℕ) (hc : 0 < size c) (i : Fin (size c)) :
    i ≤ codeTop c hc := by
  have hi := i.isLt
  change i.val ≤ size c - 1
  omega

/-- Coordinate minima in the original code carrier. -/
noncomputable def codeMinimum (rows : Rows) (c : ℕ) : Fin (size c) → Ord :=
  minimumMap rows (codePat c)

/-- Read the greatest coordinate; the empty-code convention is unused on valid
patterns. No root or interior point is selected as the ordinal value. -/
noncomputable def codeValue (rows : Rows) (c : ℕ) : Ord :=
  if hc : 0 < size c then codeMinimum rows c (codeTop c hc) else 0

/-- Scalar minimum attainment needs no restriction on the second-row targets.
This is the original unmarked `valueIs`, obtained through the exact cover adapter. -/
theorem codeValue_valueIs_of_coverable
    {rows : Rows} (hzero : ∀ a b, rows 0 a b ↔ a ≤ b)
    {c : ℕ} (hc : 0 < size c) (hne : ∃ f, covers rows 2 c f) :
    valueIs rows 2 c (codeValue rows c) := by
  have hP : ∃ f, Cov rows (codePat c) f := by
    obtain ⟨f, hf⟩ := hne
    exact ⟨f, (cov_codePat_iff hzero c f).2 hf⟩
  have hL := leastVal_isLeast_extent (codeTop c hc) (codeTop_greatest c hc) hP
  change IsLeast {β | ∃ f, covers rows 2 c f ∧ IsGreatest (Set.range f) β} _
  simp only [codeValue, dif_pos hc, codeMinimum, minimumMap]
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hmax⟩ := hL.1
    exact ⟨f, (cov_codePat_iff hzero c f).1 hf, hmax⟩
  · rintro β ⟨f, hf, hmax⟩
    exact hL.2 ⟨f, (cov_codePat_iff hzero c f).2 hf, hmax⟩

/-- Every valid order-two code has a cover in every actual pure-R₂
presentation. The upstream unmarked-value theorem supplies a canonical cover,
and uniqueness of the semantic presentation transfers it. -/
theorem code_coverable_of_pattern {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c) :
    ∃ f, covers rows 2 c f := by
  obtain ⟨f, hf, _⟩ := (orderTwo_value_actual hc).1
  refine ⟨f, hf.1, ?_⟩
  intro k hk i j hij
  exact (presents_unique hR (presents_canon _ _) (f j) k (Or.inr hk) (f i)).2
    (hf.2 k hk i j hij)

/-- The adapted value satisfies the original unmarked specification on every
valid pure order-two code, without the structural filter. -/
theorem codeValue_valueIs {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c) :
    valueIs rows 2 c (codeValue rows c) :=
  codeValue_valueIs_of_coverable hR.1 hc.1 (code_coverable_of_pattern hR hc)

/-- Agreement with the original canonical order-two least maximum. -/
theorem codeValue_eq_canonical {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c) :
    codeValue rows c = canonicalValue 2 c :=
  orderTwo_value_eq_any hR hc (codeValue_valueIs hR hc)

end LogicUnity.CrossRepo.RnCodedMinima
