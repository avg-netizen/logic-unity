-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCanonicalValueLimit; 16 of 146 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.RnLimitIterationCode
import Proofs.N61.II3Reduction

/-! # RnCanonicalValueLimit

5 of the 14 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCanonicalValueLimit:
`valueIndex`, `valueIndex_lt_iff`, `valueIndex_lt_answer`, `valueIndex_surjective_below`.
-/

namespace LogicUnity.CrossRepo.RnCanonicalValueLimit

open OriginalProblems.Patterns Ordinal Proofs.N61

/-- Position in the complete original unmarked canonical-value image. -/
noncomputable def valueIndex {n : ℕ} (v : canonicalRange n) : Ord :=
  (canonicalAnswer_iso n v).val

theorem valueIndex_lt_iff {n : ℕ} (a b : canonicalRange n) :
    valueIndex a < valueIndex b ↔ a.val < b.val :=
  (canonicalAnswer_iso n).lt_iff_lt

theorem valueIndex_lt_answer {n : ℕ} (a : canonicalRange n) :
    valueIndex a < canonicalAnswer n := (canonicalAnswer_iso n a).property

theorem valueIndex_surjective_below {n : ℕ} {i : Ord} (hi : i < canonicalAnswer n) :
    ∃ a : canonicalRange n, valueIndex a = i := by
  refine ⟨(canonicalAnswer_iso n).symm ⟨i, hi⟩, ?_⟩
  simp [valueIndex]

/-- The retained finite B assignments as members of the complete image. -/
noncomputable def B (k : ℕ) : canonicalRange 2 :=
  ⟨RnLimitRowCode.value k,
    ⟨RnLimitIterationCode.encode k, RnLimitIterationCode.encode_pattern k, rfl⟩⟩

end LogicUnity.CrossRepo.RnCanonicalValueLimit
