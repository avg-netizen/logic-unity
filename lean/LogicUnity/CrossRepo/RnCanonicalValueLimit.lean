import LogicUnity.CrossRepo.RnII3Canonical313
import LogicUnity.CrossRepo.RnSigmaIntervening
import LogicUnity.CrossRepo.RnHardWallSigma

/-!
# The complete canonical-image cut at sigma and its ordinal index

The full canonical image has the order type `canonicalAnswer 2`. The finite
B sequence is cofinal in its cut below sigma. Since sigma is not in the image,
the least image value above sigma has index equal to the supremum of the B
indices. This is a theorem about the complete image and its established order
isomorphism. It does not identify that least value with a particular code or
assert a correspondence for every Candidate A source.
-/

namespace LogicUnity.CrossRepo.RnCanonicalValueLimit

open OriginalProblems.Patterns Ordinal Proofs.N61

/-- Position in the complete original unmarked canonical-value image. -/
noncomputable def valueIndex {n : ℕ} (v : canonicalRange n) : Ord :=
  (canonicalAnswer_iso n v).val

theorem valueIndex_lt_iff {n : ℕ} (a b : canonicalRange n) :
    valueIndex a < valueIndex b ↔ a.val < b.val :=
  (canonicalAnswer_iso n).lt_iff_lt

theorem valueIndex_le_iff {n : ℕ} (a b : canonicalRange n) :
    valueIndex a ≤ valueIndex b ↔ a.val ≤ b.val :=
  (canonicalAnswer_iso n).le_iff_le

theorem valueIndex_lt_answer {n : ℕ} (a : canonicalRange n) :
    valueIndex a < canonicalAnswer n := (canonicalAnswer_iso n a).property

theorem valueIndex_surjective_below {n : ℕ} {i : Ord} (hi : i < canonicalAnswer n) :
    ∃ a : canonicalRange n, valueIndex a = i := by
  refine ⟨(canonicalAnswer_iso n).symm ⟨i, hi⟩, ?_⟩
  simp [valueIndex]

/-- At a missing raw supremum, the first value above the cut has exactly the
supremum of the complete-image indices of any sequence cofinal in that cut. -/
theorem valueIndex_least_above_iSup {n : ℕ} (f : ℕ → canonicalRange n)
    (hmissing : (⨆ k, (f k).val) ∉ canonicalRange n) (v : canonicalRange n)
    (hv : IsLeast {w : canonicalRange n | (⨆ k, (f k).val) < w.val} v) :
    valueIndex v = ⨆ k, valueIndex (f k) := by
  have hf : ∀ k, (f k).val < v.val := fun k =>
    (Ordinal.le_iSup (fun j => (f j).val) k).trans_lt hv.1
  have hle : (⨆ k, valueIndex (f k)) ≤ valueIndex v :=
    Ordinal.iSup_le fun k => ((valueIndex_lt_iff _ _).2 (hf k)).le
  apply le_antisymm _ hle
  by_contra hnot
  have hlt : (⨆ k, valueIndex (f k)) < valueIndex v := lt_of_not_ge hnot
  obtain ⟨a, ha⟩ := valueIndex_surjective_below (hlt.trans (valueIndex_lt_answer v))
  have hav : a.val < v.val := (valueIndex_lt_iff a v).1 (by simpa only [ha] using hlt)
  have has : a.val < ⨆ k, (f k).val := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with hsa | hsa
    · exact (not_le.2 hav) (hv.2 hsa)
    · exact hmissing (hsa.symm ▸ a.property)
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 has
  have hidx := (valueIndex_lt_iff a (f k)).2 hk
  rw [ha] at hidx
  exact (not_lt.2 (Ordinal.le_iSup (fun j => valueIndex (f j)) k)) hidx

/-- The retained finite B assignments as members of the complete image. -/
noncomputable def B (k : ℕ) : canonicalRange 2 :=
  ⟨RnLimitRowCode.value k,
    ⟨RnLimitIterationCode.encode k, RnLimitIterationCode.encode_pattern k, rfl⟩⟩

theorem iterationSup_not_mem {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    RnLimitIterationCode.iterationSup ∉ canonicalRange 2 := by
  rintro ⟨c, hc, heq⟩
  apply RnHardWallSigma.iterationSup_not_valueIs hR hc
  rw [← heq, ← RnCodedMinima.codeValue_eq_canonical hR hc]
  exact RnCodedMinima.codeValue_valueIs hR hc

/-- Raw cofinality includes every canonical value below sigma, not only values
belonging to previously studied V/W/B/C families. -/
theorem below_iterationSup_iff (v : canonicalRange 2) :
    v.val < RnLimitIterationCode.iterationSup ↔ ∃ k, v.val < (B k).val :=
  Ordinal.lt_iSup_iff

theorem B_index_strictMono {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    StrictMono (fun k => valueIndex (B k)) := by
  intro k l hkl
  exact (valueIndex_lt_iff _ _).2 (RnLimitRowCode.value_strictMono hR hkl)

/-- The literal E indices remain cofinal after passage to complete-image indices. -/
theorem E_index_iSup {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    (⨆ m : ℕ, valueIndex (B (2^(m+1)-1))) = ⨆ k, valueIndex (B k) := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun k => valueIndex (B k)) _
  · apply Ordinal.iSup_le
    intro k
    have hpow : k < 2^(k+1) := (Nat.lt_two_pow_self (n := k)).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ k))
    have hle := (B_index_strictMono hR).monotone (show k ≤ 2^(k+1)-1 by omega)
    exact hle.trans (Ordinal.le_iSup (fun m => valueIndex (B (2^(m+1)-1))) k)

/-- The next value exists in the complete image, is at most the five-point
witness, and obeys the limit-index law. Its identification remains a separate
minimality theorem over all valid codes. -/
theorem exists_least_above_iterationSup {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    ∃ v : canonicalRange 2,
      IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val} v ∧
      v.val ≤ RnSigmaIntervening.value ∧
      valueIndex v = (⨆ k, valueIndex (B k)) ∧
      valueIndex v = (⨆ m : ℕ, valueIndex (B (2^(m+1)-1))) := by
  let S : Set Ord := {x | x ∈ canonicalRange 2 ∧ RnLimitIterationCode.iterationSup < x}
  have hmem : RnSigmaIntervening.value ∈ canonicalRange 2 :=
    ⟨RnSigmaIntervening.code, RnSigmaIntervening.code_pattern, rfl⟩
  obtain ⟨x, hx, hmin⟩ := wellFounded_lt.has_min S
    ⟨RnSigmaIntervening.value, hmem, RnSigmaIntervening.iterationSup_lt_value hR⟩
  let v : canonicalRange 2 := ⟨x, hx.1⟩
  have hv : IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val} v :=
    ⟨hx.2, fun w hw => not_lt.1 (hmin w.val ⟨w.property, hw⟩)⟩
  have hidx : valueIndex v = ⨆ k, valueIndex (B k) :=
    valueIndex_least_above_iSup B (iterationSup_not_mem hR) v hv
  have hbound : v.val ≤ RnSigmaIntervening.value := hv.2 (show
      (⟨RnSigmaIntervening.value, hmem⟩ : canonicalRange 2) ∈
        {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val} from
      RnSigmaIntervening.iterationSup_lt_value hR)
  exact ⟨v, hv, hbound, hidx, hidx.trans (E_index_iSup hR).symm⟩

/-- The concrete counterexample in the complete original canonical image,
with no presentation hypothesis left to supply. -/
theorem canonical_intervening :
    pattern 2 RnSigmaIntervening.code ∧
      RnLimitIterationCode.iterationSup < canonicalValue 2 RnSigmaIntervening.code ∧
      canonicalValue 2 RnSigmaIntervening.code < RnCrossBlockCode.value 2 0 :=
  ⟨RnSigmaIntervening.code_pattern,
    RnSigmaIntervening.iterationSup_lt_value RnWilken313.presents_rows,
    RnSigmaIntervening.value_lt_chain_value RnWilken313.presents_rows⟩

/-- The full canonical cut has a least upper-side value and the exact E-index
limit law. This is an unconditional boundary contract, not its identification. -/
theorem canonical_limit_boundary :
    ∃ v : canonicalRange 2,
      IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val} v ∧
      v.val ≤ RnSigmaIntervening.value ∧
      valueIndex v = (⨆ k, valueIndex (B k)) ∧
      valueIndex v = (⨆ m : ℕ, valueIndex (B (2^(m+1)-1))) :=
  exists_least_above_iterationSup RnWilken313.presents_rows

end LogicUnity.CrossRepo.RnCanonicalValueLimit
