import LogicUnity.CrossRepo.RnCompositionalAlgorithm
import LogicUnity.CrossRepo.RnCrossBlockAlgorithm
import LogicUnity.CrossRepo.RnCrossBlockRange

/-!
# Original-code comparison on the union of serial and interacting unit images

Admission is exactly the union of both numeric encoder images. The shared
one-unit family is assigned to the serial branch. Every remaining interacting
code lies above every serial value. The complete restricted value quotient
has order type omega-squared times two, with the original all-row contract.
-/

namespace LogicUnity.CrossRepo.RnCrossBlockMixed

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCompositionalRange (SerialImage)
open LogicUnity.CrossRepo.RnCrossBlockRange (MixedImage mixedImageValueOrderIso)
open Proofs.N61

/-- Exact admission for the union, including the common singleton family once. -/
def admit (c : ℕ) : Bool :=
  RnCompositionalAlgorithm.admit c || RnCrossBlockAlgorithm.admit c

theorem admit_spec (c : ℕ) : admit c = true ↔ MixedImage c := by
  rw [admit, Bool.or_eq_true, RnCompositionalAlgorithm.admit_spec,
    RnCrossBlockAlgorithm.admit_spec]
  constructor
  · rintro (hs | ⟨k, n, hk, he⟩)
    · exact Or.inl hs
    · by_cases h1 : k = 1
      · subst k
        exact Or.inl ⟨1, n, by decide, he.trans (RnCrossBlockCode.chainCode_one n)⟩
      · exact Or.inr ⟨k, n, by omega, he⟩
  · rintro (hs | ⟨k, n, hk, he⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨k, n, by omega, he⟩

theorem admit_pattern {c : ℕ} (hc : admit c = true) : pattern 2 c :=
  RnCrossBlockRange.mixedImage_pattern ((admit_spec c).1 hc)

/-- An admitted code outside the serial branch belongs to the interacting branch. -/
theorem interacting_of_not_serial {c : ℕ} (hc : admit c = true)
    (hs : RnCompositionalAlgorithm.admit c ≠ true) :
    RnCrossBlockAlgorithm.admit c = true := by
  have h : RnCompositionalAlgorithm.admit c = true ∨ RnCrossBlockAlgorithm.admit c = true := by
    simpa only [admit, Bool.or_eq_true] using hc
  exact h.resolve_left hs

/-- Excluding the serial image excludes the duplicate one-unit interacting case. -/
theorem at_least_two_of_not_serial {c : ℕ} (hc : admit c = true)
    (hs : RnCompositionalAlgorithm.admit c ≠ true) :
    ∃ k n, 2 ≤ k ∧ c = RnCrossBlockCode.chainCode k n := by
  obtain ⟨k, n, hk, he⟩ :=
    (RnCrossBlockAlgorithm.admit_spec c).1 (interacting_of_not_serial hc hs)
  have hn : k ≠ 1 := by
    rintro rfl
    exact hs ((RnCompositionalAlgorithm.admit_spec c).2
      ⟨1, n, by decide, he.trans (RnCrossBlockCode.chainCode_one n)⟩)
  exact ⟨k, n, by omega, he⟩

/-- The order between the two disjoint admission branches. -/
theorem serial_lt_nonserial {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c d : ℕ} (hc : RnCompositionalAlgorithm.admit c = true)
    (hd : admit d = true) (hs : RnCompositionalAlgorithm.admit d ≠ true) :
    canonicalValue 2 c < canonicalValue 2 d := by
  obtain ⟨k, n, hk, rfl⟩ := (RnCompositionalAlgorithm.admit_spec c).1 hc
  obtain ⟨l, m, hl, rfl⟩ := at_least_two_of_not_serial hd hs
  exact RnCrossBlockJump.old_value_lt_value hR hl m k n hk

/-- Comparison of the original numeric inputs, with the shared image assigned to serial. -/
def test (q : ℕ × ℕ) : Bool :=
  if RnCompositionalAlgorithm.admit q.1 then
    if RnCompositionalAlgorithm.admit q.2 then RnCompositionalAlgorithm.test q else true
  else
    if RnCompositionalAlgorithm.admit q.2 then false else RnCrossBlockAlgorithm.test q

theorem primrec_admit : Primrec admit :=
  Primrec.or.comp RnCompositionalAlgorithm.primrec_admit RnCrossBlockAlgorithm.primrec_admit

theorem primrec_test : Primrec test := by
  have hc : PrimrecPred (fun q : ℕ × ℕ => RnCompositionalAlgorithm.admit q.1 = true) :=
    Primrec.eq.comp (RnCompositionalAlgorithm.primrec_admit.comp Primrec.fst) (Primrec.const true)
  have hd : PrimrecPred (fun q : ℕ × ℕ => RnCompositionalAlgorithm.admit q.2 = true) :=
    Primrec.eq.comp (RnCompositionalAlgorithm.primrec_admit.comp Primrec.snd) (Primrec.const true)
  exact Primrec.ite hc
    (Primrec.ite hd RnCompositionalAlgorithm.primrec_test (Primrec.const true))
    (Primrec.ite hd (Primrec.const false) RnCrossBlockAlgorithm.primrec_test)

theorem computable_admit : Computable admit := primrec_admit.to_comp

theorem computable_test : Computable test := primrec_test.to_comp

/-- Correctness on all admitted original numerical codes, including comparisons between families. -/
theorem test_spec {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c d : ℕ} (hc : admit c = true) (hd : admit d = true) :
    test (c, d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d := by
  by_cases hsc : RnCompositionalAlgorithm.admit c = true
  · by_cases hsd : RnCompositionalAlgorithm.admit d = true
    · simpa only [test, hsc, hsd, ↓reduceIte] using
        RnCompositionalAlgorithm.test_spec hR hsc hsd
    · simp [test, hsc, hsd, (serial_lt_nonserial hR hsc hd hsd).le]
  · by_cases hsd : RnCompositionalAlgorithm.admit d = true
    · simp [test, hsc, hsd, not_le_of_gt (serial_lt_nonserial hR hsd hc hsc)]
    · simpa [test, hsc, hsd] using
        RnCrossBlockAlgorithm.test_spec hR
          (interacting_of_not_serial hc hsc) (interacting_of_not_serial hd hsd)

/-- Equality uses the two directed comparison tests. -/
def testEq (q : ℕ × ℕ) : Bool := test q && test (q.2, q.1)

theorem primrec_testEq : Primrec testEq :=
  Primrec.and.comp primrec_test (primrec_test.comp (Primrec.snd.pair Primrec.fst))

theorem testEq_spec {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c d : ℕ} (hc : admit c = true) (hd : admit d = true) :
    testEq (c, d) = true ↔ canonicalValue 2 c = canonicalValue 2 d := by
  simp only [testEq, Bool.and_eq_true, test_spec hR hc hd, test_spec hR hd hc]
  exact le_antisymm_iff.symm

/-- Strict comparison is the negation of the reverse weak comparison. -/
def testLt (q : ℕ × ℕ) : Bool := !test (q.2, q.1)

theorem primrec_testLt : Primrec testLt :=
  Primrec.not.comp (primrec_test.comp (Primrec.snd.pair Primrec.fst))

theorem testLt_spec {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c d : ℕ} (hc : admit c = true) (hd : admit d = true) :
    testLt (c, d) = true ↔ canonicalValue 2 c < canonicalValue 2 d := by
  rw [testLt, Bool.not_eq_true', ← Bool.not_eq_true, test_spec hR hd hc, not_le]

/-- All three original comparison obligations on the complete mixed domain. -/
theorem mixed_comparison_contract {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    (∀ c, admit c = true → pattern 2 c ∧ valueIs rows 2 c (canonicalValue 2 c)) ∧
    Computable test ∧
    (∀ c d, admit c = true → admit d = true →
      (test (c, d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d)) ∧
    Nonempty ((canonicalValue 2 '' {c | pattern 2 c ∧ admit c = true}) ≃o
      Set.Iio (((ω : Ord) * ω) * 2)) := by
  refine ⟨?_, computable_test, fun _ _ hc hd => test_spec hR hc hd, ?_⟩
  · intro c hc
    have hp := admit_pattern hc
    exact ⟨hp, by
      rw [← RnCodedMinima.codeValue_eq_canonical hR hp]
      exact RnCodedMinima.codeValue_valueIs hR hp⟩
  · have hdom : {c | pattern 2 c ∧ admit c = true} =
        {c | pattern 2 c ∧ MixedImage c} := by
      ext c
      simp only [Set.mem_setOf_eq, admit_spec]
    rw [hdom]
    exact ⟨mixedImageValueOrderIso hR⟩

/-- The restricted comparison contract in the original all-row presentation. -/
theorem mixed_original_contract :
    ∃ rows : Rows, presents (fun _ => True) false rows ∧
      (∀ c, admit c = true → valueIs rows 2 c (canonicalValue 2 c)) ∧
      Computable test ∧
      (∀ c d, admit c = true → admit d = true →
        (test (c, d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d)) ∧
      Nonempty ((canonicalValue 2 '' {c | pattern 2 c ∧ admit c = true}) ≃o
        Set.Iio (((ω : Ord) * ω) * 2)) := by
  have hR := Proofs.N27.presents_canon (· ≤ 2) false
  have hc := mixed_comparison_contract hR
  exact ⟨Proofs.N27.canon (fun _ => True) false, Proofs.N27.presents_canon _ _,
    fun _ h => canonicalValue_spec (admit_pattern h), hc.2⟩

end LogicUnity.CrossRepo.RnCrossBlockMixed

#print axioms LogicUnity.CrossRepo.RnCrossBlockMixed.primrec_admit
#print axioms LogicUnity.CrossRepo.RnCrossBlockMixed.primrec_test
#print axioms LogicUnity.CrossRepo.RnCrossBlockMixed.test_spec
#print axioms LogicUnity.CrossRepo.RnCrossBlockMixed.mixed_comparison_contract
#print axioms LogicUnity.CrossRepo.RnCrossBlockMixed.mixed_original_contract
