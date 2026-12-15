import LogicUnity.CrossRepo.RnTopTargetMinima
import Proofs.N61.OrderTwoSourceBridge
import Proofs.N61.MixedAdmission

/-!
# Pointwise minima and unmarked values of original order-two pattern codes

The original bit-coded diagrams are adapted to `Pat2` without changing their
positive covering relation. An executable primitive-recursive filter recognizes
the restriction that every proper row-two edge ends at the greatest index.

Every valid code in this fragment has a pointwise least positive cover in any
pure-R₂ presentation. The greatest image of that cover is the original unmarked
`canonicalValue 2 c`. Only recognition of the structural fragment is effective
here; ordinal comparison and the full II-3 range calibration remain separate.
-/

namespace LogicUnity.CrossRepo.RnCodedMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnTopTargetMinima
open Proofs.N27 Proofs.N61
open Proofs.N56 (forallB forallB_spec)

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

/-- Only the row-two edge shape is tested here. Validity as a pattern remains
a separate predicate. The empty code satisfies this condition vacuously. -/
def TopTargetCode (c : ℕ) : Prop :=
  ∀ i < size c, ∀ j < size c,
    i < j → OriginalProblems.Patterns.rel c 2 i j → j + 1 = size c

/-- A finite Boolean test of the proper row-two targets in the stored bit matrix. -/
def topTargetTest (c : ℕ) : Bool :=
  forallB (size c) fun i => forallB (size c) fun j =>
    !(decide (i < j) && rawRowBit c 2 i j) || decide (j + 1 = size c)

theorem topTargetTest_spec (c : ℕ) :
    topTargetTest c = true ↔ TopTargetCode c := by
  simp only [topTargetTest, forallB_spec, TopTargetCode]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  rw [← rawRowBit_spec c 2 i j (by decide)]
  cases rawRowBit c 2 i j <;> by_cases hij : i < j <;> simp [hij]

/-- Recognition of the structural restriction is primitive recursive. -/
theorem primrec_topTargetTest : Primrec topTargetTest := by
  have hSize : Primrec size := Primrec.fst.comp Primrec.unpair
  unfold topTargetTest
  apply primrec_forallBB hSize hSize
  let V := ℕ × ℕ × ℕ
  have hC : Primrec (fun q : V => q.1) := Primrec.fst
  have hI : Primrec (fun q : V => q.2.1) := Primrec.fst.comp Primrec.snd
  have hJ : Primrec (fun q : V => q.2.2) := Primrec.snd.comp Primrec.snd
  have hBit := primrec_rawRowBit.comp
    (hC.pair ((Primrec.const 2).pair (hI.pair hJ)))
  have hLt := (Primrec.nat_lt.comp hI hJ).decide
  have hLast := (Primrec.eq.comp (Primrec.succ.comp hJ) (hSize.comp hC)).decide
  exact Primrec.or.comp (Primrec.not.comp (Primrec.and.comp hLt hBit)) hLast

theorem computable_topTargetTest : Computable topTargetTest :=
  primrec_topTargetTest.to_comp

instance decidableTopTargetCode (c : ℕ) : Decidable (TopTargetCode c) :=
  decidable_of_iff (topTargetTest c = true) (topTargetTest_spec c)

/-- The finite Boolean restriction is exactly the previously proved Pat2 fragment. -/
theorem topTargetCode_iff (c : ℕ) (hc : 0 < size c) :
    TopTargetCode c ↔ SecondTargetsTop (codePat c) (codeTop c hc) := by
  constructor
  · intro h i j hij hrel
    have hj := h i.val i.isLt j.val j.isLt hij hrel
    apply Fin.ext
    change j.val = size c - 1
    omega
  · intro h i hi j hj hij hrel
    have he := congrArg Fin.val (h ⟨i, hi⟩ ⟨j, hj⟩ hij hrel)
    change j = size c - 1 at he
    omega

/-- Coordinate minima in the original code carrier. -/
noncomputable def codeMinimum (rows : Rows) (c : ℕ) : Fin (size c) → Ord :=
  minimumMap rows (codePat c)

/-- Read the greatest coordinate; the empty-code convention is unused on valid
patterns. No root or interior point is selected as the ordinal value. -/
noncomputable def codeValue (rows : Rows) (c : ℕ) : Ord :=
  if hc : 0 < size c then codeMinimum rows c (codeTop c hc) else 0

/-- Conditional adapter, valid in any presenting signature admitting rows one
and two. Coverability is explicit here because the other admitted rows may vary. -/
theorem coded_isLeast_of_coverable
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c : ℕ} (hc : pattern 2 c) (ht : TopTargetCode c)
    (hne : ∃ f, covers rows 2 c f) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) := by
  have hP : ∃ f, Cov rows (codePat c) f := by
    obtain ⟨f, hf⟩ := hne
    exact ⟨f, (cov_codePat_iff hR.1 c f).2 hf⟩
  have hL := isLeast_of_secondTargetsTop hR h1 h2 hP
    (codeTop c hc.1) (codeTop_greatest c hc.1) ((topTargetCode_iff c hc.1).1 ht)
  exact ⟨(cov_codePat_iff hR.1 c _).1 hL.1,
    fun f hf => hL.2 ((cov_codePat_iff hR.1 c f).2 hf)⟩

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

/-- All valid codes in the recognized fragment have a pointwise least positive
cover. No separate coverability premise remains. -/
theorem coded_isLeast {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    (ht : TopTargetCode c) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) :=
  coded_isLeast_of_coverable hR (by decide) (by decide) hc ht
    (code_coverable_of_pattern hR hc)

/-- Boolean-entry version of the pointwise minimum theorem. -/
theorem coded_isLeast_of_test {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    (ht : topTargetTest c = true) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) :=
  coded_isLeast hR hc ((topTargetTest_spec c).1 ht)

/-- The same pointwise minimum realizes the original unmarked canonical value
as its greatest image. Interior coordinate minima are not confused with that value. -/
theorem coded_minimum_attains_canonical {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    (ht : TopTargetCode c) :
    covers rows 2 c (codeMinimum rows c) ∧
      IsGreatest (Set.range (codeMinimum rows c)) (canonicalValue 2 c) := by
  have hL := coded_isLeast hR hc ht
  refine ⟨hL.1, ?_⟩
  rw [← codeValue_eq_canonical hR hc]
  simp only [codeValue, dif_pos hc.1]
  refine ⟨⟨codeTop c hc.1, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hL.1.1.monotone (codeTop_greatest c hc.1 i)

/-- Uniqueness is pointwise equality of ordinal labelings in the original
carrier, not merely equality of their maxima. -/
theorem coded_unique {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    (ht : TopTargetCode c) {g : Fin (size c) → Ord}
    (hg : IsLeast {f | covers rows 2 c f} g) :
    g = codeMinimum rows c :=
  hg.unique (coded_isLeast hR hc ht)

end LogicUnity.CrossRepo.RnCodedMinima

#print axioms LogicUnity.CrossRepo.RnCodedMinima.primrec_topTargetTest
#print axioms LogicUnity.CrossRepo.RnCodedMinima.cov_codePat_iff
#print axioms LogicUnity.CrossRepo.RnCodedMinima.code_coverable_of_pattern
#print axioms LogicUnity.CrossRepo.RnCodedMinima.coded_isLeast_of_test
#print axioms LogicUnity.CrossRepo.RnCodedMinima.codeValue_eq_canonical
#print axioms LogicUnity.CrossRepo.RnCodedMinima.coded_minimum_attains_canonical
