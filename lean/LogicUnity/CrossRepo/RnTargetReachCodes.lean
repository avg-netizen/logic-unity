import LogicUnity.CrossRepo.RnTargetReachMinima
import LogicUnity.CrossRepo.RnCodedMinima

/-!
# Original finite codes with target-to-top first-row links

The primitive-recursive recognizer checks only the finite relation shape.
Original validity remains separate. On every valid pure-R2 code admitted by
this recognizer, coordinate minima jointly attain the original unmarked value.
-/

namespace LogicUnity.CrossRepo.RnTargetReachCodes

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnTargetReachMinima
open Proofs.N27 Proofs.N61
open Proofs.N56 (forallB forallB_spec)

def TargetReachCode (c : ℕ) : Prop :=
  ∀ i < size c, ∀ j < size c,
    i < j → OriginalProblems.Patterns.rel c 2 i j →
      j + 1 = size c ∨ OriginalProblems.Patterns.rel c 1 j (size c - 1)

def targetReachTest (c : ℕ) : Bool :=
  forallB (size c) fun i => forallB (size c) fun j =>
    !(decide (i < j) && rawRowBit c 2 i j) ||
      (decide (j + 1 = size c) || rawRowBit c 1 j (size c - 1))

theorem targetReachTest_spec (c : ℕ) :
    targetReachTest c = true ↔ TargetReachCode c := by
  simp only [targetReachTest, forallB_spec, TargetReachCode]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  rw [← rawRowBit_spec c 2 i j (by decide),
    ← rawRowBit_spec c 1 j (size c - 1) (by decide)]
  cases rawRowBit c 2 i j <;> cases rawRowBit c 1 j (size c - 1) <;>
    by_cases hij : i < j <;> by_cases hjtop : j + 1 = size c <;> simp [hij, hjtop]

theorem primrec_targetReachTest : Primrec targetReachTest := by
  have hSize : Primrec size := Primrec.fst.comp Primrec.unpair
  unfold targetReachTest
  apply primrec_forallBB hSize hSize
  let V := ℕ × ℕ × ℕ
  have hC : Primrec (fun q : V => q.1) := Primrec.fst
  have hI : Primrec (fun q : V => q.2.1) := Primrec.fst.comp Primrec.snd
  have hJ : Primrec (fun q : V => q.2.2) := Primrec.snd.comp Primrec.snd
  have hBit := primrec_rawRowBit.comp
    (hC.pair ((Primrec.const 2).pair (hI.pair hJ)))
  have hLt := (Primrec.nat_lt.comp hI hJ).decide
  have hLast := (Primrec.eq.comp (Primrec.succ.comp hJ) (hSize.comp hC)).decide
  have hTop := Primrec.nat_sub.comp (hSize.comp hC) (Primrec.const 1)
  have hReach := primrec_rawRowBit.comp
    (hC.pair ((Primrec.const 1).pair (hJ.pair hTop)))
  exact Primrec.or.comp (Primrec.not.comp (Primrec.and.comp hLt hBit))
    (Primrec.or.comp hLast hReach)

theorem computable_targetReachTest : Computable targetReachTest :=
  primrec_targetReachTest.to_comp

instance decidableTargetReachCode (c : ℕ) : Decidable (TargetReachCode c) :=
  decidable_of_iff (targetReachTest c = true) (targetReachTest_spec c)

theorem targetReachCode_iff (c : ℕ) (hc : 0 < size c) :
    TargetReachCode c ↔ TargetsReachTop (codePat c) (codeTop c hc) := by
  constructor
  · intro h i j hij hrel
    rcases h i.val i.isLt j.val j.isLt hij hrel with hj | hreach
    · left
      apply Fin.ext
      change j.val = size c - 1
      omega
    · exact Or.inr hreach
  · intro h i hi j hj hij hrel
    rcases h ⟨i, hi⟩ ⟨j, hj⟩ hij hrel with he | hreach
    · left
      have he' := congrArg Fin.val he
      change j = size c - 1 at he'
      omega
    · exact Or.inr hreach

theorem targetReachCode_of_topTarget {c : ℕ} (h : TopTargetCode c) :
    TargetReachCode c :=
  fun i hi j hj hij hrel => Or.inl (h i hi j hj hij hrel)

/-- The admitted-signature version keeps coverability explicit. -/
theorem coded_isLeast_of_coverable
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c : ℕ} (hc : pattern 2 c) (ht : TargetReachCode c)
    (hne : ∃ f, covers rows 2 c f) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) := by
  have hP : ∃ f, Cov rows (codePat c) f := by
    obtain ⟨f, hf⟩ := hne
    exact ⟨f, (cov_codePat_iff hR.1 c f).2 hf⟩
  have hL := isLeast_of_targetsReachTop hR h1 h2 hP
    (codeTop c hc.1) (codeTop_greatest c hc.1) ((targetReachCode_iff c hc.1).1 ht)
  exact ⟨(cov_codePat_iff hR.1 c _).1 hL.1,
    fun f hf => hL.2 ((cov_codePat_iff hR.1 c f).2 hf)⟩

/-- Pure-R2 validity supplies coverability, so no extra witness is assumed. -/
theorem coded_isLeast {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    (ht : TargetReachCode c) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) :=
  coded_isLeast_of_coverable hR (by decide) (by decide) hc ht
    (code_coverable_of_pattern hR hc)

theorem coded_isLeast_of_test {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    (ht : targetReachTest c = true) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) :=
  coded_isLeast hR hc ((targetReachTest_spec c).1 ht)

theorem coded_minimum_attains_canonical {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    (ht : TargetReachCode c) :
    covers rows 2 c (codeMinimum rows c) ∧
      IsGreatest (Set.range (codeMinimum rows c)) (canonicalValue 2 c) := by
  have hL := coded_isLeast hR hc ht
  refine ⟨hL.1, ?_⟩
  rw [← codeValue_eq_canonical hR hc]
  simp only [codeValue, dif_pos hc.1]
  refine ⟨⟨codeTop c hc.1, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hL.1.1.monotone (codeTop_greatest c hc.1 i)

theorem coded_unique {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    (ht : TargetReachCode c) {g : Fin (size c) → Ord}
    (hg : IsLeast {f | covers rows 2 c f} g) :
    g = codeMinimum rows c :=
  hg.unique (coded_isLeast hR hc ht)

/-- Serial composites of the larger blocks retain pointwise leastness in the
original code interface whenever their syntactic decomposition is supplied. -/
theorem coded_isLeast_of_reachSerial {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    (hS : ReachSerial (codePat c)) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) := by
  have hP : ∃ f, Cov rows (codePat c) f := by
    obtain ⟨f, hf⟩ := code_coverable_of_pattern hR hc
    exact ⟨f, (cov_codePat_iff hR.1 c f).2 hf⟩
  have hL := reachSerial_minimumMap_isLeast hR (by decide) (by decide) hS hP
  exact ⟨(cov_codePat_iff hR.1 c _).1 hL.1,
    fun f hf => hL.2 ((cov_codePat_iff hR.1 c f).2 hf)⟩

end LogicUnity.CrossRepo.RnTargetReachCodes

#print axioms LogicUnity.CrossRepo.RnTargetReachCodes.primrec_targetReachTest
#print axioms LogicUnity.CrossRepo.RnTargetReachCodes.coded_isLeast
#print axioms LogicUnity.CrossRepo.RnTargetReachCodes.coded_minimum_attains_canonical
