import LogicUnity.CrossRepo.RnCompositionalComparison
import LogicUnity.CrossRepo.RnCompositionalRange
import Proofs.N61.PureIntervalComputable

/-!
# Primitive-recursive admission and comparison on original serial codes

The domain is exactly the serial encoder image with at least one unit.
Searches are bounded by the input carrier sizes. Comparison operates on
original numerical codes without external structural or ordinal certificates.
-/

namespace LogicUnity.CrossRepo.RnCompositionalAlgorithm

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCompositionalCode
open LogicUnity.CrossRepo.RnCompositionalComparison
open Proofs.N61
open Proofs.N56 (existsB existsB_spec primrec_existsB)

/-- The bit-code constructor is primitive recursive in both finite parameters. -/
theorem primrec_serialCode : Primrec₂ serialCode := by
  change Primrec (fun q : ℕ × ℕ => serialCode q.1 q.2)
  have hsize : Primrec (fun q : ℕ × ℕ => 3 * q.1 + q.2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst) Primrec.snd
  apply Primrec₂.natPair.comp hsize
  apply primrec_bitList.comp
  apply primrec_matrixBits (Primrec.const 2) hsize
  let V := (ℕ × ℕ) × ℕ × ℕ × ℕ
  have hK : Primrec (fun q : V => q.1.1) := Primrec.fst.comp Primrec.fst
  have hR : Primrec (fun q : V => q.2.1) := Primrec.fst.comp Primrec.snd
  have hI : Primrec (fun q : V => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hJ : Primrec (fun q : V => q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hEq := Primrec.eq.comp hI hJ
  have hBlock := Primrec.eq.comp (Primrec.nat_div.comp hI (Primrec.const 3))
    (Primrec.nat_div.comp hJ (Primrec.const 3))
  have hInside := Primrec.nat_lt.comp hJ (Primrec.nat_mul.comp (Primrec.const 3) hK)
  have hFirst : PrimrecPred (fun q : V => first q.1.1 q.2.2.1 q.2.2.2) :=
    (Primrec.nat_le.comp hI hJ).and (hEq.or (hBlock.and hInside))
  have hSecond : PrimrecPred (fun q : V => second q.1.1 q.2.2.1 q.2.2.2) :=
    hEq.or (hBlock.and ((Primrec.eq.comp (Primrec.nat_mod.comp hI (Primrec.const 3))
      (Primrec.const 1)).and ((Primrec.eq.comp (Primrec.nat_mod.comp hJ (Primrec.const 3))
      (Primrec.const 2)).and hInside)))
  exact Primrec.ite (Primrec.eq.comp hR (Primrec.const 1)) hFirst.decide hSecond.decide

/-- Primitive recursiveness of the Candidate A list encoder. -/
theorem primrec_encode : Primrec₂ encode :=
  primrec_serialCode.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd

/-- Check a possible unit count by reconstructing its exact original code. -/
def matchCount (c k : ℕ) : Bool :=
  decide (0 < k) && decide (serialCode k (size c - 3 * k) = c)

theorem matchCount_spec (c k : ℕ) :
    matchCount c k = true ↔ 0 < k ∧ serialCode k (size c - 3 * k) = c := by
  simp [matchCount]

/-- Exact admission for this constructed family. -/
def admit (c : ℕ) : Bool := existsB (size c + 1) (matchCount c)

theorem admit_spec (c : ℕ) :
    admit c = true ↔ ∃ k n, 0 < k ∧ c = serialCode k n := by
  rw [admit, existsB_spec]
  constructor
  · rintro ⟨k, _, hk⟩
    obtain ⟨hk0, he⟩ := (matchCount_spec c k).1 hk
    exact ⟨k, size c - 3 * k, hk0, he.symm⟩
  · rintro ⟨k, n, hk, rfl⟩
    refine ⟨k, by rw [serialCode_size]; omega, ?_⟩
    rw [matchCount_spec, serialCode_size]
    exact ⟨hk, by congr 1; omega⟩

theorem admit_pattern {c : ℕ} (hc : admit c = true) : pattern 2 c := by
  obtain ⟨k, n, hk, rfl⟩ := (admit_spec c).1 hc
  exact serialCode_pattern (by omega)

/-- Original-code comparison, with search bound `size input + 1`. -/
def test (q : ℕ × ℕ) : Bool :=
  existsB (size q.1 + 1) fun k => existsB (size q.2 + 1) fun l =>
    matchCount q.1 k && matchCount q.2 l &&
      decide (k < l ∨ k = l ∧ size q.1 - 3 * k ≤ size q.2 - 3 * l)

theorem primrec_matchCount : Primrec₂ matchCount := by
  let T := ℕ × ℕ
  have hc : Primrec (fun q : T => q.1) := Primrec.fst
  have hk : Primrec (fun q : T => q.2) := Primrec.snd
  have hn := Primrec.nat_sub.comp (primrec_size.comp hc)
    (Primrec.nat_mul.comp (Primrec.const 3) hk)
  exact Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) hk).decide
    (Primrec.eq.comp (primrec_serialCode.comp hk hn) hc).decide

theorem primrec_admit : Primrec admit :=
  primrec_existsB (Primrec.succ.comp primrec_size) primrec_matchCount

private theorem primrec_existsBB {T : Type*} [Primcodable T] {n m : T → ℕ}
    {p : T → ℕ → ℕ → Bool} (hn : Primrec n) (hm : Primrec m)
    (hp : Primrec (fun q : T × ℕ × ℕ => p q.1 q.2.1 q.2.2)) :
    Primrec (fun t => existsB (n t) fun i => existsB (m t) (p t i)) := by
  apply primrec_existsB hn
  change Primrec (fun q : T × ℕ => existsB (m q.1) (p q.1 q.2))
  apply primrec_existsB (hm.comp Primrec.fst)
  exact (hp.comp ((Primrec.fst.comp Primrec.fst).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂

/-- The original-code comparison test is primitive recursive. -/
theorem primrec_test : Primrec test := by
  unfold test
  apply primrec_existsBB (Primrec.succ.comp (primrec_size.comp Primrec.fst))
    (Primrec.succ.comp (primrec_size.comp Primrec.snd))
  let V := (ℕ × ℕ) × ℕ × ℕ
  have hc : Primrec (fun q : V => q.1.1) := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun q : V => q.1.2) := Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun q : V => q.2.1) := Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun q : V => q.2.2) := Primrec.snd.comp Primrec.snd
  have hn := Primrec.nat_sub.comp (primrec_size.comp hc)
    (Primrec.nat_mul.comp (Primrec.const 3) hk)
  have hm := Primrec.nat_sub.comp (primrec_size.comp hd)
    (Primrec.nat_mul.comp (Primrec.const 3) hl)
  have hCmp := (Primrec.nat_lt.comp hk hl).or
    ((Primrec.eq.comp hk hl).and (Primrec.nat_le.comp hn hm))
  exact Primrec.and.comp (Primrec.and.comp (primrec_matchCount.comp hc hk)
    (primrec_matchCount.comp hd hl)) hCmp.decide

theorem computable_test : Computable test := primrec_test.to_comp

/-- Correctness on every admitted code against original unmarked values. -/
theorem test_spec {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c d : ℕ} (hc : admit c = true) (hd : admit d = true) :
    test (c, d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d := by
  simp only [test, existsB_spec, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, _, l, _, ⟨hck, hdl⟩, hcmp⟩
    obtain ⟨hk, hcode⟩ := (matchCount_spec c k).1 hck
    obtain ⟨hl, hdcode⟩ := (matchCount_spec d l).1 hdl
    have hv := (value_le_iff hR hk hl (size c - 3 * k) (size d - 3 * l)).2 hcmp
    exact (congrArg (canonicalValue 2) hcode).symm.trans_le
      (hv.trans_eq (congrArg (canonicalValue 2) hdcode))
  · intro hval
    obtain ⟨k, n, hk, rfl⟩ := (admit_spec c).1 hc
    obtain ⟨l, m, hl, rfl⟩ := (admit_spec d).1 hd
    have hn : size (serialCode k n) - 3 * k = n := by rw [serialCode_size]; omega
    have hm : size (serialCode l m) - 3 * l = m := by rw [serialCode_size]; omega
    refine ⟨k, by rw [serialCode_size]; omega, l, by rw [serialCode_size]; omega, ?_, ?_⟩
    · constructor
      · exact (matchCount_spec _ _).2 ⟨hk, by rw [hn]⟩
      · exact (matchCount_spec _ _).2 ⟨hl, by rw [hm]⟩
    · rw [hn, hm]
      exact (value_le_iff hR hk hl n m).1 hval

open LogicUnity.CrossRepo.RnCompositionalRange

/-- All three comparison obligations for the entire exactly admitted family. -/
theorem serial_comparison_contract {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    (∀ c, admit c = true → pattern 2 c ∧ valueIs rows 2 c (canonicalValue 2 c)) ∧
    Computable test ∧
    (∀ c d, admit c = true → admit d = true →
      (test (c, d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d)) ∧
    Nonempty ((canonicalValue 2 '' {c | pattern 2 c ∧ admit c = true}) ≃o
      Set.Iio ((ω : Ord) * ω)) := by
  refine ⟨?_, computable_test, fun _ _ hc hd => test_spec hR hc hd, ?_⟩
  · intro c hc
    obtain ⟨k, n, hk, rfl⟩ := (admit_spec c).1 hc
    exact ⟨serialCode_pattern (by omega), value_spec hR (by omega)⟩
  · have hdom : {c | pattern 2 c ∧ admit c = true} =
        {c | pattern 2 c ∧ SerialImage c} := by
      ext c
      simp only [Set.mem_setOf_eq, admit_spec, SerialImage]
    rw [hdom]
    exact ⟨serialImageValueOrderIso hR⟩

/-- The three obligations in the original all-row presentation. This restricts
II-3 to `admit`; it does not assert comparison for every order-two pattern. -/
theorem serial_original_contract :
    ∃ rows : Rows, presents (fun _ => True) false rows ∧
      (∀ c, admit c = true → valueIs rows 2 c (canonicalValue 2 c)) ∧
      Computable test ∧
      (∀ c d, admit c = true → admit d = true →
        (test (c, d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d)) ∧
      Nonempty ((canonicalValue 2 '' {c | pattern 2 c ∧ admit c = true}) ≃o
        Set.Iio ((ω : Ord) * ω)) := by
  have hR := Proofs.N27.presents_canon (· ≤ 2) false
  have hc := serial_comparison_contract hR
  exact ⟨Proofs.N27.canon (fun _ => True) false, Proofs.N27.presents_canon _ _,
    fun _ h => canonicalValue_spec (admit_pattern h), hc.2⟩

end LogicUnity.CrossRepo.RnCompositionalAlgorithm

#print axioms LogicUnity.CrossRepo.RnCompositionalAlgorithm.primrec_serialCode
#print axioms LogicUnity.CrossRepo.RnCompositionalAlgorithm.admit_spec
#print axioms LogicUnity.CrossRepo.RnCompositionalAlgorithm.primrec_test
#print axioms LogicUnity.CrossRepo.RnCompositionalAlgorithm.test_spec

#print axioms LogicUnity.CrossRepo.RnCompositionalAlgorithm.serial_comparison_contract
#print axioms LogicUnity.CrossRepo.RnCompositionalAlgorithm.serial_original_contract
