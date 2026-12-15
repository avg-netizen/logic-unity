import LogicUnity.CrossRepo.RnEffectivePairTail

/-! Primitive-recursive structural recognition and value comparison on the
original one-pair-prefix codes. The comparison reads only finite bit matrices. -/

namespace LogicUnity.CrossRepo.RnEffectivePairTail

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnFirstPairMinima
open Proofs.N27 Proofs.N61
open Proofs.N56 (forallB forallB_spec existsB existsB_spec)

/-- The two local row restrictions at an ordered pair of carrier indices. -/
def pairTailRowTest (c s i j : ℕ) : Bool :=
  (!rawRowBit c 1 i j ||
    (decide (i ≤ j) && (decide (j ≤ s + 1) || decide (i = j)))) &&
  (!rawRowBit c 2 i j ||
    (decide (i = j) || (decide (i = s) && decide (j = s + 1))))

theorem pairTailRowTest_spec (c s i j : ℕ) :
    pairTailRowTest c s i j = true ↔
      (rel c 1 i j → i ≤ j ∧ (j ≤ s + 1 ∨ i = j)) ∧
      (rel c 2 i j → i = j ∨ i = s ∧ j = s + 1) := by
  rw [← rawRowBit_spec c 1 i j (by decide), ← rawRowBit_spec c 2 i j (by decide)]
  cases h1 : rawRowBit c 1 i j <;> cases h2 : rawRowBit c 2 i j <;>
    simp [pairTailRowTest, h1, h2]

/-- Test a specified adjacent pair position, with no claim about code validity. -/
def pairTailTest (c s : ℕ) : Bool :=
  decide (s + 1 < size c) && rawRowBit c 2 s (s + 1) &&
  forallB (size c) (fun i => forallB (size c) (fun j => pairTailRowTest c s i j))

theorem pairTailTest_spec (c s : ℕ) :
    pairTailTest c s = true ↔ PairTailShape c s := by
  simp only [pairTailTest, Bool.and_eq_true, decide_eq_true_eq,
    rawRowBit_spec c 2 s (s + 1) (by decide), forallB_spec, pairTailRowTest_spec]
  constructor
  · rintro ⟨⟨hb, hp⟩, h⟩
    exact ⟨hb, hp, fun i hi j hj => (h i hi j hj).1,
      fun i hi j hj => (h i hi j hj).2⟩
  · intro h
    exact ⟨⟨h.target_lt, h.pair⟩, fun i hi j hj =>
      ⟨h.rowOne i hi j hj, h.rowTwo i hi j hj⟩⟩

/-- Finite recognition of the entire structural fragment. -/
def pairTailCodeTest (c : ℕ) : Bool :=
  existsB (size c) (fun s => pairTailTest c s)

theorem pairTailCodeTest_spec (c : ℕ) :
    pairTailCodeTest c = true ↔ PairTailCode c := by
  simp only [pairTailCodeTest, existsB_spec, pairTailTest_spec, PairTailCode]
  constructor
  · rintro ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (Nat.lt_succ_self s).trans hs.target_lt, hs⟩

theorem primrec_pairTailRowTest {I : Type*} [Primcodable I]
    {c s i j : I → ℕ} (hc : Primrec c) (hs : Primrec s)
    (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => pairTailRowTest (c a) (s a) (i a) (j a)) := by
  have hOne := primrec_rawRowBit.comp
    (hc.pair ((Primrec.const 1).pair (hi.pair hj)))
  have hTwo := primrec_rawRowBit.comp
    (hc.pair ((Primrec.const 2).pair (hi.pair hj)))
  have hLe := (Primrec.nat_le.comp hi hj).decide
  have hTop := (Primrec.nat_le.comp hj (Primrec.succ.comp hs)).decide
  have hEq := (Primrec.eq.comp hi hj).decide
  have hSrc := (Primrec.eq.comp hi hs).decide
  have hTgt := (Primrec.eq.comp hj (Primrec.succ.comp hs)).decide
  exact Primrec.and.comp
    (Primrec.or.comp (Primrec.not.comp hOne)
      (Primrec.and.comp hLe (Primrec.or.comp hTop hEq)))
    (Primrec.or.comp (Primrec.not.comp hTwo)
      (Primrec.or.comp hEq (Primrec.and.comp hSrc hTgt)))

theorem primrec_pairTailTest : Primrec₂ pairTailTest := by
  have hSize : Primrec size := Primrec.fst.comp Primrec.unpair
  have hC : Primrec (fun q : ℕ × ℕ => q.1) := Primrec.fst
  have hS : Primrec (fun q : ℕ × ℕ => q.2) := Primrec.snd
  have hBound := (Primrec.nat_lt.comp (Primrec.succ.comp hS) (hSize.comp hC)).decide
  have hPair := primrec_rawRowBit.comp
    (hC.pair ((Primrec.const 2).pair (hS.pair (Primrec.succ.comp hS))))
  have hAll : Primrec (fun q : ℕ × ℕ =>
      forallB (size q.1) (fun i => forallB (size q.1)
        (fun j => pairTailRowTest q.1 q.2 i j))) := by
    apply primrec_forallBB (hSize.comp hC) (hSize.comp hC)
    exact primrec_pairTailRowTest (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.and.comp (Primrec.and.comp hBound hPair) hAll).to₂

theorem primrec_pairTailCodeTest : Primrec pairTailCodeTest := by
  exact Proofs.N56.primrec_existsB (Primrec.fst.comp Primrec.unpair)
    primrec_pairTailTest

theorem computable_pairTailCodeTest : Computable pairTailCodeTest :=
  primrec_pairTailCodeTest.to_comp

/-- The scalar comparison checks the finite tails above the unique adjacent pair.
The bounds exclude bits lying outside the finite code carrier. -/
def pairTailLE (a b : ℕ) : Bool :=
  forallB (size a - 1) fun s => forallB (size b - 1) fun t =>
    !(rawRowBit a 2 s (s + 1) && rawRowBit b 2 t (t + 1)) ||
      decide (size a - (s + 2) ≤ size b - (t + 2))

theorem pairTailLE_tail_spec {a b s t : ℕ}
    (hs : PairTailShape a s) (ht : PairTailShape b t) :
    pairTailLE a b = true ↔ size a - (s + 2) ≤ size b - (t + 2) := by
  have hslt := hs.target_lt
  have htlt := ht.target_lt
  have hsbit : rawRowBit a 2 s (s + 1) = true :=
    (rawRowBit_spec a 2 s (s + 1) (by decide)).2 hs.pair
  have htbit : rawRowBit b 2 t (t + 1) = true :=
    (rawRowBit_spec b 2 t (t + 1) (by decide)).2 ht.pair
  simp only [pairTailLE, forallB_spec]
  constructor
  · intro h
    have h' := h s (by omega) t (by omega)
    simpa only [hsbit, htbit, Bool.true_and, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] using h'
  · intro h i hi j hj
    cases hI : rawRowBit a 2 i (i + 1) with
    | false => simp
    | true =>
      cases hJ : rawRowBit b 2 j (j + 1) with
      | false => simp
      | true =>
        have eI : i = s := by
          rcases hs.rowTwo i (by omega) (i + 1) (by omega)
            ((rawRowBit_spec a 2 i (i + 1) (by decide)).1 hI) with he | he
          · omega
          · exact he.1
        have eJ : j = t := by
          rcases ht.rowTwo j (by omega) (j + 1) (by omega)
            ((rawRowBit_spec b 2 j (j + 1) (by decide)).1 hJ) with he | he
          · omega
          · exact he.1
        simpa [hI, hJ, eI, eJ] using h

theorem primrec_pairTailLE : Primrec₂ pairTailLE := by
  have hSize : Primrec size := Primrec.fst.comp Primrec.unpair
  have hA : Primrec (fun q : ℕ × ℕ => q.1) := Primrec.fst
  have hB : Primrec (fun q : ℕ × ℕ => q.2) := Primrec.snd
  unfold pairTailLE
  apply primrec_forallBB
    (Primrec.nat_sub.comp (hSize.comp hA) (Primrec.const 1))
    (Primrec.nat_sub.comp (hSize.comp hB) (Primrec.const 1))
  let V := (ℕ × ℕ) × ℕ × ℕ
  have hA' : Primrec (fun q : V => q.1.1) := Primrec.fst.comp Primrec.fst
  have hB' : Primrec (fun q : V => q.1.2) := Primrec.snd.comp Primrec.fst
  have hS : Primrec (fun q : V => q.2.1) := Primrec.fst.comp Primrec.snd
  have hT : Primrec (fun q : V => q.2.2) := Primrec.snd.comp Primrec.snd
  have hPairA := primrec_rawRowBit.comp
    (hA'.pair ((Primrec.const 2).pair (hS.pair (Primrec.succ.comp hS))))
  have hPairB := primrec_rawRowBit.comp
    (hB'.pair ((Primrec.const 2).pair (hT.pair (Primrec.succ.comp hT))))
  have hTailA := Primrec.nat_sub.comp (hSize.comp hA')
    (Primrec.succ.comp (Primrec.succ.comp hS))
  have hTailB := Primrec.nat_sub.comp (hSize.comp hB')
    (Primrec.succ.comp (Primrec.succ.comp hT))
  exact Primrec.or.comp (Primrec.not.comp (Primrec.and.comp hPairA hPairB))
    (Primrec.nat_le.comp hTailA hTailB).decide

theorem computable_pairTailLE : Computable (fun q : ℕ × ℕ => pairTailLE q.1 q.2) :=
  primrec_pairTailLE.to_comp

/-- Actual ordinal comparison on every valid original code in the fragment. -/
theorem pairTailLE_spec {a b : ℕ} (ha : pattern 2 a) (hb : pattern 2 b)
    (hsa : PairTailCode a) (hsb : PairTailCode b) :
    pairTailLE a b = true ↔ canonicalValue 2 a ≤ canonicalValue 2 b := by
  obtain ⟨s, hs⟩ := hsa
  obtain ⟨t, ht⟩ := hsb
  rw [pairTailLE_tail_spec hs ht,
    pairTail_canonical (presents_canon (· ≤ 2) false) ha hs,
    pairTail_canonical (presents_canon (· ≤ 2) false) hb ht,
    add_le_add_iff_left, Nat.cast_le]

/-- Equality is decidable by the two directions of the verified comparator. -/
def pairTailEQ (a b : ℕ) : Bool := pairTailLE a b && pairTailLE b a

theorem pairTailEQ_spec {a b : ℕ} (ha : pattern 2 a) (hb : pattern 2 b)
    (hsa : PairTailCode a) (hsb : PairTailCode b) :
    pairTailEQ a b = true ↔ canonicalValue 2 a = canonicalValue 2 b := by
  rw [pairTailEQ, Bool.and_eq_true, pairTailLE_spec ha hb hsa hsb,
    pairTailLE_spec hb ha hsb hsa]
  exact le_antisymm_iff.symm

theorem primrec_pairTailEQ : Primrec₂ pairTailEQ :=
  (Primrec.and.comp primrec_pairTailLE
    (primrec_pairTailLE.comp Primrec.snd Primrec.fst)).to₂

/-- Strict comparison uses the same finite data. -/
def pairTailLT (a b : ℕ) : Bool := !(pairTailLE b a)

theorem pairTailLT_spec {a b : ℕ} (ha : pattern 2 a) (hb : pattern 2 b)
    (hsa : PairTailCode a) (hsb : PairTailCode b) :
    pairTailLT a b = true ↔ canonicalValue 2 a < canonicalValue 2 b := by
  rw [pairTailLT, Bool.not_eq_true', ← Bool.not_eq_true,
    pairTailLE_spec hb ha hsb hsa, not_le]

theorem primrec_pairTailLT : Primrec₂ pairTailLT :=
  (Primrec.not.comp
    (primrec_pairTailLE.comp Primrec.snd Primrec.fst)).to₂

end LogicUnity.CrossRepo.RnEffectivePairTail
