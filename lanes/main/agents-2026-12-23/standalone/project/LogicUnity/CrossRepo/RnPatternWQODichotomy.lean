-- Origin: logic-unity, module LogicUnity.CrossRepo.RnPatternWQODichotomy; 59 of 1263 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! # RnPatternWQODichotomy

7 of the 81 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnPatternWQODichotomy:
`encodePattern`, `encodePattern_size`, `encodePattern_rel`.
-/

namespace LogicUnity.CrossRepo.RnPatternWQODichotomy

open Ordinal

open OriginalProblems.Patterns

section BitEncoder

/-- Bitwise OR of `1 <<< b` for all `b` in a list. -/
def orBits : List ℕ → ℕ
  | [] => 0
  | b :: bs => (1 <<< b) ||| orBits bs

theorem testBit_one_shiftLeft (b t : ℕ) : (1 <<< b).testBit t = decide (t = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : b ≤ t
  · simp only [h]
    cases htb : t - b with
    | zero =>
      have hEq : t = b := by omega
      subst hEq; simp
    | succ d =>
      have hNe : t ≠ b := by omega
      have h1 : (1 : ℕ).testBit (d + 1) = false := by
        rw [Nat.testBit_succ]; simp
      simp [h1, hNe]
  · have hNe : t ≠ b := by omega
    simp [h, hNe]

theorem testBit_orBits (l : List ℕ) (t : ℕ) : (orBits l).testBit t = true ↔ t ∈ l := by
  induction l with
  | nil => simp [orBits]
  | cons b bs ih =>
    rw [orBits, Nat.testBit_or, testBit_one_shiftLeft]
    simp [ih]

/-- List of all encoded bit positions `(k, (i, j))` with `1 ≤ k ≤ n`, `i < m`, `j < m`,
and `R k i j = true`. -/
def patternBitList (n m : ℕ) (R : ℕ → ℕ → ℕ → Bool) : List ℕ :=
  (List.range n).flatMap fun k0 =>
    let k := k0 + 1
    (List.range m).flatMap fun i =>
      (List.range m).filterMap fun j =>
        if R k i j then some (Nat.pair k (Nat.pair i j)) else none

/-- Encode an order-`n` finite relational structure on `Fin m` into an original `ℕ` code. -/
def encodePattern (n m : ℕ) (R : ℕ → ℕ → ℕ → Bool) : ℕ :=
  Nat.pair m (orBits (patternBitList n m R))

theorem encodePattern_size (n m : ℕ) (R : ℕ → ℕ → ℕ → Bool) :
    size (encodePattern n m R) = m := by
  simp [encodePattern, size, Nat.unpair_pair]

theorem encodePattern_rel {n m : ℕ} {R : ℕ → ℕ → ℕ → Bool} {k i j : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hi : i < m) (hj : j < m) :
    rel (encodePattern n m R) k i j ↔ R k i j = true := by
  have hk0 : k ≠ 0 := by omega
  simp only [rel, if_neg hk0, encodePattern, Nat.unpair_pair, testBit_orBits, patternBitList,
    List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨k0, hk0_lt, i', hi', j', hj', hsome⟩
    split_ifs at hsome with hR
    injection hsome with hpair
    have h1 := congrArg (fun x => x.unpair.1) hpair
    have h2 := congrArg (fun x => x.unpair.2.unpair.1) hpair
    have h3 := congrArg (fun x => x.unpair.2.unpair.2) hpair
    simp only [Nat.unpair_pair] at h1 h2 h3
    subst h1; subst h2; subst h3
    exact hR
  · intro hR
    refine ⟨k - 1, by omega, i, hi, j, hj, ?_⟩
    have hkeq : k - 1 + 1 = k := by omega
    rw [hkeq, if_pos hR]

end BitEncoder

end LogicUnity.CrossRepo.RnPatternWQODichotomy
