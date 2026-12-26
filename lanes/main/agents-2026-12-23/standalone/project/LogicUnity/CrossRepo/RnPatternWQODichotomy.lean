-- Origin: logic-unity, module LogicUnity.CrossRepo.RnPatternWQODichotomy; 59 of 1263 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Full Carlson (2016) Pattern-WQO Dichotomy

Component 5 of the I-1 programme (*WQO under coverings & concrete mathematical incompleteness*).

Formalizes the complete dichotomy of Timothy J. Carlson,
*Generalizing Kruskal's theorem to pairs of cohabitating trees*
(Arch. Math. Logic 55 (2016), 37–48, §§4–5), directly on `OriginalProblems.Patterns.pattern`:

1. **Full Unbounded-Depth Covering-WQO for Order-2 Patterns (Carlson 2016, Theorem 4.1):**
   * `pattern2_wqo`: ALL valid order-2 patterns (`pattern 2 c`, with NO bound on `<₂`-depth)
     are well-quasi-ordered under Carlson's order-2 covering `CodeCovers`, closing the
     bounded-depth caveat of `RnRespectingForestWQO` (A-R1135).
   * `ii4_pattern2_covers`: discharges `OriginalProblems.Patterns.ii4 2 (fun _ => True) CodeCovers`.
   * `pattern2_wqo_value` & `pattern2_wqo_valueIndex`: simultaneous monotonicity of
     `canonicalValue 2` and Carlson's `κ`-index (`valueIndex`) in every pure-`R₂` presentation.

2. **Order-2 Patterns Are NOT WQO Under Exact Embeddings (Carlson 2016, Theorem 4.3 / Corollary 4.4):**
   * `embBadCode n`: explicit family of valid `pattern 2` natural-number codes of size `2n + 8`
     encoding Carlson's lexicographically ordered substructures `P_n ⊆ ({0,1}*, ≤₁, ≤₂)`.
   * `embBadCode_pattern`: `∀ n, pattern 2 (embBadCode n)`.
   * `embBadCode_not_emb_unordered`: for all `i < j`, `¬ CodeEmbUnordered 2 (embBadCode i) (embBadCode j)`
     (even forgetting the linear order `≤₀`).
   * `pattern2_not_wqo_emb` & `not_ii4_pattern2_emb`: refutes WQO under `CodeEmbN 2`
     (and `CodeEmbUnordered 2`).

3. **Order-3 Patterns of `<₃`-Height 1 Are NOT WQO Under Coverings (Carlson 2016, Theorem 5.1 / Corollary 5.2):**
   * `cov3BadCode n`: explicit family of valid `pattern 3` natural-number codes of size `2n + 8`
     and `<₃`-height 1 encoding Carlson's substructures `Q_n ⊆ ({0,1}*, ≤₁, ≤₂, ≤₃)`.
   * `cov3BadCode_pattern` & `cov3BadCode_depth3_le_one`: `∀ n, pattern 3 (cov3BadCode n)` and
     every node has at most one strict `<₃`-predecessor.
   * `cov3BadCode_not_covers_unordered`: for all `i < j`,
     `¬ CodeCoversUnordered 3 (cov3BadCode i) (cov3BadCode j)` (even forgetting `≤₀`).
   * `pattern3_height1_not_wqo_covers`, `pattern3_not_wqo_covers`, and `not_ii4_pattern3_covers`.

4. **Concrete `< ε₀` corroboration** via `R1Calculator.endpoint` and `R1Calculator.intervalCheck`
   (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnPatternWQODichotomy

open Ordinal

open OriginalProblems.Patterns

/-! ### 3. Generic Pattern Code Encoder and Carlson's Common Carrier `X_n` -/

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
