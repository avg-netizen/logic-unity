import LogicUnity.CrossRepo.RnLimitIterationCode

/-!
# A finite original value strictly between sigma and the first two-unit chain

The code has five points, a full row-one chain, and the sole proper row-two
edge `1 -> 2`. A proper row-one edge `3 -> 4` makes the third coordinate a
limit. Together with the pair below it, this realizes every finite sibling
diagram while keeping its unit source fixed. Thus every cover has its first
unit source at least `iterationSup` and its maximum strictly above it.

Restricting an optimal cover of `chainCode 2 0` to its first five points
bounds this code's canonical maximum strictly below `RnCrossBlockCode.value 2 0`.
The witness is a valid original code; the comparison is not restricted to
any previously enumerated family of values. No numerical ordinal calibration
or Candidate A limit-source correspondence is asserted.
-/

namespace LogicUnity.CrossRepo.RnSigmaIntervening

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnLimitIterationCode
open Proofs.N61

/-- The sole proper row-two edge is `1 -> 2`. -/
def second (i j : ℕ) : Prop := i = j ∨ i = 1 ∧ j = 2

instance (i j : ℕ) : Decidable (second i j) := by
  unfold second
  infer_instance

/-- Keep the carrier size symbolic while proving the bit-matrix equations. -/
def prefixCode (s : ℕ) : ℕ :=
  encodeMatrix 2 s (fun r i j =>
    if r = 1 then decide (i ≤ j) else decide (second i j))

theorem prefixCode_size (s : ℕ) : size (prefixCode s) = s :=
  size_encodeMatrix _ _ _

theorem prefixCode_first {s i j : ℕ} (hi : i < s) (hj : j < s) :
    rel (prefixCode s) 1 i j ↔ i ≤ j := by
  rw [prefixCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem prefixCode_second {s i j : ℕ} (hi : i < s) (hj : j < s) :
    rel (prefixCode s) 2 i j ↔ second i j := by
  rw [prefixCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

/-- A five-point full row-one chain with one interior row-two pair. -/
@[irreducible] def code : ℕ := prefixCode 5

theorem code_size : size code = 5 := by
  unfold code
  exact prefixCode_size 5

theorem code_first {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    rel code 1 i j ↔ i ≤ j := by
  unfold code
  exact prefixCode_first hi hj

theorem code_second {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    rel code 2 i j ↔ second i j := by
  unfold code
  exact prefixCode_second hi hj

/-- Validity is in the original bit-coded pattern language. -/
theorem code_pattern : pattern 2 code := by
  refine ⟨by rw [code_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [code_size] at hx hy hz
  have hz0 (a b : ℕ) : rel code 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, code_first hx hx, code_first hx hy,
      code_first hy hz, code_first hx hz, hz0]
    omega
  · simp only [show 1 + 1 = 2 from rfl, code_second hx hx,
      code_second hx hy, code_second hy hz, code_second hx hz,
      code_first hx hy, code_first hy hz]
    unfold second
    omega

/-- Positive covers on the explicit five-point carrier. -/
def Realizes (rows : Rows) (f : Fin 5 → Ord) : Prop :=
  StrictMono f ∧
    (∀ i j, i ≤ j → rows 1 (f i) (f j)) ∧
    (∀ i j, second i.val j.val → rows 2 (f i) (f j))

def toCodeIndex (i : Fin 5) : Fin (size code) :=
  ⟨i.val, by rw [code_size]; exact i.isLt⟩

def fromCodeIndex (i : Fin (size code)) : Fin 5 :=
  ⟨i.val, by rw [← code_size]; exact i.isLt⟩

theorem realizes_of_covers {rows : Rows}
    {f : Fin (size code) → Ord} (hf : covers rows 2 code f) :
    Realizes rows (f ∘ toCodeIndex) := by
  refine ⟨fun i j hij => hf.1 hij, ?_, ?_⟩
  · intro i j hij
    exact hf.2 1 (by decide) _ _ ((code_first i.isLt j.isLt).2 hij)
  · intro i j hij
    exact hf.2 2 le_rfl _ _ ((code_second i.isLt j.isLt).2 hij)

theorem covers_of_realizes {rows : Rows}
    (hzero : ∀ a b, rows 0 a b ↔ a ≤ b)
    {f : Fin 5 → Ord} (hf : Realizes rows f) :
    covers rows 2 code (f ∘ fromCodeIndex) := by
  refine ⟨fun i j hij => hf.1 hij, ?_⟩
  intro r hr i j hij
  have hi : i.val < 5 := (fromCodeIndex i).isLt
  have hj : j.val < 5 := (fromCodeIndex j).isLt
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · have hle : fromCodeIndex i ≤ fromCodeIndex j := by
      simpa [rel, fromCodeIndex] using hij
    exact (hzero _ _).2 (hf.1.monotone hle)
  · exact hf.2.1 _ _ ((code_first hi hj).1 hij)
  · exact hf.2.2 _ _ ((code_second hi hj).1 hij)

/-- The unmarked canonical maximum of this original code. -/
noncomputable def value : Ord := canonicalValue 2 code

/-- The value is attained and is minimal among all original positive covers. -/
theorem value_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    valueIs rows 2 code value := by
  rw [value, ← codeValue_eq_canonical hR code_pattern]
  exact codeValue_valueIs hR code_pattern

theorem value_attained {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ f : Fin 5 → Ord, Realizes rows f ∧ f 4 = value := by
  obtain ⟨g, hg, hmax⟩ := (value_spec hR).1
  let f := g ∘ toCodeIndex
  have hf : Realizes rows f := realizes_of_covers hg
  refine ⟨f, hf, le_antisymm (hmax.2 ⟨_, rfl⟩) ?_⟩
  obtain ⟨i, hi⟩ := hmax.1
  have hle := hf.1.monotone (show fromCodeIndex i ≤ (4 : Fin 5) from
    show (fromCodeIndex i).val ≤ 4 by have := (fromCodeIndex i).isLt; omega)
  change g i ≤ f 4 at hle
  exact hi ▸ hle

/-- Every realization bounds the canonical unmarked maximum. -/
theorem value_le {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 5 → Ord} (hf : Realizes rows f) : value ≤ f 4 := by
  apply (value_spec hR).2
  refine ⟨f ∘ fromCodeIndex, covers_of_realizes hR.1 hf, ?_, ?_⟩
  · exact ⟨toCodeIndex 4, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hf.1.monotone (show fromCodeIndex i ≤ (4 : Fin 5) from
      show (fromCodeIndex i).val ≤ 4 by have := (fromCodeIndex i).isLt; omega)

/-- Each sibling's minimum source lies below this code's first unit source. -/
theorem sibling_source_le {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 5 → Ord} (hf : Realizes rows f) (n : ℕ) :
    minimumMap rows (RnLimitRowCode.diagram n) (RnLimitRowCode.unitSource n) ≤ f 1 := by
  have hlim : Order.IsSuccLimit (f 3) :=
    strict_row_source_isLimit hR Nat.one_pos (by decide)
      (hf.1 (by decide : (3 : Fin 5) < 4)) (hf.2.1 3 4 (by decide))
  have hcov := cov_of_pair_reaching_limit hR (by decide) (by decide)
    (hf.1 (by decide : (0 : Fin 5) < 1))
    (hf.1 (by decide : (1 : Fin 5) < 2))
    (hf.1 (by decide : (2 : Fin 5) < 3)) hlim
    (hf.2.1 0 3 (by decide)) (hf.2.1 1 3 (by decide))
    (hf.2.2 1 2 (Or.inr ⟨rfl, rfl⟩)) n
  simpa only [spanLabels_source] using minimumMap_le hcov (RnLimitRowCode.unitSource n)

/-- The bound also includes every finite free tail on each finite sibling value. -/
theorem sibling_value_add_nat_lt_source {rows : Rows}
    (hR : presents (· ≤ 2) false rows)
    {f : Fin 5 → Ord} (hf : Realizes rows f) (n m : ℕ) :
    RnLimitRowCode.value n + (m : Ord) < f 1 :=
  (RnLimitRowCode.value_add_nat_lt_later_source hR (Nat.lt_succ_self n) m).trans_le
    (sibling_source_le hR hf (n + 1))

/-- Every cover has a first unit source at or above the entire sibling supremum. -/
theorem iterationSup_le_source {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 5 → Ord} (hf : Realizes rows f) : iterationSup ≤ f 1 := by
  apply Ordinal.iSup_le
  intro n
  simpa only [Nat.cast_zero, add_zero] using (sibling_value_add_nat_lt_source hR hf n 0).le

/-- The explicit intervening code has canonical maximum strictly above sigma. -/
theorem iterationSup_lt_value {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    iterationSup < value := by
  obtain ⟨f, hf, htop⟩ := value_attained hR
  exact ((iterationSup_le_source hR hf).trans_lt
    (hf.1 (by decide : (1 : Fin 5) < 4))).trans_eq htop

/-- Include the five points as the proper initial segment of the six-point chain. -/
def intoChain (i : Fin 5) : Fin (3 * 2 + 0) := ⟨i.val, by have := i.isLt; omega⟩

theorem realizes_of_chain {rows : Rows} {f : Fin (3 * 2 + 0) → Ord}
    (hf : RnCrossBlockComparison.Realizes rows 2 0 f) :
    Realizes rows (f ∘ intoChain) := by
  refine ⟨fun i j hij => hf.1 hij, ?_, ?_⟩
  · intro i j hij
    apply hf.2.1
    change RnCrossBlockCode.first 2 i.val j.val
    exact ⟨hij, Or.inr (by have := j.isLt; omega)⟩
  · intro i j hij
    apply hf.2.2
    change RnCompositionalCode.second 2 i.val j.val
    unfold second at hij
    unfold RnCompositionalCode.second
    rcases hij with h | ⟨hi, hj⟩
    · exact Or.inl h
    · right
      omega

/-- Restriction of an optimal full-chain cover gives a strict upper bound. -/
theorem value_lt_chain_value {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    value < RnCrossBlockCode.value 2 0 := by
  obtain ⟨f, hf, htop⟩ := RnCrossBlockComparison.value_attained hR
    (show 0 < 3 * 2 + 0 by decide)
  apply (value_le hR (realizes_of_chain hf)).trans_lt
  change f (intoChain 4) < RnCrossBlockCode.value 2 0
  exact (hf.1 (show intoChain 4 < RnCrossBlockComparison.top 2 0 (by decide) from
    show 4 < 3 * 2 + 0 - 1 by decide)).trans_eq htop

/-- Full original-domain counterexample to the proposed first-value identification. -/
theorem intervening_value {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    pattern 2 code ∧ valueIs rows 2 code value ∧
      iterationSup < value ∧ value < RnCrossBlockCode.value 2 0 :=
  ⟨code_pattern, value_spec hR, iterationSup_lt_value hR, value_lt_chain_value hR⟩

/-- `C(2,0)` is not the least canonical value strictly above sigma. -/
theorem chain_value_not_least {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ¬ IsLeast {v : Ord | iterationSup < v ∧ ∃ c, pattern 2 c ∧ valueIs rows 2 c v}
      (RnCrossBlockCode.value 2 0) := by
  intro hleast
  have hle := hleast.2 (show value ∈
      {v : Ord | iterationSup < v ∧ ∃ c, pattern 2 c ∧ valueIs rows 2 c v} from
    ⟨iterationSup_lt_value hR, code, code_pattern, value_spec hR⟩)
  exact (not_le.2 (value_lt_chain_value hR)) hle

end LogicUnity.CrossRepo.RnSigmaIntervening
