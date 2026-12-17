import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnCompositionalCode
import LogicUnity.CrossRepo.RnCodedMinima
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
import LogicUnity.CrossRepo.RnIndexCalibrationEpsilon
import R1Calculator.Correctness

/-!
# Verified Serial Addition of Order-Two Pattern Witnesses and `ε₀·a + ω·b + c` Compiler

Towards `ROADMAP.md` queue item `COMPILER`:
"For each normalized unit notation `t` below `φ(2,0)`, compute a valid order-two code whose
least top has index `t`, with serial addition on witnesses."

This module establishes:
1. **Computable executable code constructors** in the original `encodeMatrix 2` format
   (using `rawRowBit` directly so every constructor is fully computable, not `noncomputable`):
   - `pointCode` (1 isolated point, value `0`, index `0`)
   - `tailCode n` (`n` isolated points)
   - `omegaPairCode` (2 points `0 <₁ 1`, value `ω + 1`, index `ω`)
   - `eps0UnitCode` (= `serialCode 1 0`, 3 points `0 <₁ 1 <₂ 2`, value `ε₀·(ω+1)`, index `ε₀`)
   - `serialCat c₁ c₂` (serial concatenation with no cross-block positive edges)
   - `serialRep c n` (`n`-fold serial repetition)
2. **Exact structural & covering laws** for `serialCat`: `serialCat_size`, `serialCat_rel`,
   `serialCat_pattern`, and `covers_serialCat_iff`.
3. **Exact `canonicalValue` and `valueIndex` serial-addition theorems** (via
   `RnSerialCalibration.shift_iff` and `RnCanonicalOrderTypeLaws.valueIndex_add`):
   - `serialCat_canonicalValue_add` / `serialCat_valueIndex_add`: whenever every cover of `c₂`
     starts strictly above `0` (in particular whenever `HasZeroEdge c₂`: `∃ j > 0, rel c₂ 1 0 j`),
     `canonicalValue 2 (serialCat c₁ c₂) = canonicalValue 2 c₁ + canonicalValue 2 c₂` and
     `valueIndex` is strictly additive.
   - `serialCat_point_canonicalValue` / `serialCat_point_valueIndex`: appending `pointCode` adds `1`.
   - `serialCat_tail_canonicalValue` / `serialCat_tail_valueIndex`: appending `tailCode n` adds `n`.
   - `serialRep_canonicalValue` / `serialRep_valueIndex`: repeating a `NoZeroStart` code `n ≥ 1`
     times multiplies both value and index by `n`.
4. **Verified computable compiler `compileLinear (a b c : ℕ) : ℕ`** for `ε₀ * a + ω * b + c`
   (`0 < a + b + c`), proving `pattern 2`, exact `valueIndex`, and strict lexicographic
   order preservation/reflection, plus `R1Calculator` `by decide` checks on
   `0, 1, 2, ω, ω+1, ω+2, ω², ω^ω`.

Scope note: this does **not** yet define computable `powOmega` (`α ↦ ω^α`) or `epsCode`
(`α ↦ ε_α`) on arbitrary `EffectiveSelfIndexedEpsilon.Code` notations below `φ(2,0)`.
Once those two constructors are supplied with `HasZeroEdge` witnesses, `serialCat` and
`serialRep` directly discharge the `.node e n r` case of the full compiler.
-/

namespace LogicUnity.CrossRepo.UnitNotationCompiler

open Ordinal OriginalProblems.Patterns Proofs.N61
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall hardWall_zero shift_iff)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws (valueIndex_add addRange)
open LogicUnity.CrossRepo.RnCodedMinima (codeValue_valueIs codeValue_eq_canonical)
open LogicUnity.CrossRepo.RnCompositionalCode (serialCode serialCode_size serialCode_pattern)
open LogicUnity.CrossRepo.RnKappaIndex (canonical_hardWall)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Computable order-two code constructors -/

/-- A single isolated point (no proper row-1 or row-2 edges). -/
def pointCode : ℕ :=
  encodeMatrix 2 1 (fun _ i j => decide (i = j))

/-- `n` isolated points (no proper row-1 or row-2 edges). -/
def tailCode (n : ℕ) : ℕ :=
  encodeMatrix 2 n (fun _ i j => decide (i = j))

/-- Two points with the single proper edge `0 <₁ 1` (no proper row-2 edges). -/
def omegaPairCode : ℕ :=
  encodeMatrix 2 2 (fun r i j =>
    if r = 1 then decide (i ≤ j) else decide (i = j))

/-- Three points `0 <₁ 1 <₂ 2`, `0 <₁ 2` (the first `R₂` unit, `serialCode 1 0`). -/
def eps0UnitCode : ℕ := serialCode 1 0

/-- Computable serial concatenation of two order-two pattern codes with no cross-block
positive edges. -/
def serialCat (c₁ c₂ : ℕ) : ℕ :=
  let s₁ := size c₁
  let s₂ := size c₂
  encodeMatrix 2 (s₁ + s₂) (fun r i j =>
    (decide (i < s₁) && decide (j < s₁) && rawRowBit c₁ r i j) ||
    (decide (s₁ ≤ i) && decide (s₁ ≤ j) && rawRowBit c₂ r (i - s₁) (j - s₁)))

/-- Computable `n`-fold serial repetition of a code (for `n ≥ 1`). -/
def serialRep (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => c
  | n + 2 => serialCat (serialRep c (n + 1)) c

/-! ### 2. Size, relation, and pattern validity -/

theorem pointCode_size : size pointCode = 1 := size_encodeMatrix _ _ _
theorem tailCode_size (n : ℕ) : size (tailCode n) = n := size_encodeMatrix _ _ _
theorem omegaPairCode_size : size omegaPairCode = 2 := size_encodeMatrix _ _ _
theorem eps0UnitCode_size : size eps0UnitCode = 3 := by
  simp [eps0UnitCode, serialCode_size]

theorem serialCat_size (c₁ c₂ : ℕ) : size (serialCat c₁ c₂) = size c₁ + size c₂ :=
  size_encodeMatrix _ _ _

theorem serialCat_rel {c₁ c₂ r i j : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hi : i < size c₁ + size c₂) (hj : j < size c₁ + size c₂) :
    rel (serialCat c₁ c₂) r i j ↔
      (i < size c₁ ∧ j < size c₁ ∧ rel c₁ r i j) ∨
      (size c₁ ≤ i ∧ size c₁ ≤ j ∧ rel c₂ r (i - size c₁) (j - size c₁)) := by
  rw [serialCat, rel_encodeMatrix _ _ _ hr1 hr2 hi hj]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [rawRowBit_spec c₁ r i j (by omega), rawRowBit_spec c₂ r (i - size c₁) (j - size c₁) (by omega)]
  tauto

theorem tailCode_rel {n r i j : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hi : i < n) (hj : j < n) :
    rel (tailCode n) r i j ↔ i = j := by
  rw [tailCode, rel_encodeMatrix _ _ _ hr1 hr2 hi hj]
  simp

theorem omegaPairCode_rel1 {i j : ℕ} (hi : i < 2) (hj : j < 2) :
    rel omegaPairCode 1 i j ↔ i ≤ j := by
  rw [omegaPairCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem omegaPairCode_rel2 {i j : ℕ} (hi : i < 2) (hj : j < 2) :
    rel omegaPairCode 2 i j ↔ i = j := by
  rw [omegaPairCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem tailCode_pattern {n : ℕ} (hn : 0 < n) : pattern 2 (tailCode n) := by
  refine ⟨by rw [tailCode_size]; exact hn, ?_⟩
  intro r hr x hx y hy z hz
  rw [tailCode_size] at hx hy hz
  have hr' : r = 0 ∨ r = 1 := by omega
  have hr1 : ∀ {a b}, a < n → b < n → (rel (tailCode n) 1 a b ↔ a = b) :=
    fun ha hb => tailCode_rel (by decide) (by decide) ha hb
  have hr2 : ∀ {a b}, a < n → b < n → (rel (tailCode n) 2 a b ↔ a = b) :=
    fun ha hb => tailCode_rel (by decide) (by decide) ha hb
  have hr0 : ∀ a b, rel (tailCode n) 0 a b ↔ a ≤ b := fun _ _ => by simp [rel]
  rcases hr' with rfl | rfl
  · refine ⟨(hr1 hx hx).2 rfl, ?_, ?_, ?_⟩
    · intro h; rw [hr0]; rw [hr1 hx hy] at h; omega
    · intro h1 h2; rw [hr1 hx hz]; rw [hr1 hx hy] at h1; rw [hr1 hy hz] at h2; omega
    · intro h1 h2 h3; rw [hr1 hx hy]; rw [hr0] at h1 h2; rw [hr1 hx hz] at h3; omega
  · refine ⟨(hr2 hx hx).2 rfl, ?_, ?_, ?_⟩
    · intro h; rw [hr1 hx hy]; rw [hr2 hx hy] at h; exact h
    · intro h1 h2; rw [hr2 hx hz]; rw [hr2 hx hy] at h1; rw [hr2 hy hz] at h2; omega
    · intro h1 h2 h3; rw [hr2 hx hy]; rw [hr1 hx hy] at h1; rw [hr1 hy hz] at h2; omega

theorem pointCode_pattern : pattern 2 pointCode := by
  simpa [pointCode, tailCode] using tailCode_pattern (show 0 < 1 by decide)

theorem omegaPairCode_pattern : pattern 2 omegaPairCode := by
  refine ⟨by rw [omegaPairCode_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [omegaPairCode_size] at hx hy hz
  have hr' : r = 0 ∨ r = 1 := by omega
  have hr0 : ∀ a b, rel omegaPairCode 0 a b ↔ a ≤ b := fun _ _ => by simp [rel]
  rcases hr' with rfl | rfl
  · refine ⟨(omegaPairCode_rel1 hx hx).2 le_rfl, ?_, ?_, ?_⟩
    · intro h; rw [hr0]; exact (omegaPairCode_rel1 hx hy).1 h
    · intro h1 h2
      exact (omegaPairCode_rel1 hx hz).2
        (le_trans ((omegaPairCode_rel1 hx hy).1 h1) ((omegaPairCode_rel1 hy hz).1 h2))
    · intro h1 _ _
      exact (omegaPairCode_rel1 hx hy).2 ((hr0 x y).1 h1)
  · refine ⟨(omegaPairCode_rel2 hx hx).2 rfl, ?_, ?_, ?_⟩
    · intro h
      have heq := (omegaPairCode_rel2 hx hy).1 h
      exact (omegaPairCode_rel1 hx hy).2 heq.le
    · intro h1 h2
      exact (omegaPairCode_rel2 hx hz).2
        (((omegaPairCode_rel2 hx hy).1 h1).trans ((omegaPairCode_rel2 hy hz).1 h2))
    · intro h1 h2 h3
      have hxy := (omegaPairCode_rel1 hx hy).1 h1
      have hyz := (omegaPairCode_rel1 hy hz).1 h2
      have hxz := (omegaPairCode_rel2 hx hz).1 h3
      exact (omegaPairCode_rel2 hx hy).2 (le_antisymm hxy (hxz ▸ hyz))

theorem eps0UnitCode_pattern : pattern 2 eps0UnitCode :=
  serialCode_pattern (by decide)

theorem serialCat_pattern {c₁ c₂ : ℕ} (h1 : pattern 2 c₁) (h2 : pattern 2 c₂) :
    pattern 2 (serialCat c₁ c₂) := by
  refine ⟨by rw [serialCat_size]; exact Nat.add_pos_left h1.1 _, ?_⟩
  intro r hr x hx y hy z hz
  rw [serialCat_size] at hx hy hz
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hr' with rfl | rfl
  · simp only [zero_add]
    have r1 := fun {a b} (ha : a < size c₁ + size c₂) (hb : b < size c₁ + size c₂) =>
      serialCat_rel (c₁ := c₁) (c₂ := c₂) (r := 1) (by decide) (by decide) ha hb
    have h0 : ∀ a b, rel (serialCat c₁ c₂) 0 a b ↔ a ≤ b := fun _ _ => by simp [rel]
    have ax1 := h1.2 0 (by decide)
    have ax2 := h2.2 0 (by decide)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [r1 hx hx]
      by_cases hx1 : x < size c₁
      · exact Or.inl ⟨hx1, hx1, (ax1 x hx1 x hx1 x hx1).1⟩
      · exact Or.inr ⟨by omega, by omega,
          (ax2 (x - size c₁) (by omega) (x - size c₁) (by omega) (x - size c₁) (by omega)).1⟩
    · intro hxy; rw [r1 hx hy] at hxy; rw [h0]
      rcases hxy with ⟨hx1, hy1, h⟩ | ⟨hx1, hy1, h⟩
      · simpa [rel] using (ax1 x hx1 y hy1 x hx1).2.1 h
      · have := (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega)
          (x - size c₁) (by omega)).2.1 h
        simp [rel] at this; omega
    · intro hxy hyz; rw [r1 hx hy] at hxy; rw [r1 hy hz] at hyz; rw [r1 hx hz]
      rcases hxy with ⟨hx1, hy1, h1'⟩ | ⟨hx1, hy1, h1'⟩ <;>
        rcases hyz with ⟨hy1', hz1, h2'⟩ | ⟨hy1', hz1, h2'⟩
      · exact Or.inl ⟨hx1, hz1, (ax1 x hx1 y hy1 z hz1).2.2.1 h1' h2'⟩
      · omega
      · omega
      · exact Or.inr ⟨hx1, hz1,
          (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega) (z - size c₁) (by omega)).2.2.1 h1' h2'⟩
    · intro hxy hyz hxz; rw [r1 hx hz] at hxz; rw [h0] at hxy hyz; rw [r1 hx hy]
      rcases hxz with ⟨hx1, hz1, h⟩ | ⟨hx1, hz1, h⟩
      · exact Or.inl ⟨hx1, by omega,
          (ax1 x hx1 y (by omega) z hz1).2.2.2 (by simpa [rel] using hxy) (by simpa [rel] using hyz) h⟩
      · exact Or.inr ⟨hx1, by omega,
          (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega) (z - size c₁) (by omega)).2.2.2
            (by simp [rel]; omega) (by simp [rel]; omega) h⟩
  · simp only [show 1 + 1 = 2 from rfl]
    have r1 := fun {a b} (ha : a < size c₁ + size c₂) (hb : b < size c₁ + size c₂) =>
      serialCat_rel (c₁ := c₁) (c₂ := c₂) (r := 1) (by decide) (by decide) ha hb
    have r2 := fun {a b} (ha : a < size c₁ + size c₂) (hb : b < size c₁ + size c₂) =>
      serialCat_rel (c₁ := c₁) (c₂ := c₂) (r := 2) (by decide) (by decide) ha hb
    have ax1 := h1.2 1 (by decide)
    have ax2 := h2.2 1 (by decide)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [r2 hx hx]
      by_cases hx1 : x < size c₁
      · exact Or.inl ⟨hx1, hx1, (ax1 x hx1 x hx1 x hx1).1⟩
      · exact Or.inr ⟨by omega, by omega,
          (ax2 (x - size c₁) (by omega) (x - size c₁) (by omega) (x - size c₁) (by omega)).1⟩
    · intro hxy; rw [r2 hx hy] at hxy; rw [r1 hx hy]
      rcases hxy with ⟨hx1, hy1, h⟩ | ⟨hx1, hy1, h⟩
      · exact Or.inl ⟨hx1, hy1, (ax1 x hx1 y hy1 x hx1).2.1 h⟩
      · exact Or.inr ⟨hx1, hy1,
          (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega) (x - size c₁) (by omega)).2.1 h⟩
    · intro hxy hyz; rw [r2 hx hy] at hxy; rw [r2 hy hz] at hyz; rw [r2 hx hz]
      rcases hxy with ⟨hx1, hy1, h1'⟩ | ⟨hx1, hy1, h1'⟩ <;>
        rcases hyz with ⟨hy1', hz1, h2'⟩ | ⟨hy1', hz1, h2'⟩
      · exact Or.inl ⟨hx1, hz1, (ax1 x hx1 y hy1 z hz1).2.2.1 h1' h2'⟩
      · omega
      · omega
      · exact Or.inr ⟨hx1, hz1,
          (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega) (z - size c₁) (by omega)).2.2.1 h1' h2'⟩
    · intro hxy hyz hxz; rw [r2 hx hz] at hxz; rw [r1 hx hy] at hxy; rw [r1 hy hz] at hyz; rw [r2 hx hy]
      rcases hxz with ⟨hx1, hz1, h⟩ | ⟨hx1, hz1, h⟩ <;>
        rcases hxy with ⟨hx1', hy1, h1'⟩ | ⟨hx1', hy1, h1'⟩ <;>
        rcases hyz with ⟨hy1', hz1', h2'⟩ | ⟨hy1', hz1', h2'⟩
      · exact Or.inl ⟨hx1, hy1, (ax1 x hx1 y hy1 z hz1).2.2.2 h1' h2' h⟩
      all_goals try omega
      · exact Or.inr ⟨hx1, hy1,
          (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega) (z - size c₁) (by omega)).2.2.2 h1' h2' h⟩

theorem serialRep_pattern {c : ℕ} (hc : pattern 2 c) {n : ℕ} (hn : 0 < n) :
    pattern 2 (serialRep c n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hc
    | succ m => exact serialCat_pattern (ih (Nat.succ_pos m)) hc

/-! ### 3. Covering decomposition and exact `value`/`valueIndex` serial addition -/

/-- Exact decomposition of a positive cover of `serialCat c₁ c₂`. -/
theorem covers_serialCat_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c₁ c₂ : ℕ} (h1 : pattern 2 c₁) (h2 : pattern 2 c₂)
    (f : Fin (size (serialCat c₁ c₂)) → O) :
    covers rows 2 (serialCat c₁ c₂) f ↔
      covers rows 2 c₁ (fun i => f ⟨i.1, by rw [serialCat_size]; omega⟩) ∧
      covers rows 2 c₂ (fun j => f ⟨size c₁ + j.1, by rw [serialCat_size]; omega⟩) ∧
      f ⟨size c₁ - 1, by rw [serialCat_size]; have := h1.1; omega⟩ <
        f ⟨size c₁, by rw [serialCat_size]; have := h2.1; omega⟩ := by
  have hs1 := h1.1
  have hs2 := h2.1
  have hsz := serialCat_size c₁ c₂
  let emb₁ : Fin (size c₁) → Fin (size (serialCat c₁ c₂)) := fun i => ⟨i.1, by omega⟩
  let emb₂ : Fin (size c₂) → Fin (size (serialCat c₁ c₂)) := fun j => ⟨size c₁ + j.1, by omega⟩
  constructor
  · rintro ⟨hf, hrel⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      exact hf (show emb₁ i < emb₁ j from hij)
    · intro k hk i j hij
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · have hle : i.1 ≤ j.1 := by simpa [rel] using hij
        exact (hR.1 _ _).2 (hf.monotone (show emb₁ i ≤ emb₁ j from hle))
      · apply hrel k hk (emb₁ i) (emb₁ j)
        rw [serialCat_rel hkp hk (by have := i.isLt; omega) (by have := j.isLt; omega)]
        exact Or.inl ⟨i.isLt, j.isLt, hij⟩
    · intro i j hij
      exact hf (show emb₂ i < emb₂ j by change size c₁ + i.1 < size c₁ + j.1; omega)
    · intro k hk i j hij
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · have hle : i.1 ≤ j.1 := by simpa [rel] using hij
        exact (hR.1 _ _).2 (hf.monotone (show emb₂ i ≤ emb₂ j by
          change size c₁ + i.1 ≤ size c₁ + j.1; omega))
      · apply hrel k hk (emb₂ i) (emb₂ j)
        change rel (serialCat c₁ c₂) k (size c₁ + i.1) (size c₁ + j.1)
        rw [serialCat_rel hkp hk (by have := i.isLt; omega) (by have := j.isLt; omega)]
        right
        refine ⟨by omega, by omega, ?_⟩
        simpa only [Nat.add_sub_cancel_left] using hij
    · exact hf (show (⟨size c₁ - 1, by omega⟩ : Fin (size (serialCat c₁ c₂))) <
        ⟨size c₁, by omega⟩ by change size c₁ - 1 < size c₁; omega)
  · rintro ⟨⟨hf1, hr1⟩, ⟨hf2, hr2⟩, hgap⟩
    have hf : StrictMono f := by
      intro i j hij
      have hval : i.1 < j.1 := hij
      by_cases hi1 : i.1 < size c₁
      · by_cases hj1 : j.1 < size c₁
        · have hlt : f (emb₁ ⟨i.1, hi1⟩) < f (emb₁ ⟨j.1, hj1⟩) :=
            hf1 (show (⟨i.1, hi1⟩ : Fin (size c₁)) < ⟨j.1, hj1⟩ from hval)
          exact hlt
        · have hle1 : f i ≤ f ⟨size c₁ - 1, by omega⟩ := by
            by_cases heq : i.1 = size c₁ - 1
            · exact (congrArg f (Fin.ext heq)).le
            · have hlt : f (emb₁ ⟨i.1, hi1⟩) < f (emb₁ ⟨size c₁ - 1, by omega⟩) :=
                hf1 (show (⟨i.1, hi1⟩ : Fin (size c₁)) < ⟨size c₁ - 1, by omega⟩ by
                  change i.1 < size c₁ - 1; omega)
              exact hlt.le
          have hle2 : f ⟨size c₁, by omega⟩ ≤ f j := by
            by_cases heq : j.1 = size c₁
            · exact (congrArg f (Fin.ext heq)).ge
            · have hj2 : j.1 - size c₁ < size c₂ := by have := j.isLt; omega
              have hlt := hf2 (show (⟨0, hs2⟩ : Fin (size c₂)) < ⟨j.1 - size c₁, hj2⟩ by
                change 0 < j.1 - size c₁; omega)
              have e0 : emb₂ ⟨0, hs2⟩ = ⟨size c₁, by omega⟩ := Fin.ext (by simp [emb₂])
              have ej : emb₂ ⟨j.1 - size c₁, hj2⟩ = j := Fin.ext (by dsimp [emb₂]; omega)
              have hlt' : f (emb₂ ⟨0, hs2⟩) < f (emb₂ ⟨j.1 - size c₁, hj2⟩) := hlt
              rw [e0, ej] at hlt'
              exact hlt'.le
          exact hle1.trans_lt (hgap.trans_le hle2)
      · have hj1 : size c₁ ≤ j.1 := by omega
        have hi2 : i.1 - size c₁ < size c₂ := by have := i.isLt; omega
        have hj2 : j.1 - size c₁ < size c₂ := by have := j.isLt; omega
        have hlt : f (emb₂ ⟨i.1 - size c₁, hi2⟩) < f (emb₂ ⟨j.1 - size c₁, hj2⟩) :=
          hf2 (show (⟨i.1 - size c₁, hi2⟩ : Fin (size c₂)) < ⟨j.1 - size c₁, hj2⟩ by
            change i.1 - size c₁ < j.1 - size c₁; omega)
        have ei : emb₂ ⟨i.1 - size c₁, hi2⟩ = i := Fin.ext (by dsimp [emb₂]; omega)
        have ej : emb₂ ⟨j.1 - size c₁, hj2⟩ = j := Fin.ext (by dsimp [emb₂]; omega)
        rw [ei, ej] at hlt
        exact hlt
    refine ⟨hf, ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have hle : i.1 ≤ j.1 := by rw [rel, if_pos rfl] at hij; exact hij
      exact (hR.1 _ _).2 (hf.monotone hle)
    · have hi' : i.1 < size c₁ + size c₂ := by have := i.isLt; omega
      have hj' : j.1 < size c₁ + size c₂ := by have := j.isLt; omega
      rw [serialCat_rel hkp hk hi' hj'] at hij
      rcases hij with ⟨hi1, hj1, h⟩ | ⟨hi1, hj1, h⟩
      · exact hr1 k hk ⟨i.1, hi1⟩ ⟨j.1, hj1⟩ h
      · have h' : rows k (f (emb₂ ⟨i.1 - size c₁, by omega⟩)) (f (emb₂ ⟨j.1 - size c₁, by omega⟩)) :=
          hr2 k hk ⟨i.1 - size c₁, by omega⟩ ⟨j.1 - size c₁, by omega⟩ h
        have ei : emb₂ ⟨i.1 - size c₁, by omega⟩ = i := Fin.ext (by dsimp [emb₂]; omega)
        have ej : emb₂ ⟨j.1 - size c₁, by omega⟩ = j := Fin.ext (by dsimp [emb₂]; omega)
        rw [ei, ej] at h'
        exact h'

/-- The last index of a cover gives the greatest value in its range. -/
private theorem isGreatest_last {n : ℕ} (hn : 0 < n) {f : Fin n → O} (hf : StrictMono f) :
    IsGreatest (Set.range f) (f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :=
  ⟨⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, rfl⟩, by
    rintro _ ⟨i, rfl⟩
    exact hf.monotone (Nat.le_sub_one_of_lt i.isLt)⟩

private theorem rel_le_of_pattern {c k i j : ℕ} (hc : pattern 2 c)
    (hi : i < size c) (hj : j < size c) (hk : k ≤ 2) (h : rel c k i j) : i ≤ j := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simpa [rel] using h
  · simpa [rel] using (hc.2 0 (by decide) i hi j hj i hi).2.1 h
  · have h1 : rel c 1 i j := (hc.2 1 (by decide) i hi j hj i hi).2.1 h
    simpa [rel] using (hc.2 0 (by decide) i hi j hj i hi).2.1 h1

/-- Above a hard wall `H`, `g ↦ H + g` preserves and reflects positive covers. -/
theorem covers_shift_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {H : O} (hH : HardWall rows H) {c : ℕ} (hc : pattern 2 c) (g : Fin (size c) → O) :
    covers rows 2 c (fun i => H + g i) ↔ covers rows 2 c g := by
  constructor
  · rintro ⟨hg, hr⟩
    have hg' : StrictMono g := fun i j hij => (add_lt_add_iff_left H).1 (hg hij)
    refine ⟨hg', ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have hle : i ≤ j := by simpa [rel] using hij
      exact (hR.1 _ _).2 (hg'.monotone hle)
    · have hle : g i ≤ g j :=
        hg'.monotone (rel_le_of_pattern hc i.isLt j.isLt hk hij)
      have hs := shift_iff hR hH (g j) (g i) hle
      have hr' := hr k hk i j hij
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact hs.1.1 hr'
      · exact hs.2.1 hr'
  · rintro ⟨hg, hr⟩
    refine ⟨fun i j hij => (add_lt_add_iff_left H).2 (hg hij), ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have hle : i ≤ j := by simpa [rel] using hij
      exact (hR.1 _ _).2 ((add_le_add_iff_left H).2 (hg.monotone hle))
    · have hle : g i ≤ g j :=
        hg.monotone (rel_le_of_pattern hc i.isLt j.isLt hk hij)
      have hs := shift_iff hR hH (g j) (g i) hle
      have hr' := hr k hk i j hij
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact hs.1.2 hr'
      · exact hs.2.2 hr'

/-- Syntactic edge `0 <₁ j` forces every cover to start strictly above `0`. -/
def HasZeroEdge (c : ℕ) : Prop := ∃ j, 0 < j ∧ j < size c ∧ rel c 1 0 j

/-- Semantic condition: every cover of `c` starts strictly above `0`. -/
def NoZeroStart (rows : Rows) {c : ℕ} (hc : pattern 2 c) : Prop :=
  ∀ f, covers rows 2 c f → 0 < f ⟨0, hc.1⟩

theorem noZeroStart_of_hasZeroEdge {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c) : NoZeroStart rows hc := by
  obtain ⟨j, hjpos, hjlt, hrel⟩ := hz
  intro f hf
  by_contra h0
  have heq : f ⟨0, hc.1⟩ = 0 := le_antisymm (not_lt.1 h0) bot_le
  have hlt : f ⟨0, hc.1⟩ < f ⟨j, hjlt⟩ :=
    hf.1 (show (⟨0, hc.1⟩ : Fin (size c)) < ⟨j, hjlt⟩ from hjpos)
  rw [heq] at hlt
  have hr1 : rows 1 0 (f ⟨j, hjlt⟩) := by
    rw [← heq]
    exact hf.2 1 (by decide) ⟨0, hc.1⟩ ⟨j, hjlt⟩ hrel
  exact (hardWall_zero hR) 0 le_rfl (f ⟨j, hjlt⟩) hlt hr1

/-- **Exact serial addition of `canonicalValue 2`.** If `c₁, c₂` are valid order-two
codes and every cover of `c₂` starts strictly above `0`, then the least top of
`serialCat c₁ c₂` is literally `canonicalValue 2 c₁ + canonicalValue 2 c₂`. -/
theorem serialCat_canonicalValue_add {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c₁ c₂ : ℕ} (h1 : pattern 2 c₁) (h2 : pattern 2 c₂) (hnz : NoZeroStart rows h2) :
    canonicalValue 2 (serialCat c₁ c₂) =
      canonicalValue 2 c₁ + canonicalValue 2 c₂ := by
  have h12 : pattern 2 (serialCat c₁ c₂) := serialCat_pattern h1 h2
  have hv1 := codeValue_valueIs hR h1
  have hv2 := codeValue_valueIs hR h2
  have hv12 := codeValue_valueIs hR h12
  rw [codeValue_eq_canonical hR h1] at hv1
  rw [codeValue_eq_canonical hR h2] at hv2
  rw [codeValue_eq_canonical hR h12] at hv12
  set H₁ := canonicalValue 2 c₁
  set H₂ := canonicalValue 2 c₂
  have hH₁_mem : H₁ ∈ canonicalRange 2 := ⟨c₁, h1, rfl⟩
  have hH₁_wall : HardWall rows H₁ := canonical_hardWall hR ⟨H₁, hH₁_mem⟩
  have hsz := serialCat_size c₁ c₂
  have hs1 := h1.1
  have hs2 := h2.1
  apply le_antisymm
  · obtain ⟨f₁, hf₁, htop₁⟩ := hv1.1
    obtain ⟨f₂, hf₂, htop₂⟩ := hv2.1
    have hlast₁ : f₁ ⟨size c₁ - 1, Nat.sub_lt hs1 Nat.one_pos⟩ = H₁ :=
      IsGreatest.unique (isGreatest_last hs1 hf₁.1) htop₁
    have hlast₂ : f₂ ⟨size c₂ - 1, Nat.sub_lt hs2 Nat.one_pos⟩ = H₂ :=
      IsGreatest.unique (isGreatest_last hs2 hf₂.1) htop₂
    have hf₂_pos : 0 < f₂ ⟨0, hs2⟩ := hnz f₂ hf₂
    let f : Fin (size (serialCat c₁ c₂)) → O := fun i =>
      if hi : i.1 < size c₁ then f₁ ⟨i.1, hi⟩
      else H₁ + f₂ ⟨i.1 - size c₁, by have := i.isLt; omega⟩
    have hf_cov : covers rows 2 (serialCat c₁ c₂) f := by
      rw [covers_serialCat_iff hR h1 h2 f]
      refine ⟨?_, ?_, ?_⟩
      · have hfeq : (fun i : Fin (size c₁) => f ⟨i.1, by rw [serialCat_size]; omega⟩) = f₁ := by
          funext i; exact dif_pos i.isLt
        rw [hfeq]; exact hf₁
      · have hsh : (fun j : Fin (size c₂) => f ⟨size c₁ + j.1, by rw [serialCat_size]; omega⟩) =
            fun j => H₁ + f₂ j := by
          funext j
          change (if hi : size c₁ + j.1 < size c₁ then f₁ ⟨size c₁ + j.1, hi⟩
            else H₁ + f₂ ⟨size c₁ + j.1 - size c₁, by omega⟩) = H₁ + f₂ j
          rw [dif_neg (by omega)]
          exact congrArg (H₁ + ·) (congrArg f₂ (Fin.ext (Nat.add_sub_cancel_left _ _)))
        rw [hsh]
        exact (covers_shift_iff hR hH₁_wall h2 f₂).2 hf₂
      · change (if hi : size c₁ - 1 < size c₁ then f₁ ⟨size c₁ - 1, hi⟩
            else H₁ + f₂ ⟨size c₁ - 1 - size c₁, by omega⟩) <
          (if hi : size c₁ < size c₁ then f₁ ⟨size c₁, hi⟩
            else H₁ + f₂ ⟨size c₁ - size c₁, by omega⟩)
        rw [dif_pos (by omega), dif_neg (by omega), hlast₁]
        have hz : (⟨size c₁ - size c₁, by omega⟩ : Fin (size c₂)) = ⟨0, hs2⟩ :=
          Fin.ext (Nat.sub_self _)
        rw [hz]
        exact lt_add_of_pos_right H₁ hf₂_pos
    have hlast_f : f ⟨size (serialCat c₁ c₂) - 1, Nat.sub_lt h12.1 Nat.one_pos⟩ = H₁ + H₂ := by
      change (if hi : size (serialCat c₁ c₂) - 1 < size c₁ then f₁ ⟨size (serialCat c₁ c₂) - 1, hi⟩
        else H₁ + f₂ ⟨size (serialCat c₁ c₂) - 1 - size c₁, by omega⟩) = H₁ + H₂
      rw [dif_neg (by omega)]
      have hidx : (⟨size (serialCat c₁ c₂) - 1 - size c₁, by omega⟩ : Fin (size c₂)) =
          ⟨size c₂ - 1, Nat.sub_lt hs2 Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hlast₂]
    exact hv12.2 ⟨f, hf_cov, hlast_f ▸ isGreatest_last h12.1 hf_cov.1⟩
  · obtain ⟨f, hf, htop⟩ := hv12.1
    have hlast_eq_val := IsGreatest.unique (isGreatest_last h12.1 hf.1) htop
    rw [covers_serialCat_iff hR h1 h2 f] at hf
    obtain ⟨hf₁, hf₂, hgap⟩ := hf
    have hH₁_le : H₁ ≤ f ⟨size c₁ - 1, by rw [serialCat_size]; have := h1.1; omega⟩ :=
      hv1.2 ⟨_, hf₁, isGreatest_last h1.1 hf₁.1⟩
    have hH₁_lt : ∀ j : Fin (size c₂),
        H₁ < f ⟨size c₁ + j.1, by rw [serialCat_size]; omega⟩ := by
      intro j
      calc H₁ ≤ f ⟨size c₁ - 1, by rw [serialCat_size]; have := h1.1; omega⟩ := hH₁_le
        _ < f ⟨size c₁, by rw [serialCat_size]; have := h2.1; omega⟩ := hgap
        _ ≤ f ⟨size c₁ + j.1, by rw [serialCat_size]; omega⟩ :=
            hf₂.1.monotone (show (⟨0, h2.1⟩ : Fin (size c₂)) ≤ j from Nat.zero_le _)
    let g : Fin (size c₂) → O := fun j => f ⟨size c₁ + j.1, by rw [serialCat_size]; omega⟩ - H₁
    have hg_eq : (fun j : Fin (size c₂) => H₁ + g j) =
        fun j => f ⟨size c₁ + j.1, by rw [serialCat_size]; omega⟩ := by
      funext j
      exact Ordinal.add_sub_cancel_of_le (hH₁_lt j).le
    have hg_cov : covers rows 2 c₂ g :=
      (covers_shift_iff hR hH₁_wall h2 g).1 (hg_eq.symm ▸ hf₂)
    have hH₂_le : H₂ ≤ g ⟨size c₂ - 1, Nat.sub_lt h2.1 Nat.one_pos⟩ :=
      hv2.2 ⟨g, hg_cov, isGreatest_last h2.1 hg_cov.1⟩
    have hidx : (⟨size (serialCat c₁ c₂) - 1, Nat.sub_lt h12.1 Nat.one_pos⟩ :
        Fin (size (serialCat c₁ c₂))) =
        ⟨size c₁ + (size c₂ - 1), by rw [serialCat_size]; have := h2.1; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [← hlast_eq_val, hidx]
    have heq := (congrFun hg_eq ⟨size c₂ - 1, Nat.sub_lt h2.1 Nat.one_pos⟩).symm
    rw [heq]
    exact (add_le_add_iff_left H₁).2 hH₂_le

/-- **Exact serial addition of `valueIndex` (κ-index).** -/
theorem serialCat_valueIndex_add {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c₁ c₂ : ℕ} (h1 : pattern 2 c₁) (h2 : pattern 2 c₂) (hnz : NoZeroStart rows h2) :
    valueIndex ⟨canonicalValue 2 (serialCat c₁ c₂), ⟨serialCat c₁ c₂, serialCat_pattern h1 h2, rfl⟩⟩ =
      valueIndex ⟨canonicalValue 2 c₁, ⟨c₁, h1, rfl⟩⟩ +
      valueIndex ⟨canonicalValue 2 c₂, ⟨c₂, h2, rfl⟩⟩ := by
  have heq : (⟨canonicalValue 2 (serialCat c₁ c₂),
      ⟨serialCat c₁ c₂, serialCat_pattern h1 h2, rfl⟩⟩ : canonicalRange 2) =
      addRange ⟨canonicalValue 2 c₁, ⟨c₁, h1, rfl⟩⟩ ⟨canonicalValue 2 c₂, ⟨c₂, h2, rfl⟩⟩ :=
    Subtype.ext (serialCat_canonicalValue_add hR h1 h2 hnz)
  rw [heq]
  exact valueIndex_add _ _

/-- Appending a single isolated point adds `1` to `canonicalValue 2`. -/
theorem serialCat_point_canonicalValue {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c₁ : ℕ} (h1 : pattern 2 c₁) :
    canonicalValue 2 (serialCat c₁ pointCode) = canonicalValue 2 c₁ + 1 := by
  have h12 : pattern 2 (serialCat c₁ pointCode) := serialCat_pattern h1 pointCode_pattern
  have hv1 := codeValue_valueIs hR h1
  have hv12 := codeValue_valueIs hR h12
  rw [codeValue_eq_canonical hR h1] at hv1
  rw [codeValue_eq_canonical hR h12] at hv12
  set H₁ := canonicalValue 2 c₁
  have hsz : size (serialCat c₁ pointCode) = size c₁ + 1 := by
    rw [serialCat_size, pointCode_size]
  have hs1 := h1.1
  apply le_antisymm
  · obtain ⟨f₁, hf₁, htop₁⟩ := hv1.1
    have hlast₁ : f₁ ⟨size c₁ - 1, Nat.sub_lt hs1 Nat.one_pos⟩ = H₁ :=
      IsGreatest.unique (isGreatest_last hs1 hf₁.1) htop₁
    let f : Fin (size (serialCat c₁ pointCode)) → O := fun i =>
      if hi : i.1 < size c₁ then f₁ ⟨i.1, hi⟩ else H₁ + 1
    have hf_cov : covers rows 2 (serialCat c₁ pointCode) f := by
      rw [covers_serialCat_iff hR h1 pointCode_pattern f]
      refine ⟨?_, ⟨fun i j hij => by
        have hval : i.1 < j.1 := hij
        have hi : i.1 < 1 := by simpa [pointCode_size] using i.isLt
        have hj : j.1 < 1 := by simpa [pointCode_size] using j.isLt
        omega, ?_⟩, ?_⟩
      · have hfeq : (fun i : Fin (size c₁) => f ⟨i.1, by rw [serialCat_size]; omega⟩) = f₁ := by
          funext i; exact dif_pos i.isLt
        rw [hfeq]; exact hf₁
      · intro k hk i j _
        have hi : i.1 < 1 := by simpa [pointCode_size] using i.isLt
        have hj : j.1 < 1 := by simpa [pointCode_size] using j.isLt
        have heq : i = j := Fin.ext (by omega)
        subst heq
        rcases Nat.eq_zero_or_pos k with rfl | hkp
        · exact (hR.1 _ _).2 le_rfl
        · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
          · exact (RnKappaIndex.laws hR).refl _
          · exact (hR.2 2 (by decide) le_rfl _ _).2
              ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · change (if hi : size c₁ - 1 < size c₁ then f₁ ⟨size c₁ - 1, hi⟩ else H₁ + 1) <
          (if hi : size c₁ < size c₁ then f₁ ⟨size c₁, hi⟩ else H₁ + 1)
        rw [dif_pos (by omega), dif_neg (by omega), hlast₁]
        exact lt_add_one H₁
    have hlast_f : f ⟨size (serialCat c₁ pointCode) - 1, Nat.sub_lt h12.1 Nat.one_pos⟩ = H₁ + 1 := by
      change (if hi : size (serialCat c₁ pointCode) - 1 < size c₁
        then f₁ ⟨size (serialCat c₁ pointCode) - 1, hi⟩ else H₁ + 1) = H₁ + 1
      rw [dif_neg (by omega)]
    exact hv12.2 ⟨f, hf_cov, hlast_f ▸ isGreatest_last h12.1 hf_cov.1⟩
  · obtain ⟨f, hf, htop⟩ := hv12.1
    have hlast_f : f ⟨size (serialCat c₁ pointCode) - 1, Nat.sub_lt h12.1 Nat.one_pos⟩ =
        canonicalValue 2 (serialCat c₁ pointCode) :=
      IsGreatest.unique (isGreatest_last h12.1 hf.1) htop
    rw [covers_serialCat_iff hR h1 pointCode_pattern f] at hf
    obtain ⟨hf₁, _, hgap⟩ := hf
    have hH₁_le : H₁ ≤ f ⟨size c₁ - 1, by rw [serialCat_size]; have := h1.1; omega⟩ :=
      hv1.2 ⟨_, hf₁, isGreatest_last hs1 hf₁.1⟩
    have hidx : (⟨size (serialCat c₁ pointCode) - 1, Nat.sub_lt h12.1 Nat.one_pos⟩ :
        Fin (size (serialCat c₁ pointCode))) =
        ⟨size c₁, by rw [serialCat_size, pointCode_size]; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [← hlast_f, hidx]
    exact Order.add_one_le_of_lt (hH₁_le.trans_lt hgap)

private theorem omega_lt_ca : (ω : O) < canonicalAnswer 2 := by
  have hω : (ω : O) < ε₀ :=
    (by simp : (ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero).repr = ω) ▸
      RnLowChains.note_repr_lt_epsilon
        (ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero)
  exact RnKappaRecursion.lt_canonicalAnswer_of_le_eps0 hω.le

private theorem nat_lt_ca (n : ℕ) : (n : O) < canonicalAnswer 2 :=
  (Ordinal.natCast_lt_omega0 n).trans omega_lt_ca

private theorem one_lt_ca : (1 : O) < canonicalAnswer 2 := by
  simpa using nat_lt_ca 1

/-- Appending a single isolated point adds `1` to `valueIndex`. -/
theorem serialCat_point_valueIndex {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c₁ : ℕ} (h1 : pattern 2 c₁) :
    valueIndex ⟨canonicalValue 2 (serialCat c₁ pointCode),
        ⟨serialCat c₁ pointCode, serialCat_pattern h1 pointCode_pattern, rfl⟩⟩ =
      valueIndex ⟨canonicalValue 2 c₁, ⟨c₁, h1, rfl⟩⟩ + 1 := by
  have heq : (⟨canonicalValue 2 (serialCat c₁ pointCode),
      ⟨serialCat c₁ pointCode, serialCat_pattern h1 pointCode_pattern, rfl⟩⟩ : canonicalRange 2) =
      addRange ⟨canonicalValue 2 c₁, ⟨c₁, h1, rfl⟩⟩ ⟨1, RnIndexCalibration.one_mem⟩ :=
    Subtype.ext (serialCat_point_canonicalValue hR h1)
  rw [heq, valueIndex_add]
  congr 1
  have h1mem : (1 : O) ∈ canonicalRange 2 := RnIndexCalibration.one_mem
  have : (⟨1, h1mem⟩ : canonicalRange 2) =
      ⟨RnKappaRecursion.lhVal 1, RnKappaRecursion.lhVal_mem one_lt_ca⟩ :=
    Subtype.ext RnKappaRecursion.lhVal_one.symm
  rw [this]
  exact RnKappaRecursion.valueIndex_lhVal one_lt_ca

/-- **`n`-fold serial repetition multiplies `canonicalValue 2` by `n`.** -/
theorem serialRep_canonicalValue {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (hnz : NoZeroStart rows hc) :
    ∀ n : ℕ, 0 < n → canonicalValue 2 (serialRep c n) = canonicalValue 2 c * n
  | 0, hn => absurd hn (by decide)
  | 1, _ => by simp [serialRep]
  | n + 2, _ => by
    have hprev := serialRep_pattern hc (Nat.succ_pos n)
    change canonicalValue 2 (serialCat (serialRep c (n + 1)) c) = _
    rw [serialCat_canonicalValue_add hR hprev hc hnz,
      serialRep_canonicalValue hR hc hnz (n + 1) (Nat.succ_pos n)]
    rw [show ((n + 2 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 by norm_cast, mul_add, mul_one]

/-- **`n`-fold serial repetition multiplies `valueIndex` by `n`.** -/
theorem serialRep_valueIndex {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (hnz : NoZeroStart rows hc) {n : ℕ} (hn : 0 < n) :
    valueIndex ⟨canonicalValue 2 (serialRep c n), ⟨serialRep c n, serialRep_pattern hc hn, rfl⟩⟩ =
      valueIndex ⟨canonicalValue 2 c, ⟨c, hc, rfl⟩⟩ * n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [serialRep]
    | succ m =>
      have hprev := serialRep_pattern hc (Nat.succ_pos m)
      have h := serialCat_valueIndex_add hR hprev hc hnz
      change valueIndex ⟨canonicalValue 2 (serialCat (serialRep c (m + 1)) c), _⟩ = _
      rw [h, ih (Nat.succ_pos m),
        show ((m + 2 : ℕ) : O) = ((m + 1 : ℕ) : O) + 1 by norm_cast, mul_add, mul_one]

/-! ### 4. Verified building blocks (`ω`, `ε₀`) and `compileLinear` -/

theorem omegaPairCode_hasZeroEdge : HasZeroEdge omegaPairCode :=
  ⟨1, by decide, by rw [omegaPairCode_size]; decide,
    (omegaPairCode_rel1 (by decide) (by decide)).2 (by decide)⟩

theorem eps0UnitCode_hasZeroEdge : HasZeroEdge eps0UnitCode :=
  ⟨1, by decide, by rw [eps0UnitCode_size]; decide,
    (RnCompositionalCode.serialCode_first (by decide) (by decide)).2
      (by unfold RnCompositionalCode.first; decide)⟩

/-- Exact value of `omegaPairCode`: `ω + 1`. -/
theorem omegaPairCode_canonicalValue {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    canonicalValue 2 omegaPairCode = ω + 1 := by
  have hv := codeValue_valueIs hR omegaPairCode_pattern
  rw [codeValue_eq_canonical hR omegaPairCode_pattern] at hv
  have hω_lh : RnKappaIndex.IsLh (rows 1) ω (ω + 1) := by
    have hspec := RnKappaRecursion.kappaVal_spec hR omega_lt_ca
    rw [RnKappaRecursion.kappaVal_omega hR, RnKappaRecursion.lhVal_omega] at hspec
    exact hspec.2.1
  apply le_antisymm
  · let f : Fin (size omegaPairCode) → O := fun i => if i.1 = 0 then ω else ω + 1
    have hf : covers rows 2 omegaPairCode f := by
      refine ⟨fun i j hij => ?_, fun k hk i j hij => ?_⟩
      · have hi : i.1 < 2 := by simpa [omegaPairCode_size] using i.isLt
        have hj : j.1 < 2 := by simpa [omegaPairCode_size] using j.isLt
        have h1 : i.1 = 0 := by omega
        have h2 : j.1 = 1 := by omega
        simp [f, h1, h2]
      · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · have hle : i ≤ j := by simpa [rel] using hij
          exact (hR.1 _ _).2 (by
            have hi : i.1 < 2 := by simpa [omegaPairCode_size] using i.isLt
            have hj : j.1 < 2 := by simpa [omegaPairCode_size] using j.isLt
            by_cases h0 : i.1 = 0 <;> by_cases h1 : j.1 = 0 <;> simp [f, h0, h1]
            exact absurd (show i.1 ≤ j.1 from hle) (by omega))
        · have hi : i.1 < 2 := by simpa [omegaPairCode_size] using i.isLt
          have hj : j.1 < 2 := by simpa [omegaPairCode_size] using j.isLt
          rw [omegaPairCode_rel1 hi hj] at hij
          by_cases h0 : i.1 = 0
          · by_cases h1 : j.1 = 0
            · simp [f, h0, h1]; exact (RnKappaIndex.laws hR).refl _
            · simp [f, h0, h1]; exact hω_lh.1
          · have h1 : j.1 = 1 := by omega
            simp [f, h0, h1]; exact (RnKappaIndex.laws hR).refl _
        · have hi : i.1 < 2 := by simpa [omegaPairCode_size] using i.isLt
          have hj : j.1 < 2 := by simpa [omegaPairCode_size] using j.isLt
          rw [omegaPairCode_rel2 hi hj] at hij
          have : i = j := Fin.ext hij
          subst this
          exact (hR.2 2 (by decide) le_rfl _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
    have hlast : f ⟨size omegaPairCode - 1, Nat.sub_lt omegaPairCode_pattern.1 Nat.one_pos⟩ = ω + 1 := by
      simp [f, omegaPairCode_size]
    exact hv.2 ⟨f, hf, hlast ▸ isGreatest_last omegaPairCode_pattern.1 hf.1⟩
  · obtain ⟨f, hf, htop⟩ := hv.1
    have h01 : f ⟨0, by rw [omegaPairCode_size]; decide⟩ <
        f ⟨1, by rw [omegaPairCode_size]; decide⟩ :=
      hf.1 (show (⟨0, _⟩ : Fin (size omegaPairCode)) < ⟨1, _⟩ by decide)
    have hr1 : rows 1 (f ⟨0, by rw [omegaPairCode_size]; decide⟩)
        (f ⟨1, by rw [omegaPairCode_size]; decide⟩) :=
      hf.2 1 (by decide) ⟨0, _⟩ ⟨1, _⟩
        ((omegaPairCode_rel1 (by decide) (by decide)).2 (by decide))
    have hω_le : ω ≤ f ⟨0, by rw [omegaPairCode_size]; decide⟩ := by
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hlt
      have hspec := RnKappaRecursion.kappaVal_spec hR (nat_lt_ca n)
      rw [RnKappaRecursion.kappaVal_nat hR n, RnKappaRecursion.lhVal_nat n] at hspec
      have hle := hspec.2.1.2 (hn ▸ hr1)
      exact h01.not_ge (hn ▸ hle)
    have hlast : f ⟨1, by rw [omegaPairCode_size]; decide⟩ = canonicalValue 2 omegaPairCode := by
      have := IsGreatest.unique (isGreatest_last omegaPairCode_pattern.1 hf.1) htop
      simpa [omegaPairCode_size] using this
    rw [← hlast]
    exact Order.add_one_le_of_lt (hω_le.trans_lt h01)

/-- Exact `valueIndex` of `omegaPairCode`: `ω`. -/
theorem omegaPairCode_valueIndex {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    valueIndex ⟨canonicalValue 2 omegaPairCode,
        ⟨omegaPairCode, omegaPairCode_pattern, rfl⟩⟩ = ω := by
  have heq : (⟨canonicalValue 2 omegaPairCode,
      ⟨omegaPairCode, omegaPairCode_pattern, rfl⟩⟩ : canonicalRange 2) =
      ⟨RnKappaRecursion.lhVal ω, RnKappaRecursion.lhVal_mem omega_lt_ca⟩ := by
    apply Subtype.ext
    change canonicalValue 2 omegaPairCode = RnKappaRecursion.lhVal ω
    rw [omegaPairCode_canonicalValue hR]
    exact RnKappaRecursion.lhVal_omega.symm
  rw [heq]
  exact RnKappaRecursion.valueIndex_lhVal omega_lt_ca

/-- Exact `valueIndex` of `eps0UnitCode`: `ε₀`. -/
theorem eps0UnitCode_valueIndex :
    valueIndex ⟨canonicalValue 2 eps0UnitCode,
        ⟨eps0UnitCode, eps0UnitCode_pattern, rfl⟩⟩ = ε₀ := by
  have heq : (⟨canonicalValue 2 eps0UnitCode,
      ⟨eps0UnitCode, eps0UnitCode_pattern, rfl⟩⟩ : canonicalRange 2) =
      RnIndexCalibration.Pv := by
    apply Subtype.ext
    change RnCompositionalCode.value 1 0 = _
    rw [RnSerialCalibration.value_eq RnWilken313.presents_rows (show 0 < 1 by decide) 0,
      RnIndexCalibration.Bw_eq_mul]
    simp [RnIndexCalibration.Pv]
  rw [heq]
  exact RnIndexCalibration.valueIndex_P

/-- Computable compiler for `ε₀ * a + ω * b + c` (`0 < a + b + c`). -/
def compileLinear (a b c : ℕ) : ℕ :=
  let base :=
    if a = 0 then
      if b = 0 then tailCode c
      else serialRep omegaPairCode b
    else
      if b = 0 then serialRep eps0UnitCode a
      else serialCat (serialRep eps0UnitCode a) (serialRep omegaPairCode b)
  if c = 0 then base
  else if a = 0 ∧ b = 0 then tailCode c
  else serialCat base (tailCode c)

theorem compileLinear_pattern {a b c : ℕ} (hpos : 0 < a + b + c) :
    pattern 2 (compileLinear a b c) := by
  unfold compileLinear
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
  · omega
  · simp [ha, hb, hc]; exact tailCode_pattern (by omega)
  · simp [ha, hb, hc]; exact serialRep_pattern omegaPairCode_pattern (by omega)
  · simp [ha, hb, hc]
    exact serialCat_pattern (serialRep_pattern omegaPairCode_pattern (by omega))
      (tailCode_pattern (by omega))
  · simp [ha, hb, hc]; exact serialRep_pattern eps0UnitCode_pattern (by omega)
  · simp [ha, hb, hc]
    exact serialCat_pattern (serialRep_pattern eps0UnitCode_pattern (by omega))
      (tailCode_pattern (by omega))
  · simp [ha, hb, hc]
    exact serialCat_pattern (serialRep_pattern eps0UnitCode_pattern (by omega))
      (serialRep_pattern omegaPairCode_pattern (by omega))
  · simp [ha, hb, hc]
    exact serialCat_pattern
      (serialCat_pattern (serialRep_pattern eps0UnitCode_pattern (by omega))
        (serialRep_pattern omegaPairCode_pattern (by omega)))
      (tailCode_pattern (by omega))

/-! ### 5. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks
open R1Calculator

private def note0 : NONote := ⟨ONote.zero, by decide⟩
private def note1 : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def note2 : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def noteW : NONote := ⟨ONote.oadd note1.val 1 ONote.zero, by decide⟩
private def noteW1 : NONote := ⟨ONote.oadd note1.val 1 note1.val, by decide⟩
private def noteW2 : NONote := ⟨ONote.oadd note1.val 1 note2.val, by decide⟩
private def noteWSq : NONote := ⟨ONote.oadd note2.val 1 ONote.zero, by decide⟩
private def noteWSq2 : NONote := ⟨ONote.oadd note2.val 1 note2.val, by decide⟩
private def noteWPowW : NONote := ⟨ONote.oadd noteW.val 1 ONote.zero, by decide⟩
private def noteWPowWEnd : NONote := ⟨ONote.oadd noteW.val 1 noteW1.val, by decide⟩

theorem r1_endpoint_0 : endpoint note0.val = note0.val := by decide
theorem r1_endpoint_1 : endpoint note1.val = note1.val := by decide
theorem r1_endpoint_W : endpoint noteW.val = noteW1.val := by decide
theorem r1_interval_W_W1 : intervalCheck noteW noteW1 = true := by decide
theorem r1_interval_W_W2 : intervalCheck noteW noteW2 = false := by decide
theorem r1_endpoint_WSq : endpoint noteWSq.val = noteWSq2.val := by decide
theorem r1_endpoint_WPowW : endpoint noteWPowW.val = noteWPowWEnd.val := by decide

end R1Checks

end LogicUnity.CrossRepo.UnitNotationCompiler

#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.serialCat_pattern
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.covers_serialCat_iff
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.covers_shift_iff
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.serialCat_canonicalValue_add
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.serialCat_valueIndex_add
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.serialCat_point_canonicalValue
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.serialCat_point_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.serialRep_canonicalValue
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.serialRep_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.omegaPairCode_canonicalValue
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.omegaPairCode_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.eps0UnitCode_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompiler.compileLinear_pattern
