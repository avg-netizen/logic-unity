import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnCompositionalCode
import LogicUnity.CrossRepo.RnCodedMinima
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
import LogicUnity.CrossRepo.RnIndexCalibrationEpsilon
import LogicUnity.CrossRepo.RnRootPowerIndex
import LogicUnity.CrossRepo.RnSigmaExactUnconditional
import LogicUnity.CrossRepo.RnNuExact
import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder
import R1Calculator.Correctness

/-!
# Extended Verified Order-Two Code Compiler (`ε₀^k`, `ε₀·ω^n`, `ω`, `1`)

Continuing `ROADMAP.md` queue item `COMPILER` from Phase 1
(`2026-12-17-UnitNotationCompiler.lean`):

1. Self-contained computable `encodeMatrix 2` combinators (`pointCode`, `tailCode`,
   `omegaPairCode`, `serialCat`, `serialRep`, `serialCatList`), exact `pattern 2`,
   covering decomposition (`covers_serialCat_iff`), hard-wall shifting (`covers_shift_iff`),
   and exact `canonicalValue 2` / `valueIndex` additivity under `NoZeroStart` (supplied
   syntactically by `HasZeroEdge`).
2. `serialCat_tail_canonicalValue`, `serialCat_tail_valueIndex`, and `List`-fold
   `serialCatList_canonicalValue_sum` / `serialCatList_valueIndex_sum`.
3. `HasZeroEdge` and exact `valueIndex` for all three generator families:
   - `omegaPairCode` (`valueIndex = ω`)
   - `RnAnFamily.anCode n` (`valueIndex = ε₀ * ω^n`, all `n : ℕ`)
   - `RnSharedRootCode.sharedCode k 0` (`valueIndex = ε₀ ^ k`, all `k ≥ 1`)
4. **Fixed linear compiler** `compileLinearFixed (a b c : ℕ)` (resolving the `a = b = 0`
   off-by-one of Phase 1 by emitting `tailCode (c + 1)` when `a = 0 ∧ b = 0`):
   - `compileLinearFixed_pattern` (for **all** `a, b, c : ℕ`)
   - `compileLinearFixed_valueIndex` (`= ε₀ * a + ω * b + c` for **all** `a, b, c : ℕ`)
   - `compileLinearFixed_strictMono` (exact lexicographic order preservation & reflection)
5. **Extended positive-sum compiler** `compileExt (t : ExtCode)` compiling any finite
   serial combination of `ε₀^k * m` (`k ≥ 1, m ≥ 1`), `(ε₀ * ω^n) * m` (`n : ℕ, m ≥ 1`),
   `ω * b`, and finite tail `c` into a single valid `encodeMatrix 2` natural-number code,
   with unconditional:
   - `compileExt_pattern : pattern 2 (compileExt t)`
   - `compileExt_valueIndex : valueIndex (compileExtVal t) = t.eval`
6. `R1Calculator` `by decide` checks below `ε₀`.

Scope note: this does **not** cover general `powOmega` (`α ↦ ω^α`) or `epsCode` (`α ↦ ε_α`)
on arbitrary `EffectiveSelfIndexedEpsilon.Code` notations below `φ(2,0)`.
-/

namespace LogicUnity.CrossRepo.UnitNotationCompilerEps

open Ordinal OriginalProblems.Patterns Proofs.N61
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall hardWall_zero shift_iff)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws (valueIndex_add addRange)
open LogicUnity.CrossRepo.RnCodedMinima (codeValue_valueIs codeValue_eq_canonical)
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

/-- Computable serial concatenation of a list of codes. -/
def serialCatList : List ℕ → ℕ
  | [] => pointCode
  | [c] => c
  | c :: cs => serialCat c (serialCatList cs)

/-! ### 2. Size, relation, and pattern validity -/

theorem pointCode_size : size pointCode = 1 := size_encodeMatrix _ _ _
theorem tailCode_size (n : ℕ) : size (tailCode n) = n := size_encodeMatrix _ _ _
theorem omegaPairCode_size : size omegaPairCode = 2 := size_encodeMatrix _ _ _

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

theorem pointCode_rel {r i j : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hi : i < 1) (hj : j < 1) :
    rel pointCode r i j ↔ i = j := by
  rw [pointCode, rel_encodeMatrix _ _ _ hr1 hr2 hi hj]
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

theorem serialRep_pattern {c : ℕ} (hc : pattern 2 c) :
    ∀ {n : ℕ}, 0 < n → pattern 2 (serialRep c n)
  | 0, hn => absurd hn (by decide)
  | 1, _ => hc
  | n + 2, _ => serialCat_pattern (serialRep_pattern hc (Nat.succ_pos n)) hc

theorem serialCatList_pattern : ∀ {cs : List ℕ},
    (∀ c ∈ cs, pattern 2 c) → pattern 2 (serialCatList cs)
  | [], _ => pointCode_pattern
  | [c], h => h c (by simp)
  | c :: d :: cs, h =>
    serialCat_pattern (h c (by simp))
      (serialCatList_pattern (fun x hx => h x (by simp [hx])))

/-! ### 3. Covering decomposition, hard-wall shifting, and exact serial addition -/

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
    · exact hf (show (⟨size c₁ - 1, by rw [serialCat_size]; exact Nat.lt_add_right _ (Nat.sub_lt hs1 Nat.one_pos)⟩ : Fin (size (serialCat c₁ c₂))) <
        ⟨size c₁, by rw [serialCat_size]; exact Nat.lt_add_of_pos_right hs2⟩ by change size c₁ - 1 < size c₁; omega)
  · rintro ⟨⟨hf1, hr1⟩, ⟨hf2, hr2⟩, hgap⟩
    have hlast1_lt : size c₁ - 1 < size (serialCat c₁ c₂) := by
      rw [serialCat_size]; exact Nat.lt_add_right _ (Nat.sub_lt hs1 Nat.one_pos)
    have hfirst2_lt : size c₁ < size (serialCat c₁ c₂) := by
      rw [serialCat_size]; exact Nat.lt_add_of_pos_right hs2
    have hf : StrictMono f := by
      intro i j hij
      have hval : i.1 < j.1 := hij
      by_cases hi1 : i.1 < size c₁
      · by_cases hj1 : j.1 < size c₁
        · have hlt : f (emb₁ ⟨i.1, hi1⟩) < f (emb₁ ⟨j.1, hj1⟩) :=
            hf1 (show (⟨i.1, hi1⟩ : Fin (size c₁)) < ⟨j.1, hj1⟩ from hval)
          have ei : emb₁ ⟨i.1, hi1⟩ = i := Fin.ext rfl
          have ej : emb₁ ⟨j.1, hj1⟩ = j := Fin.ext rfl
          rw [ei, ej] at hlt
          exact hlt
        · have hle1 : f i ≤ f ⟨size c₁ - 1, hlast1_lt⟩ := by
            by_cases heq : i.1 = size c₁ - 1
            · exact (congrArg f (Fin.ext heq)).le
            · have hlt' : f (emb₁ ⟨i.1, hi1⟩) < f (emb₁ ⟨size c₁ - 1, Nat.sub_lt hs1 Nat.one_pos⟩) :=
                hf1 (show (⟨i.1, hi1⟩ : Fin (size c₁)) < ⟨size c₁ - 1, Nat.sub_lt hs1 Nat.one_pos⟩ by
                  change i.1 < size c₁ - 1; omega)
              have ei : emb₁ ⟨i.1, hi1⟩ = i := Fin.ext rfl
              have el : emb₁ ⟨size c₁ - 1, Nat.sub_lt hs1 Nat.one_pos⟩ = ⟨size c₁ - 1, hlast1_lt⟩ := Fin.ext rfl
              rw [ei, el] at hlt'
              exact hlt'.le
          have hle2 : f ⟨size c₁, hfirst2_lt⟩ ≤ f j := by
            by_cases heq : j.1 = size c₁
            · exact (congrArg f (Fin.ext heq)).ge
            · have hj_lt : j.1 < size c₁ + size c₂ := serialCat_size c₁ c₂ ▸ j.isLt
              have hj2 : j.1 - size c₁ < size c₂ := by omega
              have hlt' : f (emb₂ ⟨0, hs2⟩) < f (emb₂ ⟨j.1 - size c₁, hj2⟩) :=
                hf2 (show (⟨0, hs2⟩ : Fin (size c₂)) < ⟨j.1 - size c₁, hj2⟩ by
                  change 0 < j.1 - size c₁; omega)
              have e0 : emb₂ ⟨0, hs2⟩ = ⟨size c₁, hfirst2_lt⟩ := Fin.ext (Nat.add_zero (size c₁))
              have ej : emb₂ ⟨j.1 - size c₁, hj2⟩ = j := Fin.ext (by
                show size c₁ + (j.1 - size c₁) = j.1; omega)
              rw [e0, ej] at hlt'
              exact hlt'.le
          exact hle1.trans_lt (hgap.trans_le hle2)
      · have hj1 : size c₁ ≤ j.1 := by omega
        have hi_lt : i.1 < size c₁ + size c₂ := serialCat_size c₁ c₂ ▸ i.isLt
        have hj_lt : j.1 < size c₁ + size c₂ := serialCat_size c₁ c₂ ▸ j.isLt
        have hi2 : i.1 - size c₁ < size c₂ := by omega
        have hj2 : j.1 - size c₁ < size c₂ := by omega
        have hlt : f (emb₂ ⟨i.1 - size c₁, hi2⟩) < f (emb₂ ⟨j.1 - size c₁, hj2⟩) :=
          hf2 (show (⟨i.1 - size c₁, hi2⟩ : Fin (size c₂)) < ⟨j.1 - size c₁, hj2⟩ by
            change i.1 - size c₁ < j.1 - size c₁; omega)
        have ei : emb₂ ⟨i.1 - size c₁, hi2⟩ = i := Fin.ext (by
          show size c₁ + (i.1 - size c₁) = i.1; omega)
        have ej : emb₂ ⟨j.1 - size c₁, hj2⟩ = j := Fin.ext (by
          show size c₁ + (j.1 - size c₁) = j.1; omega)
        rw [ei, ej] at hlt
        exact hlt
    refine ⟨hf, ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have hle : i.1 ≤ j.1 := by rw [rel, if_pos rfl] at hij; exact hij
      exact (hR.1 _ _).2 (hf.monotone hle)
    · have hi' : i.1 < size c₁ + size c₂ := serialCat_size c₁ c₂ ▸ i.isLt
      have hj' : j.1 < size c₁ + size c₂ := serialCat_size c₁ c₂ ▸ j.isLt
      rw [serialCat_rel hkp hk hi' hj'] at hij
      rcases hij with ⟨hi1, hj1, h⟩ | ⟨hi1, hj1, h⟩
      · exact hr1 k hk ⟨i.1, hi1⟩ ⟨j.1, hj1⟩ h
      · have hi2 : i.1 - size c₁ < size c₂ := by omega
        have hj2 : j.1 - size c₁ < size c₂ := by omega
        have h' : rows k (f (emb₂ ⟨i.1 - size c₁, hi2⟩)) (f (emb₂ ⟨j.1 - size c₁, hj2⟩)) :=
          hr2 k hk ⟨i.1 - size c₁, hi2⟩ ⟨j.1 - size c₁, hj2⟩ h
        have ei : emb₂ ⟨i.1 - size c₁, hi2⟩ = i := Fin.ext (by
          show size c₁ + (i.1 - size c₁) = i.1; omega)
        have ej : emb₂ ⟨j.1 - size c₁, hj2⟩ = j := Fin.ext (by
          show size c₁ + (j.1 - size c₁) = j.1; omega)
        rw [ei, ej] at h'
        exact h'

/-- Above a hard wall `H`, shifting by `H + ·` preserves and reflects order-2 covers. -/
theorem covers_shift_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {H : O} (hH : HardWall rows H) {c : ℕ} (g : Fin (size c) → O) :
    covers rows 2 c (fun i => H + g i) ↔ covers rows 2 c g := by
  constructor
  · rintro ⟨hsm, hrel⟩
    have hsm' : StrictMono g := fun i j hij => (add_lt_add_iff_left H).1 (hsm hij)
    refine ⟨hsm', ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have hle : i.1 ≤ j.1 := by simpa [rel] using hij
      exact (hR.1 _ _).2 (hsm'.monotone hle)
    · have hij_le : i ≤ j := by
        by_contra hlt
        push Not at hlt
        have hpos := hrel k hk i j hij
        have hle' : H + g i ≤ H + g j :=
          (hR.2 k hkp hk _ _).1 hpos |>.1
        exact absurd (hsm hlt) (not_lt.2 hle')
      have hg_le : g i ≤ g j := hsm'.monotone hij_le
      have hs := shift_iff hR hH (g j) (g i) hg_le
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact hs.1.1 (hrel 1 (by decide) i j hij)
      · exact hs.2.1 (hrel 2 (by decide) i j hij)
  · rintro ⟨hsm, hrel⟩
    refine ⟨fun i j hij => (add_lt_add_iff_left H).2 (hsm hij), ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have hle : i.1 ≤ j.1 := by simpa [rel] using hij
      exact (hR.1 _ _).2 (add_le_add_right (hsm.monotone hle) H)
    · have hij_le : i ≤ j := by
        by_contra hlt
        push Not at hlt
        have hle' : g i ≤ g j := ((hR.2 k hkp hk _ _).1 (hrel k hk i j hij)).1
        exact absurd (hsm hlt) (not_lt.2 hle')
      have hg_le : g i ≤ g j := hsm.monotone hij_le
      have hs := shift_iff hR hH (g j) (g i) hg_le
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact hs.1.2 (hrel 1 (by decide) i j hij)
      · exact hs.2.2 (hrel 2 (by decide) i j hij)

/-- Every positive cover of `c` starts strictly above `0`. -/
def NoZeroStart (rows : Rows) {c : ℕ} (hc : pattern 2 c) : Prop :=
  ∀ f, covers rows 2 c f → 0 < f ⟨0, hc.1⟩

/-- Syntactic sufficient condition for `NoZeroStart`: point `0` has a proper row-1 edge. -/
def HasZeroEdge (c : ℕ) : Prop :=
  ∃ j, 0 < j ∧ j < size c ∧ rel c 1 0 j

theorem noZeroStart_of_hasZeroEdge {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c) :
    NoZeroStart rows hc := by
  obtain ⟨j, hjpos, hjsz, hjrel⟩ := hz
  intro f hf
  by_contra h0
  have hf0 : f ⟨0, hc.1⟩ = 0 := le_antisymm (not_lt.1 h0) zero_le
  have hlt : 0 < f ⟨j, hjsz⟩ :=
    hf0 ▸ hf.1 (show (⟨0, hc.1⟩ : Fin (size c)) < ⟨j, hjsz⟩ from hjpos)
  have hr1 : rows 1 0 (f ⟨j, hjsz⟩) := hf0 ▸ hf.2 1 (by decide) ⟨0, hc.1⟩ ⟨j, hjsz⟩ hjrel
  exact hardWall_zero hR 0 le_rfl (f ⟨j, hjsz⟩) hlt hr1

private theorem isGreatest_last {n : ℕ} (hn : 0 < n) {f : Fin n → O} (hsm : StrictMono f) :
    IsGreatest (Set.range f) (f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hsm.monotone (show i ≤ ⟨n - 1, _⟩ by change i.1 ≤ n - 1; omega)

/-- **`canonicalValue 2` is strictly additive under `serialCat` when `c₂` satisfies
`NoZeroStart`.** -/
theorem serialCat_canonicalValue_add {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c₁ c₂ : ℕ} (h1 : pattern 2 c₁) (h2 : pattern 2 c₂) (hnz : NoZeroStart rows h2) :
    canonicalValue 2 (serialCat c₁ c₂) = canonicalValue 2 c₁ + canonicalValue 2 c₂ := by
  have hcat := serialCat_pattern h1 h2
  have hv := codeValue_valueIs hR hcat
  rw [codeValue_eq_canonical hR hcat] at hv
  have hv1 := codeValue_valueIs hR h1
  rw [codeValue_eq_canonical hR h1] at hv1
  have hv2 := codeValue_valueIs hR h2
  rw [codeValue_eq_canonical hR h2] at hv2
  set H₁ := canonicalValue 2 c₁
  set H₂ := canonicalValue 2 c₂
  have hH₁ : HardWall rows H₁ := canonical_hardWall hR ⟨H₁, ⟨c₁, h1, rfl⟩⟩
  apply le_antisymm
  · obtain ⟨f₁, hf₁, ht₁⟩ := hv1.1
    obtain ⟨f₂, hf₂, ht₂⟩ := hv2.1
    have hf₁_last : f₁ ⟨size c₁ - 1, Nat.sub_lt h1.1 Nat.one_pos⟩ = H₁ :=
      IsGreatest.unique (isGreatest_last h1.1 hf₁.1) ht₁
    have hf₂_last : f₂ ⟨size c₂ - 1, Nat.sub_lt h2.1 Nat.one_pos⟩ = H₂ :=
      IsGreatest.unique (isGreatest_last h2.1 hf₂.1) ht₂
    let f : Fin (size (serialCat c₁ c₂)) → O := fun i =>
      if h : i.1 < size c₁ then f₁ ⟨i.1, h⟩
      else H₁ + f₂ ⟨i.1 - size c₁, by
        have hi : i.1 < size c₁ + size c₂ := serialCat_size c₁ c₂ ▸ i.isLt
        omega⟩
    have hf : covers rows 2 (serialCat c₁ c₂) f := by
      rw [covers_serialCat_iff hR h1 h2 f]
      refine ⟨?_, ?_, ?_⟩
      · have heq : (fun i : Fin (size c₁) => f ⟨i.1, by rw [serialCat_size]; exact Nat.lt_add_right _ i.isLt⟩) = f₁ := by
          ext i; dsimp only [f]; rw [dif_pos i.isLt]
        rw [heq]; exact hf₁
      · have heq : (fun i : Fin (size c₂) => f ⟨size c₁ + i.1, by rw [serialCat_size]; exact Nat.add_lt_add_left i.isLt _⟩) =
            fun i => H₁ + f₂ i := by
          ext i; dsimp only [f]
          rw [dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _))]
          exact congrArg (fun x => H₁ + f₂ x) (Fin.ext (Nat.add_sub_cancel_left (size c₁) i.1))
        rw [heq]
        exact (covers_shift_iff hR hH₁ f₂).2 hf₂
      · dsimp only [f]
        rw [dif_pos (Nat.sub_lt h1.1 Nat.one_pos),
          dif_neg (lt_irrefl (size c₁))]
        have h0 : f₂ ⟨size c₁ - size c₁, by have := h2.1; omega⟩ = f₂ ⟨0, h2.1⟩ := congrArg f₂ (Fin.ext (Nat.sub_self _))
        rw [h0, hf₁_last]
        exact lt_add_of_pos_right H₁ (hnz f₂ hf₂)
    have hlast : f ⟨size (serialCat c₁ c₂) - 1, Nat.sub_lt hcat.1 Nat.one_pos⟩ = H₁ + H₂ := by
      have hge : ¬ (size (serialCat c₁ c₂) - 1 < size c₁) := by
        rw [serialCat_size]; have := h2.1; omega
      dsimp only [f]
      rw [dif_neg hge]
      have hidx : (⟨size (serialCat c₁ c₂) - 1 - size c₁, by
          have : size (serialCat c₁ c₂) - 1 < size c₁ + size c₂ := serialCat_size c₁ c₂ ▸ Nat.sub_lt hcat.1 Nat.one_pos
          omega⟩ : Fin (size c₂)) =
          ⟨size c₂ - 1, Nat.sub_lt h2.1 Nat.one_pos⟩ :=
        Fin.ext (by change size (serialCat c₁ c₂) - 1 - size c₁ = size c₂ - 1; rw [serialCat_size]; have := h2.1; omega)
      rw [hidx, hf₂_last]
    exact hv.2 ⟨f, hf, hlast ▸ isGreatest_last hcat.1 hf.1⟩
  · obtain ⟨f, hf, htop⟩ := hv.1
    obtain ⟨hf₁, hf₂, hgap⟩ := (covers_serialCat_iff hR h1 h2 f).1 hf
    have hH₁_le : H₁ ≤ f ⟨size c₁ - 1, by rw [serialCat_size]; exact Nat.lt_add_right _ (Nat.sub_lt h1.1 Nat.one_pos)⟩ :=
      hv1.2 ⟨_, hf₁, isGreatest_last h1.1 hf₁.1⟩
    have hH₁_lt : H₁ < f ⟨size c₁, by rw [serialCat_size]; exact Nat.lt_add_of_pos_right h2.1⟩ := hH₁_le.trans_lt hgap
    let g₂ : Fin (size c₂) → O := fun i => f ⟨size c₁ + i.1, by rw [serialCat_size]; exact Nat.add_lt_add_left i.isLt _⟩ - H₁
    have hg₂_add : (fun i => H₁ + g₂ i) =
        fun i => f ⟨size c₁ + i.1, by rw [serialCat_size]; exact Nat.add_lt_add_left i.isLt _⟩ := by
      ext i
      exact Ordinal.add_sub_cancel_of_le (hH₁_lt.le.trans (hf₂.1.monotone (show (⟨0, h2.1⟩ : Fin (size c₂)) ≤ i from Nat.zero_le i.1)))
    have hg₂ : covers rows 2 c₂ g₂ := (covers_shift_iff hR hH₁ g₂).1 (hg₂_add.symm ▸ hf₂)
    have hH₂_le : H₂ ≤ g₂ ⟨size c₂ - 1, Nat.sub_lt h2.1 Nat.one_pos⟩ :=
      hv2.2 ⟨g₂, hg₂, isGreatest_last h2.1 hg₂.1⟩
    have hsum : H₁ + H₂ ≤ f ⟨size (serialCat c₁ c₂) - 1, Nat.sub_lt hcat.1 Nat.one_pos⟩ := by
      have hle_add := add_le_add_right hH₂_le H₁
      have heq : H₁ + g₂ ⟨size c₂ - 1, Nat.sub_lt h2.1 Nat.one_pos⟩ =
          f ⟨size c₁ + (size c₂ - 1), by rw [serialCat_size]; have := h2.1; omega⟩ := by
        have := congr_fun hg₂_add ⟨size c₂ - 1, Nat.sub_lt h2.1 Nat.one_pos⟩
        simpa using this
      rw [heq] at hle_add
      have hidx : (⟨size c₁ + (size c₂ - 1), by rw [serialCat_size]; have := h2.1; omega⟩ : Fin _) =
          ⟨size (serialCat c₁ c₂) - 1, Nat.sub_lt hcat.1 Nat.one_pos⟩ :=
        Fin.ext (by change size c₁ + (size c₂ - 1) = size (serialCat c₁ c₂) - 1; rw [serialCat_size]; have := h2.1; omega)
      rwa [hidx] at hle_add
    exact hsum.trans_eq (IsGreatest.unique (isGreatest_last hcat.1 hf.1) htop)

/-- **`valueIndex` (κ-index) is strictly additive under `serialCat` when `c₂` satisfies
`NoZeroStart`.** -/
theorem serialCat_valueIndex_add {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c₁ c₂ : ℕ} (h1 : pattern 2 c₁) (h2 : pattern 2 c₂) (hnz : NoZeroStart rows h2) :
    valueIndex ⟨canonicalValue 2 (serialCat c₁ c₂),
        ⟨serialCat c₁ c₂, serialCat_pattern h1 h2, rfl⟩⟩ =
      valueIndex ⟨canonicalValue 2 c₁, ⟨c₁, h1, rfl⟩⟩ +
      valueIndex ⟨canonicalValue 2 c₂, ⟨c₂, h2, rfl⟩⟩ := by
  have heq : (⟨canonicalValue 2 (serialCat c₁ c₂),
      ⟨serialCat c₁ c₂, serialCat_pattern h1 h2, rfl⟩⟩ : canonicalRange 2) =
      addRange ⟨canonicalValue 2 c₁, ⟨c₁, h1, rfl⟩⟩
        ⟨canonicalValue 2 c₂, ⟨c₂, h2, rfl⟩⟩ :=
    Subtype.ext (serialCat_canonicalValue_add hR h1 h2 hnz)
  rw [heq, valueIndex_add]

/-- Appending a single isolated point adds `1` to `canonicalValue 2`. -/
theorem serialCat_point_canonicalValue {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c₁ : ℕ} (h1 : pattern 2 c₁) :
    canonicalValue 2 (serialCat c₁ pointCode) = canonicalValue 2 c₁ + 1 := by
  have hcat := serialCat_pattern h1 pointCode_pattern
  have hv := codeValue_valueIs hR hcat
  rw [codeValue_eq_canonical hR hcat] at hv
  have hv1 := codeValue_valueIs hR h1
  rw [codeValue_eq_canonical hR h1] at hv1
  set H₁ := canonicalValue 2 c₁
  apply le_antisymm
  · obtain ⟨f₁, hf₁, ht₁⟩ := hv1.1
    have hf₁_last : f₁ ⟨size c₁ - 1, Nat.sub_lt h1.1 Nat.one_pos⟩ = H₁ :=
      IsGreatest.unique (isGreatest_last h1.1 hf₁.1) ht₁
    let f : Fin (size (serialCat c₁ pointCode)) → O := fun i =>
      if h : i.1 < size c₁ then f₁ ⟨i.1, h⟩ else H₁ + 1
    have hf : covers rows 2 (serialCat c₁ pointCode) f := by
      rw [covers_serialCat_iff hR h1 pointCode_pattern f]
      refine ⟨?_, ?_, ?_⟩
      · convert hf₁ using 1; ext i; simp [f, i.isLt]
      · refine ⟨fun i j hij => ?_, fun k hk i j hij => ?_⟩
        · have hi : i.1 < 1 := by simpa [pointCode_size] using i.isLt
          have hj : j.1 < 1 := by simpa [pointCode_size] using j.isLt
          have : i = j := Fin.ext (by omega)
          exact absurd this hij.ne
        · have hi : i.1 < 1 := by simpa [pointCode_size] using i.isLt
          have hj : j.1 < 1 := by simpa [pointCode_size] using j.isLt
          have : i = j := Fin.ext (by omega)
          subst this
          cases k with
          | zero => exact (hR.1 _ _).2 le_rfl
          | succ k' =>
            have hf_eq : f ⟨size c₁ + i.1, by rw [serialCat_size]; exact Nat.add_lt_add_left i.isLt _⟩ = H₁ + 1 := by
              dsimp only [f]; rw [dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _))]
            dsimp only
            rw [hf_eq]
            rcases (show k' = 0 ∨ k' = 1 by omega) with rfl | rfl
            · exact (RnKappaIndex.laws hR).refl _
            · exact (hR.2 2 (by decide) le_rfl _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · simp only [f, show size c₁ - 1 < size c₁ by have := h1.1; omega, dite_true,
          lt_self_iff_false, dite_false, hf₁_last]
        exact lt_add_one H₁
    have hlast : f ⟨size (serialCat c₁ pointCode) - 1, Nat.sub_lt hcat.1 Nat.one_pos⟩ = H₁ + 1 := by
      have : ¬ (size (serialCat c₁ pointCode) - 1 < size c₁) := by
        rw [serialCat_size, pointCode_size]; omega
      simp [f, this]
    exact hv.2 ⟨f, hf, hlast ▸ isGreatest_last hcat.1 hf.1⟩
  · obtain ⟨f, hf, htop⟩ := hv.1
    obtain ⟨hf₁, _, hgap⟩ := (covers_serialCat_iff hR h1 pointCode_pattern f).1 hf
    have hH₁_le : H₁ ≤ f ⟨size c₁ - 1, by rw [serialCat_size, pointCode_size]; omega⟩ :=
      hv1.2 ⟨_, hf₁, isGreatest_last h1.1 hf₁.1⟩
    have hlast_f : f ⟨size (serialCat c₁ pointCode) - 1, Nat.sub_lt hcat.1 Nat.one_pos⟩ =
        canonicalValue 2 (serialCat c₁ pointCode) :=
      IsGreatest.unique (isGreatest_last hcat.1 hf.1) htop
    have hidx : (⟨size (serialCat c₁ pointCode) - 1, Nat.sub_lt hcat.1 Nat.one_pos⟩ : Fin _) =
        ⟨size c₁, by rw [serialCat_size, pointCode_size]; omega⟩ :=
      Fin.ext (by change size (serialCat c₁ pointCode) - 1 = size c₁; rw [serialCat_size, pointCode_size]; omega)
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
  have : (⟨1, RnIndexCalibration.one_mem⟩ : canonicalRange 2) =
      ⟨RnKappaRecursion.lhVal 1, RnKappaRecursion.lhVal_mem one_lt_ca⟩ :=
    Subtype.ext RnKappaRecursion.lhVal_one.symm
  rw [this]
  exact RnKappaRecursion.valueIndex_lhVal one_lt_ca

/-- `tailCode (n + 1)` has `canonicalValue 2 = n` (isolated points). -/
theorem tailCode_canonicalValue {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∀ n : ℕ, canonicalValue 2 (tailCode (n + 1)) = (n : O)
  | 0 => by
    have hv := codeValue_valueIs hR (tailCode_pattern (Nat.succ_pos 0))
    rw [codeValue_eq_canonical hR (tailCode_pattern (Nat.succ_pos 0))] at hv
    apply le_antisymm _ zero_le
    let f : Fin (size (tailCode 1)) → O := fun _ => 0
    have hf : covers rows 2 (tailCode 1) f := by
      refine ⟨fun i j hij => ?_, fun k hk i j hij => ?_⟩
      · have hi : i.1 < 1 := by simpa [tailCode_size] using i.isLt
        have hj : j.1 < 1 := by simpa [tailCode_size] using j.isLt
        have : i = j := Fin.ext (by omega)
        exact absurd this hij.ne
      · have hi : i.1 < 1 := by simpa [tailCode_size] using i.isLt
        have hj : j.1 < 1 := by simpa [tailCode_size] using j.isLt
        have : i = j := Fin.ext (by omega)
        subst this
        cases k with
        | zero => exact (hR.1 _ _).2 le_rfl
        | succ k' =>
          rcases (show k' = 0 ∨ k' = 1 by omega) with rfl | rfl
          · exact (RnKappaIndex.laws hR).refl _
          · exact (hR.2 2 (by decide) le_rfl _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
    exact hv.2 ⟨f, hf, by simpa [f, tailCode_size] using isGreatest_last (by rw [tailCode_size]; decide) hf.1⟩
  | n + 1 => by
    have ht := tailCode_pattern (Nat.succ_pos (n + 1))
    have hprev := tailCode_pattern (Nat.succ_pos n)
    have hv := codeValue_valueIs hR ht
    rw [codeValue_eq_canonical hR ht] at hv
    have hv_prev := codeValue_valueIs hR hprev
    rw [codeValue_eq_canonical hR hprev] at hv_prev
    have hih := tailCode_canonicalValue hR n
    apply le_antisymm
    · let f : Fin (size (tailCode (n + 2))) → O := fun i => (i.1 : O)
      have hf : covers rows 2 (tailCode (n + 2)) f := by
        refine ⟨fun i j hij => by simpa [f] using (Nat.cast_lt (α := O)).2 hij,
          fun k hk i j hij => ?_⟩
        cases k with
        | zero =>
          exact (hR.1 _ _).2 (by
            have : i.1 ≤ j.1 := by simpa [rel] using hij
            simpa [f] using (Nat.cast_le (α := O)).2 this)
        | succ k' =>
          have hi : i.1 < n + 2 := by simpa [tailCode_size] using i.isLt
          have hj : j.1 < n + 2 := by simpa [tailCode_size] using j.isLt
          rw [tailCode_rel (by omega) hk hi hj] at hij
          have : i = j := Fin.ext hij
          subst this
          rcases (show k' = 0 ∨ k' = 1 by omega) with rfl | rfl
          · exact (RnKappaIndex.laws hR).refl _
          · exact (hR.2 2 (by decide) le_rfl _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      have hlast : f ⟨size (tailCode (n + 2)) - 1, Nat.sub_lt ht.1 Nat.one_pos⟩ = ((n + 1 : ℕ) : O) := by
        simp [f, tailCode_size]
      exact hv.2 ⟨f, hf, hlast ▸ isGreatest_last ht.1 hf.1⟩
    · obtain ⟨f, hf, htop⟩ := hv.1
      have h0 : (0 : O) ≤ f ⟨0, ht.1⟩ := zero_le
      have hstep : ∀ i : ℕ, (hi : i < n + 2) → (i : O) ≤ f ⟨i, by rw [tailCode_size]; exact hi⟩ := by
        intro i hi
        induction i with
        | zero => simp [h0]
        | succ m ih =>
          have hm : m < n + 2 := by omega
          have hlt := hf.1 (show (⟨m, by rw [tailCode_size]; exact hm⟩ : Fin _) <
            ⟨m + 1, by rw [tailCode_size]; exact hi⟩ by change m < m + 1; omega)
          have h1 := (ih hm).trans_lt hlt
          simpa [Nat.cast_succ] using Order.add_one_le_of_lt h1
      have hlast : f ⟨size (tailCode (n + 2)) - 1, Nat.sub_lt ht.1 Nat.one_pos⟩ =
          canonicalValue 2 (tailCode (n + 2)) :=
        IsGreatest.unique (isGreatest_last ht.1 hf.1) htop
      rw [← hlast]
      simpa [tailCode_size] using hstep (n + 1) (by omega)

/-- `tailCode (n + 1)` has `valueIndex = n`. -/
theorem tailCode_valueIndex {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    valueIndex ⟨canonicalValue 2 (tailCode (n + 1)),
        ⟨tailCode (n + 1), tailCode_pattern (Nat.succ_pos n), rfl⟩⟩ = (n : O) := by
  have heq : (⟨canonicalValue 2 (tailCode (n + 1)),
      ⟨tailCode (n + 1), tailCode_pattern (Nat.succ_pos n), rfl⟩⟩ : canonicalRange 2) =
      ⟨RnKappaRecursion.lhVal (n : O), RnKappaRecursion.lhVal_mem (nat_lt_ca n)⟩ := by
    apply Subtype.ext
    change canonicalValue 2 (tailCode (n + 1)) = RnKappaRecursion.lhVal (n : O)
    rw [tailCode_canonicalValue hR n, RnKappaRecursion.lhVal_nat]
  rw [heq]
  exact RnKappaRecursion.valueIndex_lhVal (nat_lt_ca n)

/-- Appending `tailCode n` (`n ≥ 1`) adds `n` to `canonicalValue 2`. -/
theorem serialCat_tail_canonicalValue {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c₁ : ℕ} (h1 : pattern 2 c₁) {n : ℕ} (hn : 0 < n) :
    canonicalValue 2 (serialCat c₁ (tailCode n)) = canonicalValue 2 c₁ + (n : O) := by
  have ht := tailCode_pattern hn
  have hcat := serialCat_pattern h1 ht
  have hv := codeValue_valueIs hR hcat
  rw [codeValue_eq_canonical hR hcat] at hv
  have hv1 := codeValue_valueIs hR h1
  rw [codeValue_eq_canonical hR h1] at hv1
  set H₁ := canonicalValue 2 c₁
  apply le_antisymm
  · obtain ⟨f₁, hf₁, ht₁⟩ := hv1.1
    have hf₁_last : f₁ ⟨size c₁ - 1, Nat.sub_lt h1.1 Nat.one_pos⟩ = H₁ :=
      IsGreatest.unique (isGreatest_last h1.1 hf₁.1) ht₁
    let f : Fin (size (serialCat c₁ (tailCode n))) → O := fun i =>
      if h : i.1 < size c₁ then f₁ ⟨i.1, h⟩
      else H₁ + ((i.1 - size c₁ + 1 : ℕ) : O)
    have hf : covers rows 2 (serialCat c₁ (tailCode n)) f := by
      rw [covers_serialCat_iff hR h1 ht f]
      refine ⟨?_, ?_, ?_⟩
      · have heq : (fun i : Fin (size c₁) => f ⟨i.1, by rw [serialCat_size]; exact Nat.lt_add_right _ i.isLt⟩) = f₁ := by
          ext i; dsimp only [f]; rw [dif_pos i.isLt]
        rw [heq]; exact hf₁
      · refine ⟨fun i j hij => ?_, fun k hk i j hij => ?_⟩
        · dsimp only [f]
          rw [dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _)),
            dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _))]
          rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
          exact (add_lt_add_iff_left H₁).2 (by exact_mod_cast (Nat.add_lt_add_right hij 1))
        · cases k with
          | zero =>
            exact (hR.1 _ _).2 (by
              have hle : i.1 ≤ j.1 := by simpa [rel] using hij
              dsimp only [f]
              rw [dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _)),
                dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _))]
              rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
              exact add_le_add_right (by exact_mod_cast (Nat.add_le_add_right hle 1)) H₁)
          | succ k' =>
            have hi : i.1 < n := by simpa [tailCode_size] using i.isLt
            have hj : j.1 < n := by simpa [tailCode_size] using j.isLt
            rw [tailCode_rel (by omega) hk hi hj] at hij
            have : i = j := Fin.ext hij
            subst this
            rcases (show k' = 0 ∨ k' = 1 by omega) with rfl | rfl
            · exact (RnKappaIndex.laws hR).refl _
            · exact (hR.2 2 (by decide) le_rfl _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · dsimp only [f]
        rw [dif_pos (Nat.sub_lt h1.1 Nat.one_pos),
          dif_neg (lt_irrefl (size c₁)),
          Nat.sub_self, hf₁_last, zero_add, Nat.cast_one]
        exact lt_add_one H₁
    have hlast : f ⟨size (serialCat c₁ (tailCode n)) - 1, Nat.sub_lt hcat.1 Nat.one_pos⟩ =
        H₁ + (n : O) := by
      have hge : ¬ (size (serialCat c₁ (tailCode n)) - 1 < size c₁) := by
        rw [serialCat_size, tailCode_size]; omega
      dsimp only [f]
      rw [dif_neg hge]
      have : size (serialCat c₁ (tailCode n)) - 1 - size c₁ + 1 = n := by
        rw [serialCat_size, tailCode_size]; omega
      rw [this]
    exact hv.2 ⟨f, hf, hlast ▸ isGreatest_last hcat.1 hf.1⟩
  · obtain ⟨f, hf, htop⟩ := hv.1
    obtain ⟨hf₁, hf₂, hgap⟩ := (covers_serialCat_iff hR h1 ht f).1 hf
    have hH₁_le : H₁ ≤ f ⟨size c₁ - 1, by rw [serialCat_size, tailCode_size]; omega⟩ :=
      hv1.2 ⟨_, hf₁, isGreatest_last h1.1 hf₁.1⟩
    have hstep : ∀ i : ℕ, (hi : i < n) →
        H₁ + ((i + 1 : ℕ) : O) ≤ f ⟨size c₁ + i, by rw [serialCat_size, tailCode_size]; omega⟩ := by
      intro i hi
      induction i with
      | zero =>
        simpa [Nat.cast_one] using Order.add_one_le_of_lt (hH₁_le.trans_lt hgap)
      | succ m ih =>
        have hm : m < n := by omega
        have hlt := hf₂.1 (show (⟨m, by rw [tailCode_size]; exact hm⟩ : Fin _) <
          ⟨m + 1, by rw [tailCode_size]; exact hi⟩ by change m < m + 1; omega)
        have h1 := (ih hm).trans_lt hlt
        rw [show ((m + 2 : ℕ) : O) = ((m + 1 : ℕ) : O) + 1 by norm_cast, ← add_assoc]
        exact Order.add_one_le_of_lt h1
    have hlast_f : f ⟨size (serialCat c₁ (tailCode n)) - 1, Nat.sub_lt hcat.1 Nat.one_pos⟩ =
        canonicalValue 2 (serialCat c₁ (tailCode n)) :=
      IsGreatest.unique (isGreatest_last hcat.1 hf.1) htop
    have hidx : (⟨size (serialCat c₁ (tailCode n)) - 1, Nat.sub_lt hcat.1 Nat.one_pos⟩ : Fin _) =
        ⟨size c₁ + (n - 1), by rw [serialCat_size, tailCode_size]; exact Nat.add_lt_add_left (Nat.sub_lt hn Nat.one_pos) _⟩ :=
      Fin.ext (by change size (serialCat c₁ (tailCode n)) - 1 = size c₁ + (n - 1); rw [serialCat_size, tailCode_size]; omega)
    rw [← hlast_f, hidx]
    have := hstep (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at this

/-- Appending `tailCode n` (`n ≥ 1`) adds `n` to `valueIndex`. -/
theorem serialCat_tail_valueIndex {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c₁ : ℕ} (h1 : pattern 2 c₁) {n : ℕ} (hn : 0 < n) :
    valueIndex ⟨canonicalValue 2 (serialCat c₁ (tailCode n)),
        ⟨serialCat c₁ (tailCode n), serialCat_pattern h1 (tailCode_pattern hn), rfl⟩⟩ =
      valueIndex ⟨canonicalValue 2 c₁, ⟨c₁, h1, rfl⟩⟩ + (n : O) := by
  have heq : (⟨canonicalValue 2 (serialCat c₁ (tailCode n)),
      ⟨serialCat c₁ (tailCode n), serialCat_pattern h1 (tailCode_pattern hn), rfl⟩⟩ : canonicalRange 2) =
      addRange ⟨canonicalValue 2 c₁, ⟨c₁, h1, rfl⟩⟩
        ⟨(n : O), RnIndexCalibration.nat_mem RnIndexCalibration.one_mem n⟩ :=
    Subtype.ext (serialCat_tail_canonicalValue hR h1 hn)
  rw [heq, valueIndex_add]
  congr 1
  have : (⟨(n : O), RnIndexCalibration.nat_mem RnIndexCalibration.one_mem n⟩ : canonicalRange 2) =
      ⟨RnKappaRecursion.lhVal (n : O), RnKappaRecursion.lhVal_mem (nat_lt_ca n)⟩ :=
    Subtype.ext (RnKappaRecursion.lhVal_nat n).symm
  rw [this]
  exact RnKappaRecursion.valueIndex_lhVal (nat_lt_ca n)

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

/-- `HasZeroEdge` is preserved on the left of `serialCat`. -/
theorem serialCat_hasZeroEdge {c₁ c₂ : ℕ} (h1 : HasZeroEdge c₁) :
    HasZeroEdge (serialCat c₁ c₂) := by
  obtain ⟨j, hjpos, hjsz, hjrel⟩ := h1
  refine ⟨j, hjpos, by rw [serialCat_size]; omega, ?_⟩
  exact (serialCat_rel (by decide) (by decide) (by omega) (by omega)).2
    (Or.inl ⟨by omega, hjsz, hjrel⟩)

/-- `HasZeroEdge` is preserved by `serialRep` (`n ≥ 1`). -/
theorem serialRep_hasZeroEdge {c : ℕ} (hc : HasZeroEdge c) :
    ∀ {n : ℕ}, 0 < n → HasZeroEdge (serialRep c n)
  | 0, hn => absurd hn (by decide)
  | 1, _ => hc
  | n + 2, _ => serialCat_hasZeroEdge (serialRep_hasZeroEdge hc (Nat.succ_pos n))

/-- `List`-fold exact `valueIndex` sum for `serialCatList` over a nonempty list of valid
codes satisfying `HasZeroEdge`. -/
theorem serialCatList_valueIndex_sum {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∀ (cs : List ℕ) (hne : cs ≠ [])
      (hp : ∀ c ∈ cs, pattern 2 c)
      (hz : ∀ c ∈ cs, HasZeroEdge c),
      valueIndex ⟨canonicalValue 2 (serialCatList cs),
        ⟨serialCatList cs, serialCatList_pattern hp, rfl⟩⟩ =
      (cs.attach.map (fun c =>
        valueIndex ⟨canonicalValue 2 c.1, ⟨c.1, hp c.1 c.2, rfl⟩⟩)).sum
  | [], hne, _, _ => absurd rfl hne
  | [c], _, hp, _ => by
    simp [serialCatList]
  | c :: d :: cs, _, hp, hz => by
    have hpc : pattern 2 c := hp c (by simp)
    have hp_rest : ∀ x ∈ d :: cs, pattern 2 x := fun x hx => hp x (by simp [hx])
    have hz_rest : ∀ x ∈ d :: cs, HasZeroEdge x := fun x hx => hz x (by simp [hx])
    have hz_tail : HasZeroEdge (serialCatList (d :: cs)) := by
      cases cs with
      | nil => exact hz d (by simp)
      | cons e es =>
        have : ∀ (l : List ℕ), l ≠ [] → (∀ x ∈ l, HasZeroEdge x) →
            HasZeroEdge (serialCatList l) := by
          intro l
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons x xs ih =>
            intro _ hzl
            cases xs with
            | nil => exact hzl x (by simp)
            | cons y ys =>
              exact serialCat_hasZeroEdge (hzl x (by simp))
        exact this (d :: e :: es) (by simp) hz_rest
    have hnz_tail := noZeroStart_of_hasZeroEdge hR (serialCatList_pattern hp_rest) hz_tail
    have hadd := serialCat_valueIndex_add hR hpc (serialCatList_pattern hp_rest) hnz_tail
    have hih := serialCatList_valueIndex_sum hR (d :: cs) (by simp) hp_rest hz_rest
    change valueIndex ⟨canonicalValue 2 (serialCat c (serialCatList (d :: cs))), _⟩ = _
    rw [hadd, hih]
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
    congr 1

/-! ### 4. Verified generator families (`ω`, `ε₀·ω^n`, `ε₀^k`) -/

theorem omegaPairCode_hasZeroEdge : HasZeroEdge omegaPairCode :=
  ⟨1, by decide, by rw [omegaPairCode_size]; decide,
    (omegaPairCode_rel1 (by decide) (by decide)).2 (by decide)⟩

theorem anCode_hasZeroEdge (n : ℕ) : HasZeroEdge (RnAnFamily.anCode n) :=
  ⟨1, by decide, by rw [RnAnFamily.anCode_size]; omega,
    (RnAnFamily.anCode_first (by omega) (by omega)).2 (by unfold RnAnFamily.first; omega)⟩

theorem sharedCode_hasZeroEdge {k : ℕ} (hk : 0 < k) (n : ℕ) :
    HasZeroEdge (RnSharedRootCode.sharedCode k n) :=
  ⟨1, by decide, by rw [RnSharedRootCode.sharedCode_size]; omega,
    (RnSharedRootCode.sharedCode_first (by omega) (by omega)).2
      (by unfold RnSharedRootCode.first; omega)⟩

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

/-- Exact `valueIndex` of `RnAnFamily.anCode n`: `ε₀ * ω^n`. -/
theorem anCode_valueIndex (n : ℕ) :
    valueIndex ⟨canonicalValue 2 (RnAnFamily.anCode n),
        ⟨RnAnFamily.anCode n, RnAnFamily.anCode_pattern n, rfl⟩⟩ = ε₀ * ω ^ n := by
  have heq : (⟨canonicalValue 2 (RnAnFamily.anCode n),
      ⟨RnAnFamily.anCode n, RnAnFamily.anCode_pattern n, rfl⟩⟩ : canonicalRange 2) =
      RnIndexCalibration.An n := by
    apply Subtype.ext
    exact (RnIndexCalibration.an_eq n).symm
  rw [heq]
  exact RnIndexCalibration.valueIndex_An n

/-- Exact `valueIndex` of `RnSharedRootCode.sharedCode k 0` (`k ≥ 1`): `ε₀ ^ k`. -/
theorem sharedCode_valueIndex {k : ℕ} (hk : 0 < k) :
    valueIndex ⟨canonicalValue 2 (RnSharedRootCode.sharedCode k 0),
        ⟨RnSharedRootCode.sharedCode k 0, RnSharedRootCode.sharedCode_pattern k 0, rfl⟩⟩ =
      (ε₀ : O) ^ (k : O) := by
  have heq : (⟨canonicalValue 2 (RnSharedRootCode.sharedCode k 0),
      ⟨RnSharedRootCode.sharedCode k 0, RnSharedRootCode.sharedCode_pattern k 0, rfl⟩⟩ : canonicalRange 2) =
      RnIndexCalibration.Wv k 0 := rfl
  rw [heq, RnRootPower.index_W hk 0, Nat.cast_zero, add_zero]

/-! ### 5. Fixed linear compiler `compileLinearFixed` (`ε₀·a + ω·b + c`) -/


/-! ### 5. Epsilon-layer atoms (`ε_(ω^n)` and `ε_(ω^ω)`) -/

theorem siblingCode_hasZeroEdge (n : ℕ) : HasZeroEdge (RnLimitRowCode.siblingCode n) := by
  refine ⟨1, by decide, by rw [RnLimitRowCode.siblingCode_size]; omega, ?_⟩
  rw [RnLimitRowCode.siblingCode_first (by omega) (by omega)]
  exact ⟨by decide, Or.inr (by decide)⟩

/-- **Unconditional exact `valueIndex` of `RnLimitRowCode.siblingCode n` (`n ≥ 1`):**
`ι(B(n)) = ε_ (ω ^ n)`. -/
theorem siblingCode_valueIndex {n : ℕ} (hn : 1 ≤ n) :
    valueIndex ⟨canonicalValue 2 (RnLimitRowCode.siblingCode n),
      ⟨RnLimitRowCode.siblingCode n, RnLimitRowCode.siblingCode_pattern n, rfl⟩⟩ =
      ε_ (ω ^ (n : O)) := by
  have hR := RnWilken313.presents_rows
  have hv := RnLimitRowCode.value_spec hR n
  have hc := codeValue_valueIs hR (RnLimitRowCode.siblingCode_pattern n)
  rw [codeValue_eq_canonical hR (RnLimitRowCode.siblingCode_pattern n)] at hc
  have heq : canonicalValue 2 (RnLimitRowCode.siblingCode n) = RnLimitRowCode.value n :=
    hc.unique hv
  have hsub : (⟨canonicalValue 2 (RnLimitRowCode.siblingCode n),
      ⟨RnLimitRowCode.siblingCode n, RnLimitRowCode.siblingCode_pattern n, rfl⟩⟩ : canonicalRange 2) =
      RnCanonicalValueLimit.B n :=
    Subtype.ext heq
  rw [hsub]
  exact (RnSigmaExactUnconditional.exact_B_index hR n hn).1

theorem sOmegaCode_hasZeroEdge : HasZeroEdge RnSigmaOmegaBound.sOmegaCode := by
  refine ⟨1, by decide, by rw [RnSigmaOmegaBound.sOmegaCode_size]; decide, ?_⟩
  rw [RnSigmaOmegaBound.sOmegaCode_first (by decide) (by decide)]
  exact Or.inr (Or.inl rfl)

/-- **Unconditional exact `valueIndex` of `RnSigmaOmegaBound.sOmegaCode`:**
`ι(ν) = ε_ (ω ^ ω)`. -/
theorem sOmegaCode_valueIndex :
    valueIndex ⟨canonicalValue 2 RnSigmaOmegaBound.sOmegaCode,
      ⟨RnSigmaOmegaBound.sOmegaCode, RnSigmaOmegaBound.sOmegaCode_pattern, rfl⟩⟩ = ε_ (ω ^ ω) := by
  have hR := RnWilken313.presents_rows
  have hnext := RnNu.next hR
  have hν_mem : RnSigmaOmegaBound.sOmegaValue ∈ canonicalRange 2 :=
    ⟨RnSigmaOmegaBound.sOmegaCode, RnSigmaOmegaBound.sOmegaCode_pattern, rfl⟩
  have hν : IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val}
      ⟨RnSigmaOmegaBound.sOmegaValue, hν_mem⟩ :=
    ⟨hnext.2.1.1.2, fun w hw => hnext.2.1.2 ⟨w.2, hw⟩⟩
  exact (RnSigmaExactUnconditional.exact_nu_index hR ⟨RnSigmaOmegaBound.sOmegaValue, hν_mem⟩ hν).1

/-! ### 6. Unified epsilon-layer sum compiler (`EpsAtom`, `EpsSumCode`) -/

inductive EpsAtom : Type
  | omega
  | epsMulOmegaPow (n : ℕ)
  | epsPow (k : ℕ)
  | epsOmegaPow (n : ℕ)
  | epsOmegaPowOmega
  deriving DecidableEq, Repr

def EpsAtom.Valid : EpsAtom → Prop
  | .omega => True
  | .epsMulOmegaPow _ => True
  | .epsPow k => 1 ≤ k
  | .epsOmegaPow n => 1 ≤ n
  | .epsOmegaPowOmega => True

def EpsAtom.compile : EpsAtom → ℕ
  | .omega => omegaPairCode
  | .epsMulOmegaPow n => RnAnFamily.anCode n
  | .epsPow k => RnSharedRootCode.sharedCode k 0
  | .epsOmegaPow n => RnLimitRowCode.siblingCode n
  | .epsOmegaPowOmega => RnSigmaOmegaBound.sOmegaCode

noncomputable def EpsAtom.eval : EpsAtom → O
  | .omega => ω
  | .epsMulOmegaPow n => ε₀ * ω ^ (n : O)
  | .epsPow k => ε₀ ^ (k : O)
  | .epsOmegaPow n => ε_ (ω ^ (n : O))
  | .epsOmegaPowOmega => ε_ (ω ^ ω)

theorem EpsAtom.compile_pattern {a : EpsAtom} (ha : a.Valid) : pattern 2 a.compile := by
  cases a with
  | omega => exact omegaPairCode_pattern
  | epsMulOmegaPow n => exact RnAnFamily.anCode_pattern n
  | epsPow k => exact RnSharedRootCode.sharedCode_pattern k 0
  | epsOmegaPow n => exact RnLimitRowCode.siblingCode_pattern n
  | epsOmegaPowOmega => exact RnSigmaOmegaBound.sOmegaCode_pattern

theorem EpsAtom.compile_hasZeroEdge {a : EpsAtom} (ha : a.Valid) : HasZeroEdge a.compile := by
  cases a with
  | omega => exact omegaPairCode_hasZeroEdge
  | epsMulOmegaPow n => exact anCode_hasZeroEdge n
  | epsPow k => exact sharedCode_hasZeroEdge ha 0
  | epsOmegaPow n => exact siblingCode_hasZeroEdge n
  | epsOmegaPowOmega => exact sOmegaCode_hasZeroEdge

theorem EpsAtom.compile_valueIndex {a : EpsAtom} (ha : a.Valid) :
    valueIndex ⟨canonicalValue 2 a.compile, ⟨a.compile, a.compile_pattern ha, rfl⟩⟩ = a.eval := by
  cases a with
  | omega => exact omegaPairCode_valueIndex RnWilken313.presents_rows
  | epsMulOmegaPow n => simpa [EpsAtom.compile, EpsAtom.eval] using anCode_valueIndex n
  | epsPow k => exact sharedCode_valueIndex ha
  | epsOmegaPow n => exact siblingCode_valueIndex ha
  | epsOmegaPowOmega => exact sOmegaCode_valueIndex

structure EpsSumCode where
  atoms : List EpsAtom
  tail : ℕ
  deriving DecidableEq, Repr

def EpsSumCode.Valid (t : EpsSumCode) : Prop :=
  ∀ a ∈ t.atoms, a.Valid

def EpsSumCode.compile (t : EpsSumCode) : ℕ :=
  match t.atoms, t.tail with
  | [], c => tailCode (c + 1)
  | as, 0 => serialCatList (as.map EpsAtom.compile)
  | as, c + 1 => serialCat (serialCatList (as.map EpsAtom.compile)) (tailCode (c + 1))

noncomputable def EpsSumCode.evalAtoms : List EpsAtom → O
  | [] => 0
  | [a] => a.eval
  | a :: as => a.eval + evalAtoms as

noncomputable def EpsSumCode.eval (t : EpsSumCode) : O :=
  match t.atoms with
  | [] => (t.tail : O)
  | as => evalAtoms as + (t.tail : O)

theorem compileAtoms_pattern :
    ∀ {as : List EpsAtom}, (∀ a ∈ as, a.Valid) →
      pattern 2 (serialCatList (as.map EpsAtom.compile))
  | [], _ => pointCode_pattern
  | [a], h => a.compile_pattern (h a (by simp))
  | a :: a' :: as, h =>
    serialCat_pattern (a.compile_pattern (h a (by simp)))
      (compileAtoms_pattern (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem compileAtoms_hasZeroEdge :
    ∀ {as : List EpsAtom}, as ≠ [] → (∀ a ∈ as, a.Valid) →
      HasZeroEdge (serialCatList (as.map EpsAtom.compile))
  | [], hne, _ => absurd rfl hne
  | [a], _, h => a.compile_hasZeroEdge (h a (by simp))
  | a :: _ :: _, _, h => serialCat_hasZeroEdge (a.compile_hasZeroEdge (h a (by simp)))

theorem compileAtoms_valueIndex :
    ∀ {as : List EpsAtom} (hne : as ≠ []) (h : ∀ a ∈ as, a.Valid),
      valueIndex ⟨canonicalValue 2 (serialCatList (as.map EpsAtom.compile)),
        ⟨serialCatList (as.map EpsAtom.compile), compileAtoms_pattern h, rfl⟩⟩ =
      EpsSumCode.evalAtoms as
  | [], hne, _ => absurd rfl hne
  | [a], _, h => by
    simpa [serialCatList, EpsSumCode.evalAtoms] using a.compile_valueIndex (h a (by simp))
  | a :: a' :: as, _, h => by
    have ha : a.Valid := h a (by simp)
    have hrest : ∀ x ∈ a' :: as, x.Valid := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hpat1 := a.compile_pattern ha
    have hpat2 := compileAtoms_pattern hrest
    have hnz2 := noZeroStart_of_hasZeroEdge RnWilken313.presents_rows hpat2
      (compileAtoms_hasZeroEdge (by simp) hrest)
    have hadd := serialCat_valueIndex_add RnWilken313.presents_rows hpat1 hpat2 hnz2
    have hih := compileAtoms_valueIndex (by simp) hrest
    change valueIndex ⟨canonicalValue 2 (serialCat a.compile (serialCatList ((a' :: as).map EpsAtom.compile))),
      _⟩ = a.eval + EpsSumCode.evalAtoms (a' :: as)
    rw [hadd, a.compile_valueIndex ha, hih]

theorem EpsSumCode.compile_pattern {t : EpsSumCode} (ht : t.Valid) :
    pattern 2 t.compile := by
  cases ha : t.atoms with
  | nil =>
    simp only [EpsSumCode.compile, ha]
    exact tailCode_pattern (Nat.succ_pos _)
  | cons a as =>
    have hv : ∀ x ∈ a :: as, x.Valid := fun x hx => ht x (ha ▸ hx)
    cases hc : t.tail with
    | zero =>
      simp only [EpsSumCode.compile, ha, hc]
      exact compileAtoms_pattern hv
    | succ c =>
      simp only [EpsSumCode.compile, ha, hc]
      exact serialCat_pattern (compileAtoms_pattern hv) (tailCode_pattern (Nat.succ_pos c))

/-- **Main exactness theorem for `EpsSumCode.compile`:**
for every valid finite sum `t` of `ε_(ω^ω)`, `ε_(ω^n)` (`n ≥ 1`), `ε₀^k` (`k ≥ 1`),
`ε₀·ω^n` (`n ≥ 0`), `ω`, and finite tail `c`, `valueIndex (canonicalValue 2 t.compile) = t.eval`. -/
theorem EpsSumCode.compile_valueIndex {t : EpsSumCode} (ht : t.Valid) :
    valueIndex ⟨canonicalValue 2 t.compile, ⟨t.compile, t.compile_pattern ht, rfl⟩⟩ = t.eval := by
  cases ha : t.atoms with
  | nil =>
    simp only [EpsSumCode.compile, EpsSumCode.eval, ha]
    exact tailCode_valueIndex RnWilken313.presents_rows t.tail
  | cons a as =>
    have hv : ∀ x ∈ a :: as, x.Valid := fun x hx => ht x (ha ▸ hx)
    cases hc : t.tail with
    | zero =>
      simp only [EpsSumCode.compile, EpsSumCode.eval, ha, hc, Nat.cast_zero, add_zero]
      exact compileAtoms_valueIndex (by simp) hv
    | succ c =>
      have hpat := compileAtoms_pattern hv
      have htail := serialCat_tail_valueIndex RnWilken313.presents_rows hpat (Nat.succ_pos c)
      have hidx := compileAtoms_valueIndex (by simp) hv
      simp only [EpsSumCode.compile, EpsSumCode.eval, ha, hc]
      exact htail.trans (congrArg (· + ((c + 1 : ℕ) : O)) hidx)

/-- Serial concatenation of two valid `EpsSumCode` values sums their `valueIndex`
whenever the right-hand operand has at least one atom. -/
theorem EpsSumCode.compile_serialCat_valueIndex {t₁ t₂ : EpsSumCode}
    (h1 : t₁.Valid) (h2 : t₂.Valid) (hne2 : t₂.atoms ≠ []) :
    valueIndex ⟨canonicalValue 2 (serialCat t₁.compile t₂.compile),
      ⟨serialCat t₁.compile t₂.compile,
        serialCat_pattern (t₁.compile_pattern h1) (t₂.compile_pattern h2), rfl⟩⟩ =
      t₁.eval + t₂.eval := by
  have hz2 : HasZeroEdge t₂.compile := by
    cases ha : t₂.atoms with
    | nil => exact absurd ha hne2
    | cons a as =>
      have hv : ∀ x ∈ a :: as, x.Valid := fun x hx => h2 x (ha ▸ hx)
      have hzl := compileAtoms_hasZeroEdge (by simp) hv
      cases hc : t₂.tail with
      | zero => simpa only [EpsSumCode.compile, ha, hc] using hzl
      | succ c =>
        simp only [EpsSumCode.compile, ha, hc]
        exact serialCat_hasZeroEdge hzl
  have hnz2 := noZeroStart_of_hasZeroEdge RnWilken313.presents_rows (t₂.compile_pattern h2) hz2
  rw [serialCat_valueIndex_add RnWilken313.presents_rows (t₁.compile_pattern h1) (t₂.compile_pattern h2) hnz2,
    t₁.compile_valueIndex h1, t₂.compile_valueIndex h2]

/-! ### 7. Verified bridge into `EffectiveSelfIndexedEpsilon.Code` -/

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder

private theorem add_absorb_opow {a e b : O} (ha : a < ω ^ e) (hb : ω ^ e ≤ b) :
    a + b = b := by
  have h1 : a + ω ^ e = ω ^ e := by
    apply _root_.le_antisymm _ le_add_self
    have hsub : a + (ω ^ e - a) = ω ^ e := Ordinal.add_sub_cancel_of_le ha.le
    have hge : ω ^ e ≤ ω ^ e - a := by
      by_contra hlt
      push Not at hlt
      have hbad : a + (ω ^ e - a) < ω ^ e :=
        Ordinal.isPrincipal_add_omega0_opow e ha hlt
      rw [hsub] at hbad
      exact lt_irrefl _ hbad
    calc a + ω ^ e ≤ a + (ω ^ e - a) := add_le_add_right hge a
      _ = ω ^ e := hsub
  calc a + b = a + (ω ^ e + (b - ω ^ e)) := by rw [Ordinal.add_sub_cancel_of_le hb]
    _ = (a + ω ^ e) + (b - ω ^ e) := by rw [add_assoc]
    _ = ω ^ e + (b - ω ^ e) := by rw [h1]
    _ = b := Ordinal.add_sub_cancel_of_le hb

private theorem opow_mul_nat_add_eq_of_lt {e : O} {n₁ n₂ : ℕ} {r₁ r₂ : O}
    (hr₁ : r₁ < ω ^ e) (hn₂ : 0 < n₂) :
    (ω ^ e * (n₁ : O) + r₁) + (ω ^ e * (n₂ : O) + r₂) =
      ω ^ e * ((n₁ + n₂ : ℕ) : O) + r₂ := by
  have hpos : ω ^ e ≤ ω ^ e * (n₂ : O) := by
    calc ω ^ e = ω ^ e * 1 := (mul_one _).symm
      _ ≤ ω ^ e * (n₂ : O) := mul_le_mul_right (by exact_mod_cast hn₂) _
  have habsorb : r₁ + ω ^ e * (n₂ : O) = ω ^ e * (n₂ : O) :=
    add_absorb_opow hr₁ hpos
  rw [add_assoc, ← add_assoc r₁, habsorb, ← add_assoc, ← mul_add, ← Nat.cast_add]

theorem eval_plus_eq {x y : EffectiveSelfIndexedEpsilon.Code} (hx : x.Good) (hy : y.Good) :
    EffectiveSelfIndexedEpsilon.eval (plus x y) =
      EffectiveSelfIndexedEpsilon.eval x + EffectiveSelfIndexedEpsilon.eval y := by
  by_cases hx0 : x = .zero
  · subst hx0; simp [plus_zero_left, EffectiveSelfIndexedEpsilon.eval]
  by_cases hy0 : y = .zero
  · subst hy0; simp [plus_zero_right, EffectiveSelfIndexedEpsilon.eval]
  have hvx : valid x = true := (valid_iff x).2 hx
  have hvy : valid y = true := (valid_iff y).2 hy
  rw [plus_unfold hx0 hy0]
  have hhead_x := head_valid hvx
  have hhead_y := head_valid hvy
  have htail_x := tail_valid hvx
  have htail_y := tail_valid hvy
  have eval_decomp : ∀ z : EffectiveSelfIndexedEpsilon.Code, z.Good → z ≠ .zero →
      EffectiveSelfIndexedEpsilon.eval z =
        ω ^ EffectiveSelfIndexedEpsilon.eval z.head * (z.coeff : O) +
          EffectiveSelfIndexedEpsilon.eval z.tail := by
    intro z _ hz0
    cases z with
    | zero => exact absurd rfl hz0
    | eps i => simp [EffectiveSelfIndexedEpsilon.eval, Code.head, Code.coeff, Code.tail, omega0_opow_epsilon]
    | node e n r => rfl
  have head_good_x : x.head.Good := (valid_iff _).1 hhead_x
  have head_good_y : y.head.Good := (valid_iff _).1 hhead_y
  have tail_good_x : x.tail.Good := (valid_iff _).1 htail_x
  have tail_good_y : y.tail.Good := (valid_iff _).1 htail_y
  have htail_lt_x : EffectiveSelfIndexedEpsilon.eval x.tail < ω ^ EffectiveSelfIndexedEpsilon.eval x.head := by
    have hlt := tail_lt_power_head hvx hx0
    have := (semantic_lt_and_eq x.tail (power x.head) tail_good_x (power_spec head_good_x).1).1.1 hlt
    rwa [(power_spec head_good_x).2] at this
  have hnode_eval : ∀ (e r : EffectiveSelfIndexedEpsilon.Code) (n : ℕ),
      EffectiveSelfIndexedEpsilon.eval (makeNode e n r) =
        ω ^ EffectiveSelfIndexedEpsilon.eval e * (n : O) + EffectiveSelfIndexedEpsilon.eval r := by
    intro e r n
    unfold makeNode
    cases e with
    | zero => simp [EffectiveSelfIndexedEpsilon.eval, Code.isAtom]
    | node _ _ _ => simp [EffectiveSelfIndexedEpsilon.eval, Code.isAtom]
    | eps i =>
      by_cases h : n = 1 ∧ r = .zero
      · rcases h with ⟨rfl, rfl⟩
        simp [EffectiveSelfIndexedEpsilon.eval, Code.isAtom, omega0_opow_epsilon]
      · simp [EffectiveSelfIndexedEpsilon.eval, Code.isAtom, h]
  by_cases hlt : less x.head y.head = true
  · rw [if_pos hlt]
    have hlt_eval := (semantic_lt_and_eq x.head y.head head_good_x head_good_y).1.1 hlt
    rw [eval_decomp x hx hx0, eval_decomp y hy hy0]
    have hye : ω ^ EffectiveSelfIndexedEpsilon.eval y.head ≤
        ω ^ EffectiveSelfIndexedEpsilon.eval y.head * (y.coeff : O) +
          EffectiveSelfIndexedEpsilon.eval y.tail := by
      have hc : 0 < y.coeff := coeff_pos hvy
      calc ω ^ EffectiveSelfIndexedEpsilon.eval y.head
          = ω ^ EffectiveSelfIndexedEpsilon.eval y.head * 1 := (mul_one _).symm
        _ ≤ ω ^ EffectiveSelfIndexedEpsilon.eval y.head * (y.coeff : O) :=
            mul_le_mul_right (by exact_mod_cast hc) _
        _ ≤ _ := le_self_add
    have h1 : ω ^ EffectiveSelfIndexedEpsilon.eval x.head * (x.coeff : O) +
        EffectiveSelfIndexedEpsilon.eval x.tail < ω ^ EffectiveSelfIndexedEpsilon.eval y.head := by
      have hlt_succ : (x.coeff : O) + 1 < ω := by
        rw [← Nat.cast_succ]; exact Ordinal.natCast_lt_omega0 (x.coeff + 1)
      calc ω ^ EffectiveSelfIndexedEpsilon.eval x.head * (x.coeff : O) +
            EffectiveSelfIndexedEpsilon.eval x.tail
          < ω ^ EffectiveSelfIndexedEpsilon.eval x.head * (x.coeff : O) +
              ω ^ EffectiveSelfIndexedEpsilon.eval x.head := (add_lt_add_iff_left _).2 htail_lt_x
        _ = ω ^ EffectiveSelfIndexedEpsilon.eval x.head * ((x.coeff : O) + 1) := by rw [mul_add_one]
        _ < ω ^ EffectiveSelfIndexedEpsilon.eval x.head * ω :=
            (mul_lt_mul_iff_of_pos_left (Ordinal.opow_pos _ Ordinal.omega0_pos)).2 hlt_succ
        _ = ω ^ (EffectiveSelfIndexedEpsilon.eval x.head + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one]
        _ ≤ ω ^ EffectiveSelfIndexedEpsilon.eval y.head :=
            (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (Order.add_one_le_of_lt hlt_eval)
    exact (add_absorb_opow h1 hye).symm
  · rw [if_neg hlt]
    by_cases heq : x.head = y.head
    · rw [if_pos heq, hnode_eval]
      rw [eval_decomp x hx hx0, eval_decomp y hy hy0, heq]
      rw [heq] at htail_lt_x
      exact (opow_mul_nat_add_eq_of_lt htail_lt_x (coeff_pos hvy)).symm
    · rw [if_neg heq, hnode_eval]
      have hsz : sizeOf x.tail + sizeOf y < sizeOf x + sizeOf y := by
        cases x with
        | zero => exact absurd rfl hx0
        | eps i =>
          simp only [Code.tail, Nat.add_lt_add_iff_right]
          cases i <;> simp
        | node e n r => simp [Code.tail]
      rw [eval_plus_eq tail_good_x hy, eval_decomp x hx hx0, add_assoc]
termination_by sizeOf x + sizeOf y

/-- Computable natural-number code in `EffectiveSelfIndexedEpsilon.Code`. -/
def natToECode : ℕ → EffectiveSelfIndexedEpsilon.Code
  | 0 => .zero
  | n + 1 => .node .zero (n + 1) .zero

theorem natToECode_good (n : ℕ) : (natToECode n).Good := by
  cases n with
  | zero => trivial
  | succ n =>
    refine ⟨trivial, trivial, Nat.succ_pos n, ?_, ?_⟩
    · simp [EffectiveSelfIndexedEpsilon.eval]
    · simp [Code.IsAtom]

theorem natToECode_eval (n : ℕ) : EffectiveSelfIndexedEpsilon.eval (natToECode n) = (n : O) := by
  cases n with
  | zero => simp [natToECode, EffectiveSelfIndexedEpsilon.eval]
  | succ n => simp [natToECode, EffectiveSelfIndexedEpsilon.eval]

/-- Computable `ω ^ n` code in `EffectiveSelfIndexedEpsilon.Code`. -/
def omegaPowNatCode (n : ℕ) : EffectiveSelfIndexedEpsilon.Code :=
  power (natToECode n)

theorem omegaPowNatCode_good (n : ℕ) : (omegaPowNatCode n).Good :=
  (power_spec (natToECode_good n)).1

theorem omegaPowNatCode_eval (n : ℕ) :
    EffectiveSelfIndexedEpsilon.eval (omegaPowNatCode n) = ω ^ (n : O) := by
  rw [omegaPowNatCode, (power_spec (natToECode_good n)).2, natToECode_eval]

/-- Computable embedding of `EpsAtom` into `EffectiveSelfIndexedEpsilon.Code`. -/
def EpsAtom.toSelfIndexed : EpsAtom → EffectiveSelfIndexedEpsilon.Code
  | .omega => power oneCode
  | .epsMulOmegaPow n =>
    match n with
    | 0 => .eps .zero
    | n + 1 => power (plus (.eps .zero) (natToECode (n + 1)))
  | .epsPow k =>
    match k with
    | 0 => oneCode
    | 1 => .eps .zero
    | k + 2 => power (.node (.eps .zero) (k + 2) .zero)
  | .epsOmegaPow n => .eps (omegaPowNatCode n)
  | .epsOmegaPowOmega => .eps (power (power oneCode))

theorem EpsAtom.toSelfIndexed_good {a : EpsAtom} (ha : a.Valid) : a.toSelfIndexed.Good := by
  cases a with
  | omega =>
    exact (power_spec ((valid_iff _).1 oneCode_valid)).1
  | epsMulOmegaPow n =>
    cases n with
    | zero => trivial
    | succ n =>
      exact (power_spec ((valid_iff _).1 (plus_valid _ _ (by simp [valid]) ((valid_iff _).2 (natToECode_good _))))).1
  | epsPow k =>
    cases k with
    | zero => exact (valid_iff _).1 oneCode_valid
    | succ k =>
      cases k with
      | zero => trivial
      | succ k =>
        have hnode : (EffectiveSelfIndexedEpsilon.Code.node (.eps .zero) (k + 2) .zero).Good :=
          ⟨trivial, trivial, by omega,
            by simp [EffectiveSelfIndexedEpsilon.eval, Ordinal.opow_pos _ Ordinal.omega0_pos],
            by simp [Code.IsAtom]⟩
        exact (power_spec hnode).1
  | epsOmegaPow n =>
    exact omegaPowNatCode_good n
  | epsOmegaPowOmega =>
    exact (power_spec (power_spec ((valid_iff _).1 oneCode_valid)).1).1

theorem EpsAtom.toSelfIndexed_eval {a : EpsAtom} (ha : a.Valid) :
    EffectiveSelfIndexedEpsilon.eval a.toSelfIndexed = a.eval := by
  cases a with
  | omega =>
    have h1 : EffectiveSelfIndexedEpsilon.eval oneCode = 1 := by
      simp [oneCode, EffectiveSelfIndexedEpsilon.eval]
    rw [EpsAtom.toSelfIndexed, EpsAtom.eval, (power_spec ((valid_iff _).1 oneCode_valid)).2, h1, opow_one]
  | epsMulOmegaPow n =>
    cases n with
    | zero => simp [EpsAtom.toSelfIndexed, EpsAtom.eval, EffectiveSelfIndexedEpsilon.eval]
    | succ n =>
      rw [EpsAtom.toSelfIndexed,
        (power_spec ((valid_iff _).1 (plus_valid _ _ (by simp [valid]) ((valid_iff _).2 (natToECode_good _))))).2]
      rw [eval_plus_eq (show (EffectiveSelfIndexedEpsilon.Code.eps .zero).Good from trivial) (natToECode_good _),
        natToECode_eval]
      simp only [EffectiveSelfIndexedEpsilon.eval, EpsAtom.eval, Ordinal.opow_add]
      rw [omega0_opow_epsilon]
  | epsPow k =>
    cases k with
    | zero => simp [EpsAtom.Valid] at ha
    | succ k =>
      cases k with
      | zero => simp [EpsAtom.toSelfIndexed, EpsAtom.eval, EffectiveSelfIndexedEpsilon.eval]
      | succ k =>
        have hnode : (EffectiveSelfIndexedEpsilon.Code.node (.eps .zero) (k + 2) .zero).Good :=
          ⟨trivial, trivial, by omega,
            by simp [EffectiveSelfIndexedEpsilon.eval, Ordinal.opow_pos _ Ordinal.omega0_pos],
            by simp [Code.IsAtom]⟩
        simp only [EpsAtom.toSelfIndexed, EpsAtom.eval]
        rw [(power_spec hnode).2]
        simp only [EffectiveSelfIndexedEpsilon.eval, add_zero]
        rw [Ordinal.opow_mul, omega0_opow_epsilon, omega0_opow_epsilon]
  | epsOmegaPow n =>
    simp [EpsAtom.toSelfIndexed, EpsAtom.eval, EffectiveSelfIndexedEpsilon.eval, omegaPowNatCode_eval]
  | epsOmegaPowOmega =>
    have h1 : EffectiveSelfIndexedEpsilon.eval oneCode = 1 := by
      simp [oneCode, EffectiveSelfIndexedEpsilon.eval]
    have hp1 := (power_spec ((valid_iff _).1 oneCode_valid))
    have hp2 := (power_spec hp1.1)
    rw [EpsAtom.toSelfIndexed, EpsAtom.eval, EffectiveSelfIndexedEpsilon.eval, hp2.2, hp1.2, h1, opow_one]

def EpsSumCode.atomsToSelfIndexed : List EpsAtom → EffectiveSelfIndexedEpsilon.Code
  | [] => .zero
  | [a] => a.toSelfIndexed
  | a :: as => plus a.toSelfIndexed (atomsToSelfIndexed as)

def EpsSumCode.toSelfIndexed (t : EpsSumCode) : EffectiveSelfIndexedEpsilon.Code :=
  plus (atomsToSelfIndexed t.atoms) (natToECode t.tail)

theorem atomsToSelfIndexed_good :
    ∀ {as : List EpsAtom}, (∀ a ∈ as, a.Valid) → (EpsSumCode.atomsToSelfIndexed as).Good
  | [], _ => trivial
  | [a], h => a.toSelfIndexed_good (h a (by simp))
  | a :: a' :: as, h =>
    (valid_iff _).1 (plus_valid _ _
      ((valid_iff _).2 (a.toSelfIndexed_good (h a (by simp))))
      ((valid_iff _).2 (atomsToSelfIndexed_good (fun x hx => h x (List.mem_cons_of_mem a hx)))))

theorem atomsToSelfIndexed_eval :
    ∀ {as : List EpsAtom} (h : ∀ a ∈ as, a.Valid),
      EffectiveSelfIndexedEpsilon.eval (EpsSumCode.atomsToSelfIndexed as) = EpsSumCode.evalAtoms as
  | [], _ => by simp [EpsSumCode.atomsToSelfIndexed, EpsSumCode.evalAtoms, EffectiveSelfIndexedEpsilon.eval]
  | [a], h => by
    simp [EpsSumCode.atomsToSelfIndexed, EpsSumCode.evalAtoms, a.toSelfIndexed_eval (h a (by simp))]
  | a :: a' :: as, h => by
    have ha := a.toSelfIndexed_good (h a (by simp))
    have hrest : ∀ x ∈ a' :: as, x.Valid := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hr := atomsToSelfIndexed_good hrest
    simp only [EpsSumCode.atomsToSelfIndexed, EpsSumCode.evalAtoms]
    rw [eval_plus_eq ha hr, a.toSelfIndexed_eval (h a (by simp)), atomsToSelfIndexed_eval hrest]

theorem EpsSumCode.toSelfIndexed_good {t : EpsSumCode} (ht : t.Valid) :
    t.toSelfIndexed.Good :=
  (valid_iff _).1 (plus_valid _ _
    ((valid_iff _).2 (atomsToSelfIndexed_good ht))
    ((valid_iff _).2 (natToECode_good t.tail)))

theorem EpsSumCode.toSelfIndexed_eval {t : EpsSumCode} (ht : t.Valid) :
    EffectiveSelfIndexedEpsilon.eval t.toSelfIndexed = t.eval := by
  rw [EpsSumCode.toSelfIndexed, eval_plus_eq (atomsToSelfIndexed_good ht) (natToECode_good t.tail),
    atomsToSelfIndexed_eval ht, natToECode_eval]
  cases ha : t.atoms with
  | nil => simp [EpsSumCode.evalAtoms, EpsSumCode.eval, ha]
  | cons a as => simp [EpsSumCode.eval, ha]

/-- **Computable order comparison agrees exactly with `canonicalValue 2` order on all valid
`EpsSumCode` terms** (including `ε_(ω^n)` and `ε_(ω^ω)`). -/
theorem EpsSumCode.less_iff_canonicalValue_lt {t₁ t₂ : EpsSumCode}
    (h1 : t₁.Valid) (h2 : t₂.Valid) :
    less t₁.toSelfIndexed t₂.toSelfIndexed = true ↔
      canonicalValue 2 t₁.compile < canonicalValue 2 t₂.compile := by
  rw [(semantic_lt_and_eq _ _ (t₁.toSelfIndexed_good h1) (t₂.toSelfIndexed_good h2)).1,
    t₁.toSelfIndexed_eval h1, t₂.toSelfIndexed_eval h2,
    ← t₁.compile_valueIndex h1, ← t₂.compile_valueIndex h2,
    valueIndex_lt_iff]

/-! ### 8. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks
open R1Calculator

private def note0 : NONote := ⟨ONote.zero, by decide⟩
private def note1 : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def noteW : NONote := ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero, by decide⟩
private def noteW1 : NONote := ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero), by decide⟩
private def noteW2 : NONote := ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 2 ONote.zero), by decide⟩

theorem r1_endpoint_0 : endpoint note0.val = note0.val := by decide
theorem r1_endpoint_1 : endpoint note1.val = note1.val := by decide
theorem r1_endpoint_W : endpoint noteW.val = noteW1.val := by decide
theorem r1_interval_W_W1 : intervalCheck noteW noteW1 = true := by decide
theorem r1_interval_W_W2 : intervalCheck noteW noteW2 = false := by decide

end R1Checks

end LogicUnity.CrossRepo.UnitNotationCompilerEps

/-! ### 9. Axiom audit -/

#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.serialCat_pattern
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.serialCat_valueIndex_add
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.omegaPairCode_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.anCode_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.sharedCode_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.siblingCode_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.sOmegaCode_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.EpsSumCode.compile_pattern
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.EpsSumCode.compile_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.EpsSumCode.compile_serialCat_valueIndex
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.eval_plus_eq
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.EpsSumCode.toSelfIndexed_good
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.EpsSumCode.toSelfIndexed_eval
#print axioms LogicUnity.CrossRepo.UnitNotationCompilerEps.EpsSumCode.less_iff_canonicalValue_lt
