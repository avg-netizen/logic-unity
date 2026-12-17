import LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver
import LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO
import R1Calculator

/-!
# Exact Executable Signed Least-Chart Solver and Induced-Cover Comparator for Candidate A's Full Native Core Through `3C = ω^(ω²) · 3`

Extends A-R1159 (`ReflectionAllFiniteScalesSignedSolver`, strictly below `C = ω^(ω²)`) and
`ReflectionTwoScaleCompare` (below `ω^(ω·3)`) unconditionally in Lean to the entire known
exact native core `[0, 3C]` (`3C = ω^(ω²) · 3`, matching A-R1158 `ReflectionNativeTripleCoreWQO`),
including arbitrary unbounded-depth finite-scale nesting across all three open zones `[0, C)`,
`(C, 2C)`, `(2C, 3C)`, the first infinite-scale wave `C → 2C`, and the first shared-head
phenomenon `C → 2C, C → 3C`.

## Main theorems (all unconditional, zero `sorry`, zero `native_decide`, standard axioms only)

1. **Exact `+ C` and `+ 2C` shift invariance of `PairAtSomeScale`**
   (`pairAtSomeScale_limit_add_iff`, `pairAtSomeScale_target_add_iff`):
   for all ordinals `a, c`, `PairAtSomeScale (C + a) (C + c) ↔ PairAtSomeScale a c` and
   `PairAtSomeScale (2C + a) (2C + c) ↔ PairAtSomeScale a c`.
2. **Complete pair geometry of `PairThroughTriple` on `[0, 3C]`**:
   `pairThroughTriple_shared_head_unique`, `pairThroughTriple_unique_head`,
   `pairThroughTriple_high_ne_low`, `pairThroughTriple_noncrossing`, and
   `pairThroughTriple_no_cross_limit` — showing that the ONLY deviation from strict
   laminarity and endpoint-disjointness on `[0, 3C]` is the unique shared-head triple
   `(C, 2C), (C, 3C)`.
3. **Executable three-zone coordinates `TripleCoord` and exact signed solver `solveTriple`**:
   * `solveTriple_sound`: every accepted solution is strictly increasing, `≤ 3C`, and
     satisfies every positive and negative native literal in `ls`.
   * `solveTriple_least`: every accepted solution is **pointwise `≤`** every native chart in
     `[0, 3C]` satisfying `ls` (proving that unique pointwise-least native charts persist
     across the shared-head transition through `3C`).
   * `solveTriple_unique_least`: uniqueness of pointwise-least charts in `[0, 3C]`.
   * `solveTriple_none_iff`: rejection completeness (`solveTriple ls = none ↔ ¬ ∃ C : Chart triple n, Satisfies C.points ls`).
   * `solveTriple_below_iff`: exact dichotomy — when `positives ls` has no shared head,
     satisfiability in `[0, 3C]` is equivalent to satisfiability strictly below `C`, and the
     pointwise-least chart lies strictly below `C`.
4. **Executable exact induced-cover comparator through `3C`** (`compareTripleSolutions`,
   `compareTripleSigned`, `compareTripleSolutions_iff`, `compareTripleSigned_iff`):
   decides exact induced covering `Cover` (preserving and reflecting all native `Fact` rows of
   every step `l`) between any two satisfiable finite signed tables in `[0, 3C]`.
5. **Executable `by decide` test suite & `R1Calculator` checks below `ε₀`** (`by decide`).
-/

namespace LogicUnity.CrossRepo.ReflectionTripleCoreSignedSolver

open Ordinal Order
open LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion
open FiniteScaleGeometry AllFiniteScales
open LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver
open LogicUnity.CrossRepo.ReflectionNativeTripleCoreWQO
  (PairThroughTriple exact_through_triple Chart Cover cover_of_pair_iff
   pairAtSomeScale_lt pairAtSomeScale_laminar pairAtSomeScale_avoid_limit
   pairAtSomeScale_avoid_target pairAtSomeScale_avoid_triple triple_limit)

abbrev O := Ordinal.{0}

/-! ## 1. Exact `+ C` and `+ 2C` shift invariance and `PairThroughTriple` geometry -/

private theorem two_pos' : (0 : O) < 2 := by
  exact_mod_cast (show (0 : ℕ) < 2 by decide)

private theorem two_mul_omega : (2 : O) * ω = ω := by
  simpa using Ordinal.natCast_mul_omega0 (by decide : 0 < 2)

open AllFiniteScales FiniteScaleGeometry FiniteScaleGrid
open ExceptionalScaleCore PostInfiniteUniform TripleLimitSource AdjoinTripleCap
open FirstDoubleLimit (target source_lt)
open scoped Ordinal

private theorem limit_pos' : (0 : O) < limit :=
  PostLimitUniform.limit_isLimit.bot_lt

private theorem target_pos' : (0 : O) < target :=
  limit_pos'.trans source_lt

private theorem limit_lt_triple : limit < triple :=
  source_lt.trans target_lt_triple

private theorem omega_mul_limit : ω * limit = limit := by
  have h0 : width 0 = ω ^ ω := by
    simp [width]
  have hmul := PostLimitUniform.width_mul_limit 0
  rw [h0] at hmul
  have h1 : ω * ω ^ ω = ω ^ ω := by
    have := (opow_add ω 1 ω).symm
    simpa [opow_one, one_add_omega0] using this
  calc ω * limit = ω * (ω ^ ω * limit) := by rw [hmul]
    _ = (ω * ω ^ ω) * limit := by rw [mul_assoc]
    _ = ω ^ ω * limit := by rw [h1]
    _ = limit := hmul

theorem two_mul_limit : (2 : O) * limit = limit := by
  calc (2 : O) * limit = 2 * (ω * limit) := by rw [omega_mul_limit]
    _ = (2 * ω) * limit := by rw [mul_assoc]
    _ = ω * limit := by rw [two_mul_omega]
    _ = limit := omega_mul_limit

theorem two_mul_target : (2 : O) * target = target := by
  change (2 : O) * (limit + limit) = limit + limit
  rw [mul_add, two_mul_limit]

private theorem two_mul_add_one_lt_limit {i : O} (hi : i < limit) : 2 * i + 1 < limit := by
  have h1 : 2 * i < 2 * limit := mul_lt_mul_of_pos_left hi two_pos'
  rw [two_mul_limit] at h1
  rw [← succ_eq_add_one]
  exact PostLimitUniform.limit_isLimit.isSuccPrelimit.succ_lt h1

private theorem two_mul_add_one_lt_target {i : O} (hi : i < target) : 2 * i + 1 < target := by
  have h1 : 2 * i < 2 * target := mul_lt_mul_of_pos_left hi two_pos'
  rw [two_mul_target] at h1
  rw [← succ_eq_add_one]
  exact target_limit.isSuccPrelimit.succ_lt h1

theorem limit_add_low (h : ℕ) (i : O) : limit + low h i = low h (limit + i) := by
  unfold low
  have hm : limit = width h * (2 * limit) := by
    rw [two_mul_limit, PostLimitUniform.width_mul_limit]
  conv_lhs => rw [hm]
  rw [← mul_add, ← add_assoc, ← mul_add]

theorem limit_add_high (h : ℕ) (i : O) : limit + high h i = high h (limit + i) := by
  unfold high
  have hm : limit = width h * (2 * limit) := by
    rw [two_mul_limit, PostLimitUniform.width_mul_limit]
  conv_lhs => rw [hm]
  rw [← mul_add, ← add_assoc, ← mul_add]

theorem target_add_low (h : ℕ) (i : O) : target + low h i = low h (target + i) := by
  unfold low
  have hm : target = width h * (2 * target) := by
    rw [two_mul_target]
    change limit + limit = width h * (limit + limit)
    rw [mul_add, PostLimitUniform.width_mul_limit]
  conv_lhs => rw [hm]
  rw [← mul_add, ← add_assoc, ← mul_add]

theorem target_add_high (h : ℕ) (i : O) : target + high h i = high h (target + i) := by
  unfold high
  have hm : target = width h * (2 * target) := by
    rw [two_mul_target]
    change limit + limit = width h * (limit + limit)
    rw [mul_add, PostLimitUniform.width_mul_limit]
  conv_lhs => rw [hm]
  rw [← mul_add, ← add_assoc, ← mul_add]

/-- **Exact `+ C` shift invariance:** `PairAtSomeScale` is preserved and reflected by `+ limit`. -/
theorem pairAtSomeScale_limit_add_iff {a c : O} :
    PairAtSomeScale (limit + a) (limit + c) ↔ PairAtSomeScale a c := by
  constructor
  · rintro ⟨h, i, ha, hc⟩
    have hli : limit ≤ i := by
      by_contra hlt
      push Not at hlt
      have h1 : low h i < limit := by
        unfold low
        calc width h * (2 * i + 1) < width h * limit :=
              mul_lt_mul_of_pos_left (two_mul_add_one_lt_limit hlt) (width_pos h)
          _ = limit := PostLimitUniform.width_mul_limit h
      rw [← ha] at h1
      exact (le_self_add.trans_lt h1).false
    obtain ⟨j, rfl⟩ := exists_add_of_le hli
    rw [← limit_add_low] at ha
    rw [← limit_add_high] at hc
    exact ⟨h, j, add_left_cancel ha, add_left_cancel hc⟩
  · rintro ⟨h, i, rfl, rfl⟩
    exact ⟨h, limit + i, limit_add_low h i, limit_add_high h i⟩

/-- **Exact `+ 2C` shift invariance:** `PairAtSomeScale` is preserved and reflected by `+ target`. -/
theorem pairAtSomeScale_target_add_iff {a c : O} :
    PairAtSomeScale (target + a) (target + c) ↔ PairAtSomeScale a c := by
  constructor
  · rintro ⟨h, i, ha, hc⟩
    have hti : target ≤ i := by
      by_contra hlt
      push Not at hlt
      have hm : width h * target = target := by
        change width h * (limit + limit) = limit + limit
        rw [mul_add, PostLimitUniform.width_mul_limit]
      have h1 : low h i < target := by
        unfold low
        calc width h * (2 * i + 1) < width h * target :=
              mul_lt_mul_of_pos_left (two_mul_add_one_lt_target hlt) (width_pos h)
          _ = target := hm
      rw [← ha] at h1
      exact (le_self_add.trans_lt h1).false
    obtain ⟨j, rfl⟩ := exists_add_of_le hti
    rw [← target_add_low] at ha
    rw [← target_add_high] at hc
    exact ⟨h, j, add_left_cancel ha, add_left_cancel hc⟩
  · rintro ⟨h, i, rfl, rfl⟩
    exact ⟨h, target + i, target_add_low h i, target_add_high h i⟩

/-! ### 1.2 Geometry of `PairThroughTriple` on `[0, 3C]` -/

theorem pairThroughTriple_lt {a c : O} (h : PairThroughTriple a c) : a < c := by
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pairAtSomeScale_lt h
  · exact source_lt
  · exact limit_lt_triple

theorem pairThroughTriple_lt_limit_iff {a c : O} (hc : c < limit) :
    PairThroughTriple a c ↔ PairAtSomeScale a c := by
  constructor
  · rintro (h | ⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact h
    · exact absurd hc (not_lt_of_ge source_lt.le)
    · exact absurd hc (not_lt_of_ge limit_lt_triple.le)
  · exact Or.inl

theorem pairThroughTriple_no_cross_limit {a c : O} (h : PairThroughTriple a c) :
    c < limit ∨ limit ≤ a := by
  rcases h with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rcases pairAtSomeScale_avoid_limit h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2.le
  · exact Or.inr le_rfl
  · exact Or.inr le_rfl

/-- Any shared-head pair in `PairThroughTriple` is uniquely the infinite-scale pair
`(limit, target)` and `(limit, triple)`. -/
theorem pairThroughTriple_shared_head_unique {a c₁ c₂ : O}
    (h1 : PairThroughTriple a c₁) (h2 : PairThroughTriple a c₂) (hlt : c₁ < c₂) :
    a = limit ∧ c₁ = target ∧ c₂ = triple := by
  rcases h1 with p1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h2 with p2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases pairAtSomeScale_laminar p1 p2 with ⟨_, heq⟩ | h | h | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd heq hlt.ne
      · exact absurd ((pairAtSomeScale_lt p1).trans h) (lt_irrefl _)
      · exact absurd ((pairAtSomeScale_lt p2).trans h) (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
    · rcases pairAtSomeScale_avoid_limit p1 with h | h
      · exact absurd ((pairAtSomeScale_lt p1).trans h) (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
    · rcases pairAtSomeScale_avoid_limit p1 with h | h
      · exact absurd ((pairAtSomeScale_lt p1).trans h) (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
  · rcases h2 with p2 | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rcases pairAtSomeScale_avoid_limit p2 with h | h
      · exact absurd ((pairAtSomeScale_lt p2).trans h) (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨rfl, rfl, rfl⟩
  · rcases h2 with p2 | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rcases pairAtSomeScale_avoid_limit p2 with h | h
      · exact absurd ((pairAtSomeScale_lt p2).trans h) (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
    · exact absurd hlt (not_lt_of_ge target_lt_triple.le)
    · exact absurd hlt (lt_irrefl _)

/-- Every pair in `PairThroughTriple` has a unique head (no shared high endpoint). -/
theorem pairThroughTriple_unique_head {a₁ a₂ c : O}
    (h1 : PairThroughTriple a₁ c) (h2 : PairThroughTriple a₂ c) : a₁ = a₂ := by
  rcases h1 with p1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h2 with p2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases pairAtSomeScale_laminar p1 p2 with ⟨heq, _⟩ | h | h | ⟨_, h⟩ | ⟨_, h⟩
      · exact heq
      · exact absurd (h.trans (pairAtSomeScale_lt p2)) (lt_irrefl _)
      · exact absurd (h.trans (pairAtSomeScale_lt p1)) (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
    · rcases pairAtSomeScale_avoid_target p1 with h | h
      · exact absurd h (lt_irrefl _)
      · exact absurd (h.trans (pairAtSomeScale_lt p1)) (lt_irrefl _)
    · rcases pairAtSomeScale_avoid_triple p1 with h | h
      · exact absurd h (lt_irrefl _)
      · exact absurd (h.trans (pairAtSomeScale_lt p1)) (lt_irrefl _)
  · rcases h2 with p2 | ⟨rfl, _⟩ | ⟨_, hEq⟩
    · rcases pairAtSomeScale_avoid_target p2 with h | h
      · exact absurd h (lt_irrefl _)
      · exact absurd (h.trans (pairAtSomeScale_lt p2)) (lt_irrefl _)
    · rfl
    · exact absurd hEq target_lt_triple.ne
  · rcases h2 with p2 | ⟨_, hEq⟩ | ⟨rfl, _⟩
    · rcases pairAtSomeScale_avoid_triple p2 with h | h
      · exact absurd h (lt_irrefl _)
      · exact absurd (h.trans (pairAtSomeScale_lt p2)) (lt_irrefl _)
    · exact absurd hEq target_lt_triple.ne'
    · rfl

/-- No high endpoint of a pair in `PairThroughTriple` is the low endpoint of another pair. -/
theorem pairThroughTriple_high_ne_low {a b c : O}
    (h1 : PairThroughTriple a b) (h2 : PairThroughTriple b c) : False := by
  rcases h1 with p1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h2 with p2 | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rcases pairAtSomeScale_laminar p1 p2 with ⟨h, _⟩ | h | h | ⟨_, h⟩ | ⟨h, _⟩
      · exact (pairAtSomeScale_lt p1).ne h
      · exact h.ne rfl
      · exact ((pairAtSomeScale_lt p1).trans (pairAtSomeScale_lt p2)).asymm h
      · exact ((pairAtSomeScale_lt p2).trans h).ne rfl
      · exact (h.trans (pairAtSomeScale_lt p1)).ne rfl
    · rcases pairAtSomeScale_avoid_limit p1 with h | h
      · exact h.ne rfl
      · exact (h.trans (pairAtSomeScale_lt p1)).ne rfl
    · rcases pairAtSomeScale_avoid_limit p1 with h | h
      · exact h.ne rfl
      · exact (h.trans (pairAtSomeScale_lt p1)).ne rfl
  · rcases h2 with p2 | ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rcases pairAtSomeScale_avoid_target p2 with h | h
      · exact ((pairAtSomeScale_lt p2).trans h).ne rfl
      · exact h.ne rfl
    · exact source_lt.ne' hEq
    · exact source_lt.ne' hEq
  · rcases h2 with p2 | ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rcases pairAtSomeScale_avoid_triple p2 with h | h
      · exact ((pairAtSomeScale_lt p2).trans h).ne rfl
      · exact h.ne rfl
    · exact limit_lt_triple.ne' hEq
    · exact limit_lt_triple.ne' hEq

/-- `PairThroughTriple` is non-crossing (and strictly laminar except for `(C, 2C)` vs `(C, 3C)`). -/
theorem pairThroughTriple_laminar_or_shared {a₁ c₁ a₂ c₂ : O}
    (h1 : PairThroughTriple a₁ c₁) (h2 : PairThroughTriple a₂ c₂) :
    (a₁ = a₂ ∧ c₁ = c₂) ∨
    (a₁ = limit ∧ a₂ = limit ∧ ((c₁ = target ∧ c₂ = triple) ∨ (c₁ = triple ∧ c₂ = target))) ∨
    c₁ < a₂ ∨ c₂ < a₁ ∨ (a₁ < a₂ ∧ c₂ < c₁) ∨ (a₂ < a₁ ∧ c₁ < c₂) := by
  by_cases ha : a₁ = a₂
  · subst ha
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · obtain ⟨rfl, rfl, rfl⟩ := pairThroughTriple_shared_head_unique h1 h2 hlt
      exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := pairThroughTriple_shared_head_unique h2 h1 hgt
      exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)
  · rcases h1 with p1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h2 with p2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases pairAtSomeScale_laminar p1 p2 with ⟨e1, e2⟩ | h | h | h | h
        · exact Or.inl ⟨e1, e2⟩
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · rcases pairAtSomeScale_avoid_limit p1 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases pairAtSomeScale_avoid_target p1 with h' | h'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · rcases pairAtSomeScale_avoid_limit p1 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases pairAtSomeScale_avoid_triple p1 with h' | h'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · rcases h2 with p2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases pairAtSomeScale_avoid_limit p2 with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rcases pairAtSomeScale_avoid_target p2 with h' | h'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩))))
          · exact Or.inr (Or.inr (Or.inl h'))
      · exact absurd rfl ha
      · exact absurd rfl ha
    · rcases h2 with p2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases pairAtSomeScale_avoid_limit p2 with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rcases pairAtSomeScale_avoid_triple p2 with h' | h'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩))))
          · exact Or.inr (Or.inr (Or.inl h'))
      · exact absurd rfl ha
      · exact absurd rfl ha

/-! ## 2. Executable three-zone coordinates (`TripleCoord`) and positive-cursor pack lemmas -/

/-- Exact executable coordinate in `[0, 3C]` (`C = ω^(ω²)`):
- `below x` represents `x.toOrdinal < C`,
- `atLimit` represents `C`,
- `band1 x` represents `C + x.toOrdinal` (with `0 < x.toOrdinal < C`),
- `atTarget` represents `2C`,
- `band2 x` represents `2C + x.toOrdinal` (with `0 < x.toOrdinal < C`),
- `atTriple` represents `3C`. -/
inductive TripleCoord where
  | below (x : ScaleCoord) : TripleCoord
  | atLimit : TripleCoord
  | band1 (x : ScaleCoord) : TripleCoord
  | atTarget : TripleCoord
  | band2 (x : ScaleCoord) : TripleCoord
  | atTriple : TripleCoord
  deriving DecidableEq, Repr

noncomputable def TripleCoord.toOrdinal : TripleCoord → O
  | .below x => x.toOrdinal
  | .atLimit => limit
  | .band1 x => limit + x.toOrdinal
  | .atTarget => target
  | .band2 x => target + x.toOrdinal
  | .atTriple => triple

theorem TripleCoord.toOrdinal_le_triple (x : TripleCoord) : x.toOrdinal ≤ triple := by
  cases x with
  | below c => exact (ScaleCoord.toOrdinal_lt_limit c).le.trans limit_lt_triple.le
  | atLimit => exact limit_lt_triple.le
  | band1 c =>
    have h : limit + c.toOrdinal < target := by
      change limit + c.toOrdinal < limit + limit
      exact (add_lt_add_iff_left _).mpr (ScaleCoord.toOrdinal_lt_limit c)
    exact h.le.trans target_lt_triple.le
  | atTarget => exact target_lt_triple.le
  | band2 c =>
    have h : target + c.toOrdinal < triple := by
      change target + c.toOrdinal < target + limit
      exact (add_lt_add_iff_left _).mpr (ScaleCoord.toOrdinal_lt_limit c)
    exact h.le
  | atTriple => exact le_rfl

/-- Positive-start pack (`cur = some ScaleCoord.zero`, so every point has `0 < toOrdinal < C`),
used for open bands `(C, 2C)` and `(2C, 3C)`. -/
def bandPack (plan : List NTree) : Pack := (allocForest (some ScaleCoord.zero) plan).1

theorem bandPack_strictMono (plan : List NTree) :
    StrictMono (fun i : Fin (bandPack plan).pts.length => ((bandPack plan).pts.get i).toOrdinal) := by
  intro i j hij
  have hpw := (allocForest_order (some ScaleCoord.zero) plan).1
  exact List.pairwise_iff_get.mp hpw i j hij

theorem bandPack_pos (plan : List NTree) (i : Fin (bandPack plan).pts.length) :
    (0 : O) < ((bandPack plan).pts.get i).toOrdinal := by
  have hgt := (allocForest_order (some ScaleCoord.zero) plan).2.1 _ (List.get_mem _ i)
  simpa [GtCursor, ScaleCoord.toOrdinal, ScaleCoord.zero, ScaleCoord.evalScales] using hgt

theorem bandPack_lt_limit (plan : List NTree) (i : Fin (bandPack plan).pts.length) :
    ((bandPack plan).pts.get i).toOrdinal < limit :=
  ScaleCoord.toOrdinal_lt_limit _

theorem bandPack_limit_add_bounds (plan : List NTree) (i : Fin (bandPack plan).pts.length) :
    limit < limit + ((bandPack plan).pts.get i).toOrdinal ∧
    limit + ((bandPack plan).pts.get i).toOrdinal < target := by
  refine ⟨lt_add_of_pos_right limit (bandPack_pos plan i), ?_⟩
  change limit + _ < limit + limit
  exact (add_lt_add_iff_left _).mpr (bandPack_lt_limit plan i)

theorem bandPack_target_add_bounds (plan : List NTree) (i : Fin (bandPack plan).pts.length) :
    target < target + ((bandPack plan).pts.get i).toOrdinal ∧
    target + ((bandPack plan).pts.get i).toOrdinal < triple := by
  refine ⟨lt_add_of_pos_right target (bandPack_pos plan i), ?_⟩
  change target + _ < target + limit
  exact (add_lt_add_iff_left _).mpr (bandPack_lt_limit plan i)

theorem bandPack_pair_iff_limit (plan : List NTree) (a c : Fin (bandPack plan).pts.length) :
    PairThroughTriple
      (limit + ((bandPack plan).pts.get a).toOrdinal)
      (limit + ((bandPack plan).pts.get c).toOrdinal) ↔
    hit (bandPack plan) a c = true := by
  have ha := bandPack_limit_add_bounds plan a
  have hc := bandPack_limit_add_bounds plan c
  simp only [PairThroughTriple, hit, decide_eq_true_eq]
  rw [pairAtSomeScale_limit_add_iff]
  constructor
  · rintro (h | ⟨heq, _⟩ | ⟨heq, _⟩)
    · exact (allocForest_pair_iff (some ScaleCoord.zero) plan
        (List.get_mem _ a) (List.get_mem _ c)).mp h
    · exact absurd heq ha.1.ne'
    · exact absurd heq ha.1.ne'
  · intro h
    exact Or.inl ((allocForest_pair_iff (some ScaleCoord.zero) plan
      (List.get_mem _ a) (List.get_mem _ c)).mpr h)

theorem bandPack_pair_iff_target (plan : List NTree) (a c : Fin (bandPack plan).pts.length) :
    PairThroughTriple
      (target + ((bandPack plan).pts.get a).toOrdinal)
      (target + ((bandPack plan).pts.get c).toOrdinal) ↔
    hit (bandPack plan) a c = true := by
  have ha := bandPack_target_add_bounds plan a
  simp only [PairThroughTriple, hit, decide_eq_true_eq]
  rw [pairAtSomeScale_target_add_iff]
  constructor
  · rintro (h | ⟨heq, _⟩ | ⟨heq, _⟩)
    · exact (allocForest_pair_iff (some ScaleCoord.zero) plan
        (List.get_mem _ a) (List.get_mem _ c)).mp h
    · exact absurd heq (source_lt.trans ha.1).ne'
    · exact absurd heq (source_lt.trans ha.1).ne'
  · intro h
    exact Or.inl ((allocForest_pair_iff (some ScaleCoord.zero) plan
      (List.get_mem _ a) (List.get_mem _ c)).mpr h)

/-! ### 2.1 Forest prefix-splitting lemmas for `allocForest` -/

theorem forestSize_append (ts₁ ts₂ : List NTree) :
    forestSize (ts₁ ++ ts₂) = forestSize ts₁ + forestSize ts₂ := by
  induction ts₁ with
  | nil => simp [forestSize]
  | cons t ts ih => simp [forestSize, ih, Nat.add_assoc]

theorem forestPairs_append (off : ℕ) (ts₁ ts₂ : List NTree) :
    forestPairs off (ts₁ ++ ts₂) = forestPairs off ts₁ ++ forestPairs (off + forestSize ts₁) ts₂ := by
  induction ts₁ generalizing off with
  | nil => simp [forestPairs, forestSize]
  | cons t ts ih =>
    simp only [List.cons_append, forestPairs, forestSize, List.append_assoc]
    rw [ih (off + treeSize t), Nat.add_assoc]

theorem allocForest_append_pts (cur : Option ScaleCoord) (ts₁ ts₂ : List NTree) :
    (allocForest cur (ts₁ ++ ts₂)).1.pts =
      (allocForest cur ts₁).1.pts ++ (allocForest (allocForest cur ts₁).2 ts₂).1.pts := by
  induction ts₁ generalizing cur with
  | nil => simp [allocForest]
  | cons t ts ih =>
    simp only [List.cons_append, allocForest, List.append_assoc]
    rw [ih]

/-- If no pair in `forestPairs off ts` crosses a boundary `k` (`a < k ≤ c`), then `ts` splits
cleanly into `ts₁ ++ ts₂` with `off + forestSize ts₁ = k`. -/
theorem split_forest_at_boundary :
    ∀ (ts : List NTree) (off k : ℕ),
      off ≤ k → k ≤ off + forestSize ts →
      (∀ p ∈ forestPairs off ts, ¬ (p.1 < k ∧ k ≤ p.2)) →
      ∃ ts₁ ts₂, ts = ts₁ ++ ts₂ ∧ off + forestSize ts₁ = k
  | [], off, k, h1, h2, _ => by
    simp [forestSize] at h2
    exact ⟨[], [], rfl, by simp [forestSize]; omega⟩
  | t :: ts, off, k, h1, h2, hnocross => by
    by_cases heq : k = off
    · exact ⟨[], t :: ts, rfl, by simp [forestSize, heq]⟩
    · have hlt : off < k := by omega
      have hstep : off + treeSize t ≤ k := by
        cases t with
        | free => simp [treeSize]; omega
        | pair inner =>
          have hmem : (off, off + treeSize (.pair inner) - 1) ∈
              forestPairs off (.pair inner :: ts) := by
            simp only [forestPairs, treePairs, treeSize, List.mem_append, List.mem_cons]
            exact Or.inl (Or.inl (Prod.ext rfl (by omega)))
          have hnc := hnocross _ hmem
          simp only [not_and_or, not_lt, not_le] at hnc
          rcases hnc with h | h
          · omega
          · simp [treeSize] at h ⊢; omega
      have hnc_tail : ∀ p ∈ forestPairs (off + treeSize t) ts, ¬ (p.1 < k ∧ k ≤ p.2) := by
        intro p hp
        exact hnocross p (by simp [forestPairs, hp])
      obtain ⟨ts₁, ts₂, hsplit, hsz⟩ :=
        split_forest_at_boundary ts (off + treeSize t) k hstep
          (by simp [forestSize] at h2; omega) hnc_tail
      refine ⟨t :: ts₁, ts₂, by simp [hsplit], ?_⟩
      simp [forestSize]; omega

/-! ## 3. Shared-head detector, three-zone executable solver `solveTriple`, and exactness -/

/-- Finds a shared-head pair `(a₀, b₀)` and `(a₀, c₀)` with `b₀ < c₀` in `positives ls`, if any. -/
def findSharedHead {n : ℕ} (ls : List (Literal n)) : Option (Fin n × Fin n × Fin n) :=
  let ps := positives ls
  ps.findSome? fun p =>
    ps.findSome? fun q =>
      if p.1 = q.1 ∧ p.2 < q.2 then some (p.1, p.2, q.2) else none

theorem findSharedHead_some {n : ℕ} {ls : List (Literal n)} {a₀ b₀ c₀ : Fin n}
    (h : findSharedHead ls = some (a₀, b₀, c₀)) :
    (a₀, b₀) ∈ positives ls ∧ (a₀, c₀) ∈ positives ls ∧ b₀ < c₀ := by
  unfold findSharedHead at h
  obtain ⟨p, hp, hq⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨q, hqm, hif⟩ := List.exists_of_findSome?_eq_some hq
  split at hif
  · next hcond =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hif
    rcases hif with ⟨rfl, rfl, rfl⟩
    refine ⟨hp, ?_, hcond.2⟩
    rcases q with ⟨q1, q2⟩
    simp only at hcond ⊢
    rw [hcond.1]; exact hqm
  · cases hif

theorem findSharedHead_none {n : ℕ} {ls : List (Literal n)}
    (h : findSharedHead ls = none) :
    ∀ p ∈ positives ls, ∀ q ∈ positives ls, p.1 = q.1 → p.2 = q.2 := by
  intro p hp q hq heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hinner : (positives ls).findSome?
        (fun q' => if p.1 = q'.1 ∧ p.2 < q'.2 then some (p.1, p.2, q'.2) else none) ≠ none := by
      intro hnone
      have := List.findSome?_eq_none_iff.mp hnone q hq
      simp [heq, hlt] at this
    have := List.findSome?_eq_none_iff.mp h p hp
    exact hinner this
  · have hinner : (positives ls).findSome?
        (fun q' => if q.1 = q'.1 ∧ q.2 < q'.2 then some (q.1, q.2, q'.2) else none) ≠ none := by
      intro hnone
      have := List.findSome?_eq_none_iff.mp hnone p hp
      simp [heq.symm, hgt] at this
    have := List.findSome?_eq_none_iff.mp h q hq
    exact hinner this

/-- An exact executable solution in `[0, 3C]`, either strictly below `C` or pinned at the
unique shared-head skeleton `(C, 2C, 3C)` with three independent finite-scale zones. -/
inductive TripleSolution (n : ℕ) where
  | below (s : Solution n) : TripleSolution n
  | shared (a₀ b₀ c₀ : Fin n) (hab : a₀ < b₀) (hbc : b₀ < c₀) (hc : c₀.val + 1 = n)
      (plan0 plan1 plan2 : List NTree)
      (w0 : a₀.val = (startPack plan0).pts.length)
      (w1 : b₀.val - a₀.val - 1 = (bandPack plan1).pts.length)
      (w2 : c₀.val - b₀.val - 1 = (bandPack plan2).pts.length) : TripleSolution n

def TripleSolution.coords {n : ℕ} : TripleSolution n → Fin n → TripleCoord
  | .below s, i => .below (s.coords i)
  | .shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2, i =>
    if h0 : i.val < a₀.val then
      .below ((startPack plan0).pts.get ⟨i.val, by omega⟩)
    else if h1 : i.val = a₀.val then
      .atLimit
    else if h2 : i.val < b₀.val then
      .band1 ((bandPack plan1).pts.get ⟨i.val - a₀.val - 1, by omega⟩)
    else if h3 : i.val = b₀.val then
      .atTarget
    else if h4 : i.val < c₀.val then
      .band2 ((bandPack plan2).pts.get ⟨i.val - b₀.val - 1, by omega⟩)
    else
      .atTriple

noncomputable def TripleSolution.points {n : ℕ} (s : TripleSolution n) (i : Fin n) : O :=
  (s.coords i).toOrdinal

theorem TripleSolution.points_le_triple {n : ℕ} (s : TripleSolution n) (i : Fin n) :
    s.points i ≤ triple :=
  TripleCoord.toOrdinal_le_triple _

theorem TripleSolution.points_strictMono {n : ℕ} (s : TripleSolution n) :
    StrictMono s.points := by
  cases s with
  | below s =>
    intro i j hij
    exact startPack_strictMono s.plan hij
  | shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2 =>
    intro i j hij
    have hij' : i.val < j.val := hij
    have hi_le : i.val ≤ c₀.val := by omega
    have hj_le : j.val ≤ c₀.val := by omega
    dsimp only [TripleSolution.points, TripleSolution.coords]
    split_ifs with hi0 hj0 hi1 hj1 hi2 hj2 hi3 hj3 hi4 hj4
    · exact startPack_strictMono plan0 (show (⟨i.val, _⟩ : Fin _) < ⟨j.val, _⟩ from hij')
    · exact startPack_lt_limit plan0 _
    · exact (startPack_lt_limit plan0 _).trans (bandPack_limit_add_bounds plan1 _).1
    · exact (startPack_lt_limit plan0 _).trans source_lt
    · exact (startPack_lt_limit plan0 _).trans (source_lt.trans (bandPack_target_add_bounds plan2 _).1)
    · exact (startPack_lt_limit plan0 _).trans limit_lt_triple
    · omega
    · omega
    · exact (bandPack_limit_add_bounds plan1 _).1
    · exact source_lt
    · exact source_lt.trans (bandPack_target_add_bounds plan2 _).1
    · exact limit_lt_triple
    · omega
    · omega
    · exact (add_lt_add_iff_left _).mpr
        (bandPack_strictMono plan1 (show (⟨i.val - a₀.val - 1, _⟩ : Fin _) < ⟨j.val - a₀.val - 1, _⟩ by
          show i.val - a₀.val - 1 < j.val - a₀.val - 1; omega))
    · exact (bandPack_limit_add_bounds plan1 _).2
    · exact (bandPack_limit_add_bounds plan1 _).2.trans (bandPack_target_add_bounds plan2 _).1
    · exact (bandPack_limit_add_bounds plan1 _).2.trans target_lt_triple
    · omega
    · omega
    · omega
    · omega
    · exact (bandPack_target_add_bounds plan2 _).1
    · exact target_lt_triple
    · omega
    · omega
    · omega
    · omega
    · exact (add_lt_add_iff_left _).mpr
        (bandPack_strictMono plan2 (show (⟨i.val - b₀.val - 1, _⟩ : Fin _) < ⟨j.val - b₀.val - 1, _⟩ by
          show i.val - b₀.val - 1 < j.val - b₀.val - 1; omega))
    · exact (bandPack_target_add_bounds plan2 _).2
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

noncomputable def TripleSolution.toChart {n : ℕ} (s : TripleSolution n) : Chart triple n :=
  ⟨s.points, s.points_strictMono, s.points_le_triple⟩

/-- Exact computable pair predicate on a `TripleSolution n`. -/
def TripleSolution.hitPair {n : ℕ} : TripleSolution n → Fin n → Fin n → Bool
  | .below s, a, c => hit (startPack s.plan) (Fin.cast s.width a) (Fin.cast s.width c)
  | .shared a₀ b₀ c₀ _ _ _ plan0 plan1 plan2 w0 w1 w2, a, c =>
    if a = a₀ ∧ (c = b₀ ∨ c = c₀) then true
    else if h0 : a.val < a₀.val ∧ c.val < a₀.val then
      hit (startPack plan0) ⟨a.val, by omega⟩ ⟨c.val, by omega⟩
    else if h1 : a₀.val < a.val ∧ a.val < b₀.val ∧ a₀.val < c.val ∧ c.val < b₀.val then
      hit (bandPack plan1) ⟨a.val - a₀.val - 1, by omega⟩ ⟨c.val - a₀.val - 1, by omega⟩
    else if h2 : b₀.val < a.val ∧ a.val < c₀.val ∧ b₀.val < c.val ∧ c.val < c₀.val then
      hit (bandPack plan2) ⟨a.val - b₀.val - 1, by omega⟩ ⟨c.val - b₀.val - 1, by omega⟩
    else false

theorem TripleSolution.hitPair_iff {n : ℕ} (s : TripleSolution n) (a c : Fin n) :
    s.hitPair a c = true ↔ PairThroughTriple (s.points a) (s.points c) := by
  cases s with
  | below s =>
    have hc : (TripleSolution.below s).points c < limit := startPack_lt_limit s.plan _
    rw [pairThroughTriple_lt_limit_iff hc]
    simp only [TripleSolution.hitPair, TripleSolution.points, TripleSolution.coords,
      TripleCoord.toOrdinal, Solution.coords, hit, decide_eq_true_eq]
    exact (allocForest_pair_iff none s.plan
      (List.get_mem _ (Fin.cast s.width a)) (List.get_mem _ (Fin.cast s.width c))).symm
  | shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2 =>
    have ha_le : a.val ≤ c₀.val := by omega
    have hc_le : c.val ≤ c₀.val := by omega
    have hno_limit : ∀ y, y ≠ target → y ≠ triple → ¬ PairThroughTriple limit y := by
      intro y h1 h2 hp
      rcases hp with p | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rcases pairAtSomeScale_avoid_limit p with h | h
        · exact ((pairAtSomeScale_lt p).trans h).false
        · exact h.false
      · exact h1 rfl
      · exact h2 rfl
    have hno_target : ∀ y, ¬ PairThroughTriple target y := by
      intro y hp
      rcases hp with p | ⟨heq, _⟩ | ⟨heq, _⟩
      · rcases pairAtSomeScale_avoid_target p with h | h
        · exact ((pairAtSomeScale_lt p).trans h).false
        · exact h.false
      · exact source_lt.ne' heq
      · exact source_lt.ne' heq
    have hno_triple : ∀ y, y ≤ triple → ¬ PairThroughTriple triple y := by
      intro y hy hp
      exact ((pairThroughTriple_lt hp).trans_le hy).false
    have hno_below : ∀ x y, x < limit → limit ≤ y → ¬ PairThroughTriple x y := by
      intro x y hx hy hp
      rcases pairThroughTriple_no_cross_limit hp with h | h
      · exact (h.trans_le hy).false
      · exact (hx.trans_le h).false
    have hno_band1 : ∀ x y, limit < x → x < target → (y ≤ limit ∨ target ≤ y) → ¬ PairThroughTriple x y := by
      intro x y hx1 hx2 hy hp
      rcases hy with hy | hy
      · exact (hy.trans_lt hx1).asymm (pairThroughTriple_lt hp)
      · rcases hp with p | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rcases pairAtSomeScale_avoid_target p with h | h
          · exact (h.trans_le hy).false
          · exact (hx2.trans h).false
        · exact hx1.false
        · exact hx1.false
    have hno_band2 : ∀ x y, target < x → x < triple → (y ≤ target ∨ y = triple) → ¬ PairThroughTriple x y := by
      intro x y hx1 hx2 hy hp
      rcases hy with hy | rfl
      · exact (hy.trans_lt hx1).asymm (pairThroughTriple_lt hp)
      · rcases hp with p | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rcases pairAtSomeScale_avoid_triple p with h | h
          · exact h.false
          · exact (hx2.trans h).false
        · exact (source_lt.trans hx1).false
        · exact (source_lt.trans hx1).false
    -- Case split on the 6 zones of `a`
    by_cases ha0 : a.val < a₀.val
    · have hpa : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points a =
          ((startPack plan0).pts.get ⟨a.val, by omega⟩).toOrdinal := by
        simp [TripleSolution.points, TripleSolution.coords, ha0, TripleCoord.toOrdinal]
      by_cases hc0 : c.val < a₀.val
      · have hpc : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c =
            ((startPack plan0).pts.get ⟨c.val, by omega⟩).toOrdinal := by
          simp [TripleSolution.points, TripleSolution.coords, hc0, TripleCoord.toOrdinal]
        have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair a c =
            hit (startPack plan0) ⟨a.val, by omega⟩ ⟨c.val, by omega⟩ := by
          dsimp only [TripleSolution.hitPair]
          split_ifs with h1 h2
          · exfalso; rcases h1 with ⟨rfl, _⟩; omega
          · rfl
          all_goals exact absurd ⟨ha0, hc0⟩ h2
        rw [hhit, hpa, hpc, pairThroughTriple_lt_limit_iff (startPack_lt_limit plan0 _)]
        simp only [hit, decide_eq_true_eq]
        exact (allocForest_pair_iff none plan0 (List.get_mem _ _) (List.get_mem _ _)).symm
      · have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair a c = false := by
          dsimp only [TripleSolution.hitPair]
          split_ifs with h1 h2 h3 h4
          · rcases h1 with ⟨rfl, _⟩; omega
          · omega
          · omega
          · omega
          · rfl
        have hge : limit ≤ (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c := by
          have : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points a₀ = limit := by
            simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal]
          rw [← this]
          exact (TripleSolution.points_strictMono _).monotone (show a₀ ≤ c from Nat.le_of_not_lt hc0)
        rw [hhit, hpa]
        exact ⟨Bool.noConfusion, fun hp => absurd hp (hno_below _ _ (startPack_lt_limit plan0 _) hge)⟩
    · by_cases ha1 : a.val = a₀.val
      · have hea : a = a₀ := Fin.ext ha1
        subst hea
        have hpa : (TripleSolution.shared a b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points a = limit := by
          simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal]
        by_cases hcb : c = b₀
        · subst hcb
          have hpc : (TripleSolution.shared a c c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c = target := by
            simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal,
              show ¬ c.val < a.val by omega, show c.val ≠ a.val by omega]
          rw [hpa, hpc]
          simp [TripleSolution.hitPair, PairThroughTriple]
        · by_cases hcc : c = c₀
          · subst hcc
            have hpc : (TripleSolution.shared a b₀ c hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c = triple := by
              simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal,
                show ¬ c.val < a.val by omega, show c.val ≠ a.val by omega,
                show ¬ c.val < b₀.val by omega, show c.val ≠ b₀.val by omega]
            rw [hpa, hpc]
            simp [TripleSolution.hitPair, PairThroughTriple]
          · have hhit : (TripleSolution.shared a b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair a c = false := by
              dsimp only [TripleSolution.hitPair]
              split_ifs with h1 h2 h3 h4
              · rcases h1 with ⟨_, rfl | rfl⟩ <;> contradiction
              · omega
              · omega
              · omega
              · rfl
            have hne1 : (TripleSolution.shared a b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c ≠ target := by
              intro heq
              have hpb : (TripleSolution.shared a b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points b₀ = target := by
                simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal,
                  show ¬ b₀.val < a.val by omega, show b₀.val ≠ a.val by omega]
              exact hcb ((TripleSolution.points_strictMono _).injective (heq.trans hpb.symm))
            have hne2 : (TripleSolution.shared a b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c ≠ triple := by
              intro heq
              have hpc0 : (TripleSolution.shared a b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c₀ = triple := by
                simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal,
                  show ¬ c₀.val < a.val by omega, show c₀.val ≠ a.val by omega,
                  show ¬ c₀.val < b₀.val by omega, show c₀.val ≠ b₀.val by omega]
              exact hcc ((TripleSolution.points_strictMono _).injective (heq.trans hpc0.symm))
            rw [hhit, hpa]
            exact ⟨Bool.noConfusion, fun hp => absurd hp (hno_limit _ hne1 hne2)⟩
      · have hne : a ≠ a₀ := fun h => ha1 (congrArg Fin.val h)
        by_cases ha2 : a.val < b₀.val
        · have hpa : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points a =
              limit + ((bandPack plan1).pts.get ⟨a.val - a₀.val - 1, by omega⟩).toOrdinal := by
            simp [TripleSolution.points, TripleSolution.coords, ha0, ha1, ha2, TripleCoord.toOrdinal]
          have hba := bandPack_limit_add_bounds plan1 ⟨a.val - a₀.val - 1, by omega⟩
          by_cases hc1 : a₀.val < c.val ∧ c.val < b₀.val
          · have hpc : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c =
                limit + ((bandPack plan1).pts.get ⟨c.val - a₀.val - 1, by omega⟩).toOrdinal := by
              simp [TripleSolution.points, TripleSolution.coords, show ¬ c.val < a₀.val by omega,
                show c.val ≠ a₀.val by omega, hc1.2, TripleCoord.toOrdinal]
            have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair a c =
                hit (bandPack plan1) ⟨a.val - a₀.val - 1, by omega⟩ ⟨c.val - a₀.val - 1, by omega⟩ := by
              dsimp only [TripleSolution.hitPair]
              split_ifs with h1 h2 h3
              · exact absurd h1.1 hne
              · omega
              · rfl
              all_goals exact absurd ⟨by omega, ha2, hc1.1, hc1.2⟩ h3
            rw [hhit, hpa, hpc]
            exact (bandPack_pair_iff_limit plan1 _ _).symm
          · have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair a c = false := by
              dsimp only [TripleSolution.hitPair]
              split_ifs with h1 h2 h3 h4
              · exact absurd h1.1 hne
              · omega
              · omega
              · omega
              · rfl
            have hzone : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c ≤ limit ∨
                target ≤ (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c := by
              by_cases hcle : c.val ≤ a₀.val
              · left
                have hpa0 : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points a₀ = limit := by
                  simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal]
                rw [← hpa0]
                exact (TripleSolution.points_strictMono _).monotone hcle
              · right
                have hpb0 : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points b₀ = target := by
                  simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal,
                    show ¬ b₀.val < a₀.val by omega, show b₀.val ≠ a₀.val by omega]
                rw [← hpb0]
                exact (TripleSolution.points_strictMono _).monotone (show b₀ ≤ c by change b₀.val ≤ c.val; omega)
            rw [hhit, hpa]
            exact ⟨Bool.noConfusion, fun hp => absurd hp (hno_band1 _ _ hba.1 hba.2 hzone)⟩
        · by_cases ha3 : a.val = b₀.val
          · have hpa : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points a = target := by
              have hea : a = b₀ := Fin.ext ha3
              subst hea
              simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal,
                show ¬ a.val < a₀.val by omega, show a.val ≠ a₀.val by omega]
            have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair a c = false := by
              dsimp only [TripleSolution.hitPair]
              split_ifs with h1 h2 h3 h4
              · exact absurd h1.1 hne
              · omega
              · omega
              · omega
              · rfl
            rw [hhit, hpa]
            exact ⟨Bool.noConfusion, fun hp => absurd hp (hno_target _)⟩
          · by_cases ha4 : a.val < c₀.val
            · have hpa : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points a =
                  target + ((bandPack plan2).pts.get ⟨a.val - b₀.val - 1, by omega⟩).toOrdinal := by
                simp [TripleSolution.points, TripleSolution.coords, ha0, ha1, ha2, ha3, ha4, TripleCoord.toOrdinal]
              have hba := bandPack_target_add_bounds plan2 ⟨a.val - b₀.val - 1, by omega⟩
              by_cases hc2 : b₀.val < c.val ∧ c.val < c₀.val
              · have hpc : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c =
                    target + ((bandPack plan2).pts.get ⟨c.val - b₀.val - 1, by omega⟩).toOrdinal := by
                  simp [TripleSolution.points, TripleSolution.coords, show ¬ c.val < a₀.val by omega,
                    show c.val ≠ a₀.val by omega, show ¬ c.val < b₀.val by omega,
                    show c.val ≠ b₀.val by omega, hc2.2, TripleCoord.toOrdinal]
                have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair a c =
                    hit (bandPack plan2) ⟨a.val - b₀.val - 1, by omega⟩ ⟨c.val - b₀.val - 1, by omega⟩ := by
                  dsimp only [TripleSolution.hitPair]
                  split_ifs with h1 h2 h3 h4
                  · exact absurd h1.1 hne
                  · omega
                  · omega
                  · rfl
                  · exfalso; exact h4 ⟨by omega, ha4, hc2.1, hc2.2⟩
                rw [hhit, hpa, hpc]
                exact (bandPack_pair_iff_target plan2 _ _).symm
              · have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair a c = false := by
                  dsimp only [TripleSolution.hitPair]
                  split_ifs with h1 h2 h3 h4
                  · exact absurd h1.1 hne
                  · omega
                  · omega
                  · omega
                  · rfl
                have hzone : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c ≤ target ∨
                    (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points c = triple := by
                  by_cases hcle : c.val ≤ b₀.val
                  · left
                    have hpb0 : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points b₀ = target := by
                      simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal,
                        show ¬ b₀.val < a₀.val by omega, show b₀.val ≠ a₀.val by omega]
                    rw [← hpb0]
                    exact (TripleSolution.points_strictMono _).monotone hcle
                  · right
                    have hceq : c = c₀ := Fin.ext (by omega)
                    subst hceq
                    simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal,
                      show ¬ c.val < a₀.val by omega, show c.val ≠ a₀.val by omega,
                      show ¬ c.val < b₀.val by omega, show c.val ≠ b₀.val by omega]
                rw [hhit, hpa]
                exact ⟨Bool.noConfusion, fun hp => absurd hp (hno_band2 _ _ hba.1 hba.2 hzone)⟩
            · have hpa : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).points a = triple := by
                simp [TripleSolution.points, TripleSolution.coords, ha0, ha1, ha2, ha3, ha4, TripleCoord.toOrdinal]
              have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair a c = false := by
                dsimp only [TripleSolution.hitPair]
                split_ifs with h1 h2 h3 h4
                · exact absurd h1.1 hne
                · omega
                · omega
                · omega
                · rfl
              rw [hhit, hpa]
              exact ⟨Bool.noConfusion, fun hp => absurd hp (hno_triple _ (TripleSolution.points_le_triple _ c))⟩

/-! ### 3.2 Truth evaluation, exact solver `solveTriple`, soundness, leastness, and completeness -/

/-- Exact computable truth evaluation of a native literal on a `TripleSolution n`. -/
def truthTriple {n : ℕ} (s : TripleSolution n) (lit : Literal n) : Bool :=
  decide (lit.pins.Pairwise (· < ·) ∧ lit.pins.length = lit.step + 1 ∧ 2 ≤ lit.step) &&
    match endp lit with
    | none => false
    | some (a, c) => s.hitPair a c

theorem truthTriple_iff_fact {n : ℕ} (s : TripleSolution n) (lit : Literal n) :
    truthTriple s lit = true ↔ Fact (lit.pins.map s.points) lit.step := by
  have hmono : StrictMono s.points := s.points_strictMono
  cases hlast : lit.pins.getLast? with
  | none =>
    have hnil : lit.pins = [] := List.getLast?_eq_none_iff.mp hlast
    have hend : endp lit = none := by simp [endp, hnil]
    simp only [truthTriple, hend, Bool.and_false, Bool.false_eq_true, false_iff, hnil, List.map_nil]
    intro hf
    cases hf
  | some c =>
    have hlastMap : (lit.pins.map s.points).getLast? = some (s.points c) := by
      rw [List.getLast?_map, hlast]; rfl
    rw [exact_through_triple (s.points_le_triple c) hlastMap]
    cases hhead : lit.pins.head? with
    | none =>
      have hnil : lit.pins = [] := List.head?_eq_none_iff.mp hhead
      simp [hnil] at hlast
    | some a =>
      have hend : endp lit = some (a, c) := (endp_iff lit a c).mpr ⟨hhead, hlast⟩
      have hheadMap : (lit.pins.map s.points).head? = some (s.points a) := by
        rw [List.head?_map, hhead]; rfl
      simp only [truthTriple, hend, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
        List.pairwise_map]
      have hpw_iff : lit.pins.Pairwise (fun x y => s.points x < s.points y) ↔
          lit.pins.Pairwise (· < ·) := by
        refine List.pairwise_iff_get.trans (Iff.trans ?_ List.pairwise_iff_get.symm)
        exact ⟨fun h i j hij => hmono.lt_iff_lt.mp (h i j hij),
          fun h i j hij => hmono (h i j hij)⟩
      rw [hpw_iff, s.hitPair_iff a c]
      constructor
      · rintro ⟨⟨hpw, hlen, hstep⟩, hp⟩
        exact ⟨hpw, hlen, hstep, s.points a, hheadMap, hp⟩
      · rintro ⟨hpw, hlen, hstep, a', ha', hp⟩
        rw [hheadMap] at ha'
        cases Option.some.inj ha'
        exact ⟨⟨hpw, hlen, hstep⟩, hp⟩

/-- Checks that every pair realized by `s` is forced by a positive literal in `ls`. -/
def checkSharedPairs {n : ℕ} (s : TripleSolution n) (ls : List (Literal n)) : Bool :=
  let pos := positives ls
  (List.finRange n).all (fun a =>
    (List.finRange n).all (fun c =>
      if s.hitPair a c then pos.any (fun p => decide (p.1 = a ∧ p.2 = c)) else true))

def checkTriple {n : ℕ} (s : TripleSolution n) (ls : List (Literal n)) : Bool :=
  checkSharedPairs s ls && ls.all (fun lit => truthTriple s lit == lit.sign)

/-- Exact executable signed least-chart solver for Candidate A's full native core `[0, 3C]`. -/
def solveTriple {n : ℕ} (ls : List (Literal n)) : Option (TripleSolution n) :=
  match findSharedHead ls with
  | none => (solve ls).map TripleSolution.below
  | some (a₀, b₀, c₀) =>
    if hab : a₀ < b₀ then
      if hbc : b₀ < c₀ then
        if hc : c₀.val + 1 = n then
          let ps := rawPairs ls
          let ps0 := ps.filter (fun p => decide (p.2 < a₀.val))
          let ps1 := ps.filter (fun p => decide (a₀.val < p.1 ∧ p.2 < b₀.val))
          let ps2 := ps.filter (fun p => decide (b₀.val < p.1 ∧ p.2 < c₀.val))
          let plan0 := parseForest a₀.val a₀.val ps0 0
          let plan1 := parseForest b₀.val (b₀.val - a₀.val - 1) ps1 (a₀.val + 1)
          let plan2 := parseForest c₀.val (c₀.val - b₀.val - 1) ps2 (b₀.val + 1)
          if w0 : a₀.val = (startPack plan0).pts.length then
            if w1 : b₀.val - a₀.val - 1 = (bandPack plan1).pts.length then
              if w2 : c₀.val - b₀.val - 1 = (bandPack plan2).pts.length then
                let s := TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2
                if checkTriple s ls then some s else none
              else none
            else none
          else none
        else none
      else none
    else none

theorem positives_pair_of_sat_triple {n : ℕ} {C : Chart triple n} {ls : List (Literal n)}
    (hsat : Satisfies C.points ls) {a c : Fin n} (hm : (a, c) ∈ positives ls) :
    PairThroughTriple (C.points a) (C.points c) ∧ a.val + 1 < c.val := by
  simp only [positives, List.mem_filterMap] at hm
  obtain ⟨lit, hlit, hres⟩ := hm
  split_ifs at hres with hsign
  · have hf : Fact (lit.pins.map C.points) lit.step := (hsat lit hlit).mpr hsign
    have ⟨hhead, hlast⟩ := (endp_iff lit a c).mp hres
    have hlastMap : (lit.pins.map C.points).getLast? = some (C.points c) := by
      rw [List.getLast?_map, hlast]; rfl
    have hheadMap : (lit.pins.map C.points).head? = some (C.points a) := by
      rw [List.head?_map, hhead]; rfl
    obtain ⟨hpw, hlen, hstep, a', ha', hp⟩ :=
      (exact_through_triple (C.cap c) hlastMap).mp hf
    rw [hheadMap] at ha'
    cases Option.some.inj ha'
    refine ⟨hp, ?_⟩
    rw [List.length_map] at hlen
    have hpw_fin : lit.pins.Pairwise (· < ·) := by
      rw [List.pairwise_map] at hpw
      exact List.pairwise_iff_get.mpr (fun i j hij =>
        C.inc.lt_iff_lt.mp (List.pairwise_iff_get.mp hpw i j hij))
    have hlen3 : 3 ≤ lit.pins.length := by omega
    match hpins : lit.pins with
    | [] => simp [hpins] at hlen3
    | [_] => simp [hpins] at hlen3
    | [_, _] => simp [hpins] at hlen3
    | x :: y :: z :: rest =>
      simp only [hpins, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hmem_c : c ∈ (z :: rest) := by
        have hlast' : (z :: rest).getLast? = some c := by
          simpa [hpins] using hlast
        exact List.mem_of_getLast? hlast'
      simp only [hpins, List.pairwise_cons] at hpw_fin
      have hxy : x < y := hpw_fin.1 y (by simp)
      have hyc : y < c := hpw_fin.2.1 c hmem_c
      have : x.val < y.val := hxy
      have : y.val < c.val := hyc
      omega

/-- Soundness of `solveTriple`: every returned solution satisfies all signed literals in `ls`
    as a strictly increasing chart in `[0, 3C]`. -/
theorem solveTriple_sound {n : ℕ} {ls : List (Literal n)} {s : TripleSolution n}
    (h : solveTriple ls = some s) :
    Satisfies s.points ls := by
  unfold solveTriple at h
  cases hsh : findSharedHead ls with
  | none =>
    rw [hsh] at h
    obtain ⟨s0, hs0, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (solve_sound hs0).2.2
  | some abc =>
    rcases abc with ⟨a₀, b₀, c₀⟩
    rw [hsh] at h
    dsimp only at h
    split_ifs at h with hab hbc hc w0 w1 w2 hchk
    cases Option.some.inj h
    simp only [checkTriple, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hchk
    intro lit hlit
    rw [← truthTriple_iff_fact, hchk.2 lit hlit]

private theorem checkSharedPairs_spec {n : ℕ} {s : TripleSolution n} {ls : List (Literal n)}
    (h : checkSharedPairs s ls = true) {a c : Fin n} (hhit : s.hitPair a c = true) :
    (a, c) ∈ positives ls := by
  simp only [checkSharedPairs, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h a c
  simp only [hhit, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨p1, p2⟩, hp, rfl, rfl⟩ := h1
  exact hp

private theorem below_least_against_triple {n : ℕ} {ls : List (Literal n)} {s0 : Solution n}
    (hs0 : solve ls = some s0) (C : Chart triple n) (hsat : Satisfies C.points ls) :
    ∀ i : Fin n, s0.points i ≤ C.points i := by
  -- Extract that every pair in `s0.plan` is in `positives ls`
  unfold solve at hs0
  dsimp only at hs0
  split_ifs at hs0 with hw hchk
  cases Option.some.inj hs0
  simp only [check, matchPairs, Bool.and_eq_true, List.all_eq_true] at hchk
  have hpairs_pos : ∀ p ∈ forestPairs 0 (parse ls),
      ∃ hp1 : p.1 < n, ∃ hp2 : p.2 < n, (⟨p.1, hp1⟩, ⟨p.2, hp2⟩) ∈ positives ls := by
    intro p hp
    have hb := forestPairs_bounds 0 (parse ls) p hp
    have hlen : (startPack (parse ls)).pts.length = forestSize (parse ls) :=
      allocForest_length none (parse ls)
    have hp1 : p.1 < n := by omega
    have hp2 : p.2 < n := by omega
    have hmem : ((startPack (parse ls)).pts[p.1]'(by omega),
        (startPack (parse ls)).pts[p.2]'(by omega)) ∈ (startPack (parse ls)).pairs := by
      have hlen' : (allocForest none (parse ls)).1.pts.length = forestSize (parse ls) :=
        allocForest_length none (parse ls)
      have := (allocForest_index_pair_iff none 0 (parse ls) p.1 p.2 (by omega) (by omega)).mpr
        (by simpa using hp)
      exact this
    have hany := hchk.1.2 _ hmem
    simp only [List.any_eq_true, decide_eq_true_eq] at hany
    obtain ⟨q, hq, hq1, hq2⟩ := hany
    have hmono := startPack_strictMono (parse ls)
    have hq1' : q.1.val = p.1 := by
      have hord1 : ((startPack (parse ls)).pts.get q.1).toOrdinal =
          ((startPack (parse ls)).pts.get ⟨p.1, by omega⟩).toOrdinal := by
        simpa [List.get_eq_getElem] using congrArg ScaleCoord.toOrdinal hq1
      exact congrArg Fin.val (hmono.injective hord1)
    have hq2' : q.2.val = p.2 := by
      have hord2 : ((startPack (parse ls)).pts.get q.2).toOrdinal =
          ((startPack (parse ls)).pts.get ⟨p.2, by omega⟩).toOrdinal := by
        simpa [List.get_eq_getElem] using congrArg ScaleCoord.toOrdinal hq2
      exact congrArg Fin.val (hmono.injective hord2)
    have hq_orig : (⟨p.1, hp1⟩, ⟨p.2, hp2⟩) ∈ positives ls := by
      simp only [positives, List.mem_filterMap] at hq ⊢
      obtain ⟨lit', hlit', hres'⟩ := hq
      obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hlit'
      refine ⟨lit, hlit, ?_⟩
      split_ifs at hres' with hs
      · have hs' : lit.sign = true := by simpa [resize] using hs
        rw [if_pos hs']
        have ⟨hh, hl⟩ := (endp_iff _ _ _).mp hres'
        simp only [resize, List.head?_map, List.getLast?_map] at hh hl
        obtain ⟨a, ha, hae⟩ := Option.map_eq_some_iff.mp hh
        obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp hl
        have ha_eq : a = ⟨p.1, hp1⟩ := Fin.ext (by
          have := congrArg Fin.val hae; simpa [Fin.cast] using this.trans hq1')
        have hc_eq : c = ⟨p.2, hp2⟩ := Fin.ext (by
          have := congrArg Fin.val hce; simpa [Fin.cast] using this.trans hq2')
        subst ha_eq; subst hc_eq
        exact (endp_iff lit _ _).mpr ⟨ha, hc⟩
    exact ⟨hp1, hp2, hq_orig⟩
  -- Find the boundary k = count of indices with C.points j < limit
  let belowIdx := (List.finRange n).filter (fun j => decide (C.points j < limit))
  let k := belowIdx.length
  have hk_le : k ≤ n := by
    have := List.length_filter_le (fun j : Fin n => decide (C.points j < limit)) (List.finRange n)
    simpa using this
  have hbelow_lt : ∀ j : Fin n, j.val < k ↔ C.points j < limit := by
    -- Since C.points is strictly increasing, the predicate C.points j < limit is downward closed
    have hdown : ∀ u v : Fin n, u ≤ v → C.points v < limit → C.points u < limit :=
      fun u v huv hv => (C.inc.monotone huv).trans_lt hv
    have hfilt : belowIdx = (List.finRange n).takeWhile (fun j => decide (C.points j < limit)) := by
      have haux : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
          l.filter (fun j => decide (C.points j < limit)) =
          l.takeWhile (fun j => decide (C.points j < limit)) := by
        intro l hpw
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.pairwise_cons] at hpw
          by_cases hx : C.points x < limit
          · simp [hx, ih hpw.2]
          · simp only [List.filter_cons, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte,
              List.takeWhile_cons]
            rw [List.filter_eq_nil_iff]
            intro y hy
            simp only [decide_eq_true_eq]
            intro hy_lt
            exact hx (hdown x y (le_of_lt (hpw.1 y hy)) hy_lt)
      exact haux (List.finRange n) (List.pairwise_lt_finRange n)
    have htake : belowIdx = (List.finRange n).take k := by
      have hprefix : belowIdx <+: List.finRange n := by
        rw [hfilt]; exact List.takeWhile_prefix _
      rcases hprefix with ⟨t, ht⟩
      have htake_eq : (belowIdx ++ t).take belowIdx.length = belowIdx := List.take_left
      rw [← ht]
      exact htake_eq.symm
    intro j
    constructor
    · intro hjk
      have hmem : j ∈ belowIdx := by
        rw [htake]
        rw [List.mem_iff_getElem]
        refine ⟨j.val, by simp [List.length_take]; omega, ?_⟩
        simp [List.getElem_take, List.getElem_finRange]
      simp only [belowIdx, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2
    · intro hjlt
      have hmem : j ∈ belowIdx := by
        simp [belowIdx, hjlt]
      rw [htake, List.mem_iff_getElem] at hmem
      obtain ⟨idx, hidx, heq⟩ := hmem
      simp only [List.getElem_take, List.getElem_finRange] at heq
      have hidx_eq : idx = j.val := congrArg Fin.val heq
      rw [List.length_take, List.length_finRange] at hidx
      omega
  -- No pair in `forestPairs 0 (parse ls)` crosses `k`
  have hno_cross : ∀ p ∈ forestPairs 0 (parse ls), ¬ (p.1 < k ∧ k ≤ p.2) := by
    intro p hp ⟨h1, h2⟩
    obtain ⟨hp1, hp2, hmem⟩ := hpairs_pos p hp
    have hP := (positives_pair_of_sat_triple hsat hmem).1
    have hlt1 : C.points ⟨p.1, hp1⟩ < limit := (hbelow_lt ⟨p.1, hp1⟩).mp h1
    have hge2 : limit ≤ C.points ⟨p.2, hp2⟩ := by
      have hnot : ¬ (⟨p.2, hp2⟩ : Fin n).val < k := by dsimp; omega
      exact le_of_not_gt (mt (hbelow_lt ⟨p.2, hp2⟩).mpr hnot)
    rcases pairThroughTriple_no_cross_limit hP with h | h
    · exact (h.trans_le hge2).false
    · exact (hlt1.trans_le h).false
  -- Split `parse ls` at `k`
  have hfsz : forestSize (parse ls) = n := by
    have h1 : (startPack (parse ls)).pts.length = forestSize (parse ls) :=
      allocForest_length none (parse ls)
    omega
  obtain ⟨ts1, ts2, hplan_eq, hsz1⟩ :=
    split_forest_at_boundary (parse ls) 0 k (Nat.zero_le k) (by omega) hno_cross
  simp only [Nat.zero_add] at hsz1
  intro i
  by_cases hik : i.val < k
  · -- Zone < k: apply `allocForest_le_real none 0 ts1`
    let fC : ℕ → O := fun m => if hm : m < n then C.points ⟨m, hm⟩ else 0
    have hle_ts1 := (allocForest_le_real none (f := fC) 0 ts1
      (fun a b _ hab hb => by
        simp only [fC, show a < n by omega, show b < n by omega, ↓reduceDIte]
        exact C.inc (show (⟨a, _⟩ : Fin n) < ⟨b, _⟩ from hab))
      (fun p hp => by
        have hp_all : p ∈ forestPairs 0 (parse ls) := by
          rw [hplan_eq, forestPairs_append]
          exact List.mem_append_left _ hp
        obtain ⟨hp1, hp2, hmem⟩ := hpairs_pos p hp_all
        have hP := (positives_pair_of_sat_triple hsat hmem).1
        have hb := forestPairs_bounds 0 ts1 p hp
        have hlt2 : C.points ⟨p.2, hp2⟩ < limit := (hbelow_lt ⟨p.2, hp2⟩).mp (by dsimp; omega)
        simp only [fC, hp1, hp2, ↓reduceDIte]
        exact (pairThroughTriple_lt_limit_iff hlt2).mp hP)
      (fun _ => trivial)).1 i.val (by rw [allocForest_length]; omega)
    have hpts_eq : ((startPack (parse ls)).pts.get (Fin.cast hw i)).toOrdinal =
        ((allocForest none ts1).1.pts[i.val]'(by rw [allocForest_length]; omega)).toOrdinal := by
      have hlen1 : (allocForest none ts1).1.pts.length = k := by
        rw [allocForest_length, hsz1]
      have hlen_all : (allocForest none (parse ls)).1.pts.length = n := by
        rw [allocForest_length, hfsz]
      have happ := allocForest_append_pts none ts1 ts2
      change ((allocForest none (parse ls)).1.pts[i.val]'(by omega)).toOrdinal = _
      congr 1
      have hget : (allocForest none (ts1 ++ ts2)).1.pts[i.val]'(by rw [← hplan_eq]; omega) =
          (allocForest none ts1).1.pts[i.val]'(by omega) := by
        simp only [happ]
        exact List.getElem_append_left (by omega)
      simpa [hplan_eq] using hget
    change ((startPack (parse ls)).pts.get (Fin.cast hw i)).toOrdinal ≤ C.points i
    rw [hpts_eq]
    simpa [fC, i.isLt] using hle_ts1
  · -- Zone ≥ k: `s0.points i < limit ≤ C.points i`
    have hlt : ({ plan := parse ls, width := hw } : Solution n).points i < limit :=
      startPack_lt_limit (parse ls) _
    have hge : limit ≤ C.points i := le_of_not_gt (mt (hbelow_lt i).mpr hik)
    exact le_of_lt (hlt.trans_le hge)

/-- Pointwise leastness of `solveTriple`: every accepted solution is pointwise `≤` EVERY
    native chart in `[0, 3C]` satisfying the same signed literals `ls`. -/
theorem solveTriple_least {n : ℕ} {ls : List (Literal n)} {s : TripleSolution n}
    (h : solveTriple ls = some s) (C : Chart triple n) (hsat : Satisfies C.points ls) :
    ∀ i : Fin n, s.points i ≤ C.points i := by
  unfold solveTriple at h
  cases hsh : findSharedHead ls with
  | none =>
    rw [hsh] at h
    obtain ⟨s0, hs0, rfl⟩ := Option.map_eq_some_iff.mp h
    exact below_least_against_triple hs0 C hsat
  | some abc =>
    rcases abc with ⟨a₀, b₀, c₀⟩
    rw [hsh] at h
    dsimp only at h
    split_ifs at h with hab hbc hc w0 w1 w2 hchk
    cases Option.some.inj h
    simp only [checkTriple, Bool.and_eq_true] at hchk
    have hpos_of_hit : ∀ a c : Fin n,
        (TripleSolution.shared a₀ b₀ c₀ hab hbc hc
          (parseForest a₀.val a₀.val ((rawPairs ls).filter (fun p => decide (p.2 < a₀.val))) 0)
          (parseForest b₀.val (b₀.val - a₀.val - 1) ((rawPairs ls).filter (fun p => decide (a₀.val < p.1 ∧ p.2 < b₀.val))) (a₀.val + 1))
          (parseForest c₀.val (c₀.val - b₀.val - 1) ((rawPairs ls).filter (fun p => decide (b₀.val < p.1 ∧ p.2 < c₀.val))) (b₀.val + 1))
          w0 w1 w2).hitPair a c = true → (a, c) ∈ positives ls :=
      fun a c hh => checkSharedPairs_spec hchk.1 hh
    -- Pin down C.points at a₀, b₀, c₀
    obtain ⟨hab_pos, hac_pos, _⟩ := findSharedHead_some hsh
    have hPab := (positives_pair_of_sat_triple hsat hab_pos).1
    have hPac := (positives_pair_of_sat_triple hsat hac_pos).1
    have hCbc : C.points b₀ < C.points c₀ := C.inc hbc
    obtain ⟨hCa0, hCb0, hCc0⟩ := pairThroughTriple_shared_head_unique hPab hPac hCbc
    set plan0 := parseForest a₀.val a₀.val ((rawPairs ls).filter (fun p => decide (p.2 < a₀.val))) 0
    set plan1 := parseForest b₀.val (b₀.val - a₀.val - 1) ((rawPairs ls).filter (fun p => decide (a₀.val < p.1 ∧ p.2 < b₀.val))) (a₀.val + 1)
    set plan2 := parseForest c₀.val (c₀.val - b₀.val - 1) ((rawPairs ls).filter (fun p => decide (b₀.val < p.1 ∧ p.2 < c₀.val))) (b₀.val + 1)
    have hlen0 : (allocForest none plan0).1.pts.length = forestSize plan0 := allocForest_length none plan0
    have hlen1 : (allocForest (some ScaleCoord.zero) plan1).1.pts.length = forestSize plan1 :=
      allocForest_length (some ScaleCoord.zero) plan1
    have hlen2 : (allocForest (some ScaleCoord.zero) plan2).1.pts.length = forestSize plan2 :=
      allocForest_length (some ScaleCoord.zero) plan2
    have hw0' : a₀.val = (allocForest none plan0).1.pts.length := w0
    have hw1' : b₀.val - a₀.val - 1 = (allocForest (some ScaleCoord.zero) plan1).1.pts.length := w1
    have hw2' : c₀.val - b₀.val - 1 = (allocForest (some ScaleCoord.zero) plan2).1.pts.length := w2
    have hfsz0 : forestSize plan0 = a₀.val := by omega
    have hfsz1 : forestSize plan1 = b₀.val - a₀.val - 1 := by omega
    have hfsz2 : forestSize plan2 = c₀.val - b₀.val - 1 := by omega
    intro i
    by_cases hi0 : i.val < a₀.val
    · -- Zone 0: `[0, a₀)`
      let f0 : ℕ → O := fun m => if hm : m < n then C.points ⟨m, hm⟩ else 0
      have hle0 := (allocForest_le_real none (f := f0) 0 plan0
        (fun u v _ huv hv => by
          simp only [f0, show u < n by omega, show v < n by omega, ↓reduceDIte]
          exact C.inc (show (⟨u, _⟩ : Fin n) < ⟨v, _⟩ from huv))
        (fun p hp => by
          have hb := forestPairs_bounds 0 plan0 p hp
          have hp1 : p.1 < n := by omega
          have hp2 : p.2 < n := by omega
          have hmem_pack : ((startPack plan0).pts[p.1]'(by omega),
              (startPack plan0).pts[p.2]'(by omega)) ∈ (startPack plan0).pairs :=
            (allocForest_index_pair_iff none 0 plan0 p.1 p.2 (by omega) (by omega)).mpr (by simpa using hp)
          have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair
              ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ = true := by
            dsimp only [TripleSolution.hitPair]
            split_ifs with h1 h2
            · exfalso; rcases h1 with ⟨heq, _⟩; have hfv := congrArg Fin.val heq; dsimp at hfv; omega
            · simpa [hit, List.get_eq_getElem] using hmem_pack
            all_goals exact absurd ⟨show (⟨p.1, hp1⟩ : Fin n).val < a₀.val by dsimp; omega,
              show (⟨p.2, hp2⟩ : Fin n).val < a₀.val by dsimp; omega⟩ h2
          have hP := (positives_pair_of_sat_triple hsat (hpos_of_hit _ _ hhit)).1
          have hlt2 : C.points ⟨p.2, hp2⟩ < limit := hCa0 ▸ C.inc (show (⟨p.2, hp2⟩ : Fin n) < a₀ by
            change p.2 < a₀.val; omega)
          simp only [f0, hp1, hp2, ↓reduceDIte]
          exact (pairThroughTriple_lt_limit_iff hlt2).mp hP)
        (fun _ => trivial)).1 i.val (by omega)
      simp only [TripleSolution.points, TripleSolution.coords, hi0, ↓reduceDIte, TripleCoord.toOrdinal,
        List.get_eq_getElem]
      simpa [f0, i.isLt, startPack, plan0] using hle0
    · by_cases hi1 : i.val = a₀.val
      · have heq : i = a₀ := Fin.ext hi1
        subst heq
        simp [TripleSolution.points, TripleSolution.coords, TripleCoord.toOrdinal, hCa0]
      · by_cases hi2 : i.val < b₀.val
        · -- Zone 1: `(a₀, b₀)` shifted by `limit`
          let f1 : ℕ → O := fun m => if hm : m < n then C.points ⟨m, hm⟩ - limit else 0
          have hadd1 : ∀ m (hm : m < n), a₀.val < m → limit + f1 m = C.points ⟨m, hm⟩ := by
            intro m hm ham
            simp only [f1, hm, ↓reduceDIte]
            have hle : limit ≤ C.points ⟨m, hm⟩ := le_of_lt (hCa0 ▸ C.inc (show a₀ < ⟨m, hm⟩ from ham))
            exact Ordinal.add_sub_cancel_of_le hle
          have hpos1 : ∀ m (hm : m < n), a₀.val < m → 0 < f1 m := by
            intro m hm ham
            have hlt : limit < C.points ⟨m, hm⟩ := hCa0 ▸ C.inc (show a₀ < ⟨m, hm⟩ from ham)
            rw [← hadd1 m hm ham] at hlt
            by_contra h0
            have heq0 : f1 m = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
            rw [heq0, add_zero] at hlt
            exact hlt.false
          have hle1 := (allocForest_le_real (some ScaleCoord.zero) (f := f1) (a₀.val + 1) plan1
            (fun u v hu huv hv => by
              have hu_n : u < n := by omega
              have hv_n : v < n := by omega
              have hlt : limit + f1 u < limit + f1 v := by
                rw [hadd1 u hu_n (by omega), hadd1 v hv_n (by omega)]
                exact C.inc (show (⟨u, hu_n⟩ : Fin n) < ⟨v, hv_n⟩ from huv)
              exact (add_lt_add_iff_left limit).mp hlt)
            (fun p hp => by
              have hb := forestPairs_bounds (a₀.val + 1) plan1 p hp
              have hp1 : p.1 < n := by omega
              have hp2 : p.2 < n := by omega
              have hmem_pack : ((bandPack plan1).pts[p.1 - (a₀.val + 1)]'(by omega),
                  (bandPack plan1).pts[p.2 - (a₀.val + 1)]'(by omega)) ∈ (bandPack plan1).pairs :=
                (allocForest_index_pair_iff (some ScaleCoord.zero) (a₀.val + 1) plan1
                  (p.1 - (a₀.val + 1)) (p.2 - (a₀.val + 1)) (by omega) (by omega)).mpr (by
                    have e1 : a₀.val + 1 + (p.1 - (a₀.val + 1)) = p.1 := by omega
                    have e2 : a₀.val + 1 + (p.2 - (a₀.val + 1)) = p.2 := by omega
                    rwa [e1, e2])
              have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair
                  ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ = true := by
                dsimp only [TripleSolution.hitPair]
                split_ifs with h1 h2 h3
                · exfalso; rcases h1 with ⟨heq, _⟩; have hfv := congrArg Fin.val heq; dsimp at hfv; omega
                · omega
                · have e1 : p.1 - a₀.val - 1 = p.1 - (a₀.val + 1) := by omega
                  have e2 : p.2 - a₀.val - 1 = p.2 - (a₀.val + 1) := by omega
                  simpa [hit, List.get_eq_getElem, e1, e2] using hmem_pack
                all_goals exact absurd ⟨show a₀.val < (⟨p.1, hp1⟩ : Fin n).val by dsimp; omega,
                  show (⟨p.1, hp1⟩ : Fin n).val < b₀.val by dsimp; omega,
                  show a₀.val < (⟨p.2, hp2⟩ : Fin n).val by dsimp; omega,
                  show (⟨p.2, hp2⟩ : Fin n).val < b₀.val by dsimp; omega⟩ h3
              have hP := (positives_pair_of_sat_triple hsat (hpos_of_hit _ _ hhit)).1
              have hne : C.points ⟨p.1, hp1⟩ ≠ limit := by
                have hlt_a : C.points a₀ < C.points ⟨p.1, hp1⟩ :=
                  C.inc (show a₀ < (⟨p.1, hp1⟩ : Fin n) by change a₀.val < p.1; omega)
                rw [hCa0] at hlt_a
                exact hlt_a.ne'
              have hPa : PairAtSomeScale (C.points ⟨p.1, hp1⟩) (C.points ⟨p.2, hp2⟩) := by
                rcases hP with p' | ⟨heq, _⟩ | ⟨heq, _⟩
                · exact p'
                · exact absurd heq hne
                · exact absurd heq hne
              rw [← hadd1 p.1 hp1 (by omega), ← hadd1 p.2 hp2 (by omega)] at hPa
              exact pairAtSomeScale_limit_add_iff.mp hPa)
            (fun _ => by
              change ScaleCoord.zero.toOrdinal < f1 (a₀.val + 1)
              simpa [ScaleCoord.toOrdinal, ScaleCoord.zero, ScaleCoord.evalScales] using
                hpos1 (a₀.val + 1) (by omega) (by omega))).1
            (i.val - a₀.val - 1) (by omega)
          simp only [TripleSolution.points, TripleSolution.coords, hi0, hi1, hi2, ↓reduceDIte,
            TripleCoord.toOrdinal, List.get_eq_getElem]
          have heq_idx : a₀.val + 1 + (i.val - a₀.val - 1) = i.val := by omega
          rw [heq_idx] at hle1
          calc limit + ((bandPack plan1).pts[i.val - a₀.val - 1]'(by omega)).toOrdinal
              ≤ limit + f1 i.val := add_le_add le_rfl hle1
            _ = C.points i := hadd1 i.val i.isLt (by omega)
        · by_cases hi3 : i.val = b₀.val
          · have heq : i = b₀ := Fin.ext hi3
            simp only [TripleSolution.points, TripleSolution.coords, hi0, hi1, hi2, ↓reduceDIte]
            simp only [hi3, ↓reduceDIte, TripleCoord.toOrdinal]
            rw [heq, hCb0]
          · by_cases hi4 : i.val < c₀.val
            · -- Zone 2: `(b₀, c₀)` shifted by `target`
              let f2 : ℕ → O := fun m => if hm : m < n then C.points ⟨m, hm⟩ - target else 0
              have hadd2 : ∀ m (hm : m < n), b₀.val < m → target + f2 m = C.points ⟨m, hm⟩ := by
                intro m hm hbm
                simp only [f2, hm, ↓reduceDIte]
                have hle : target ≤ C.points ⟨m, hm⟩ := le_of_lt (hCb0 ▸ C.inc (show b₀ < ⟨m, hm⟩ from hbm))
                exact Ordinal.add_sub_cancel_of_le hle
              have hpos2 : ∀ m (hm : m < n), b₀.val < m → 0 < f2 m := by
                intro m hm hbm
                have hlt : target < C.points ⟨m, hm⟩ := hCb0 ▸ C.inc (show b₀ < ⟨m, hm⟩ from hbm)
                rw [← hadd2 m hm hbm] at hlt
                by_contra h0
                have heq0 : f2 m = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
                rw [heq0, add_zero] at hlt
                exact hlt.false
              have hle2 := (allocForest_le_real (some ScaleCoord.zero) (f := f2) (b₀.val + 1) plan2
                (fun u v hu huv hv => by
                  have hu_n : u < n := by omega
                  have hv_n : v < n := by omega
                  have hlt : target + f2 u < target + f2 v := by
                    rw [hadd2 u hu_n (by omega), hadd2 v hv_n (by omega)]
                    exact C.inc (show (⟨u, hu_n⟩ : Fin n) < ⟨v, hv_n⟩ from huv)
                  exact (add_lt_add_iff_left target).mp hlt)
                (fun p hp => by
                  have hb := forestPairs_bounds (b₀.val + 1) plan2 p hp
                  have hp1 : p.1 < n := by omega
                  have hp2 : p.2 < n := by omega
                  have hmem_pack : ((bandPack plan2).pts[p.1 - (b₀.val + 1)]'(by omega),
                      (bandPack plan2).pts[p.2 - (b₀.val + 1)]'(by omega)) ∈ (bandPack plan2).pairs :=
                    (allocForest_index_pair_iff (some ScaleCoord.zero) (b₀.val + 1) plan2
                      (p.1 - (b₀.val + 1)) (p.2 - (b₀.val + 1)) (by omega) (by omega)).mpr (by
                        have e1 : b₀.val + 1 + (p.1 - (b₀.val + 1)) = p.1 := by omega
                        have e2 : b₀.val + 1 + (p.2 - (b₀.val + 1)) = p.2 := by omega
                        rwa [e1, e2])
                  have hhit : (TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2).hitPair
                      ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ = true := by
                    dsimp only [TripleSolution.hitPair]
                    split_ifs with h1 h2 h3 h4
                    · exfalso; rcases h1 with ⟨heq, _⟩; have hfv := congrArg Fin.val heq; dsimp at hfv; omega
                    · omega
                    · omega
                    · have e1 : p.1 - b₀.val - 1 = p.1 - (b₀.val + 1) := by omega
                      have e2 : p.2 - b₀.val - 1 = p.2 - (b₀.val + 1) := by omega
                      simpa [hit, List.get_eq_getElem, e1, e2] using hmem_pack
                    · exact absurd ⟨show b₀.val < (⟨p.1, hp1⟩ : Fin n).val by dsimp; omega,
                        show (⟨p.1, hp1⟩ : Fin n).val < c₀.val by dsimp; omega,
                        show b₀.val < (⟨p.2, hp2⟩ : Fin n).val by dsimp; omega,
                        show (⟨p.2, hp2⟩ : Fin n).val < c₀.val by dsimp; omega⟩ h4
                  have hP := (positives_pair_of_sat_triple hsat (hpos_of_hit _ _ hhit)).1
                  have hne : C.points ⟨p.1, hp1⟩ ≠ limit := by
                    have hlt_b : C.points b₀ < C.points ⟨p.1, hp1⟩ :=
                      C.inc (show b₀ < (⟨p.1, hp1⟩ : Fin n) by change b₀.val < p.1; omega)
                    rw [hCb0] at hlt_b
                    exact (source_lt.trans hlt_b).ne'
                  have hPa : PairAtSomeScale (C.points ⟨p.1, hp1⟩) (C.points ⟨p.2, hp2⟩) := by
                    rcases hP with p' | ⟨heq, _⟩ | ⟨heq, _⟩
                    · exact p'
                    · exact absurd heq hne
                    · exact absurd heq hne
                  rw [← hadd2 p.1 hp1 (by omega), ← hadd2 p.2 hp2 (by omega)] at hPa
                  exact pairAtSomeScale_target_add_iff.mp hPa)
                (fun _ => by
                  change ScaleCoord.zero.toOrdinal < f2 (b₀.val + 1)
                  simpa [ScaleCoord.toOrdinal, ScaleCoord.zero, ScaleCoord.evalScales] using
                    hpos2 (b₀.val + 1) (by omega) (by omega))).1
                (i.val - b₀.val - 1) (by omega)
              simp only [TripleSolution.points, TripleSolution.coords, hi0, hi1, hi2, hi3, hi4, ↓reduceDIte,
                TripleCoord.toOrdinal, List.get_eq_getElem]
              have heq_idx : b₀.val + 1 + (i.val - b₀.val - 1) = i.val := by omega
              rw [heq_idx] at hle2
              calc target + ((bandPack plan2).pts[i.val - b₀.val - 1]'(by omega)).toOrdinal
                  ≤ target + f2 i.val := add_le_add le_rfl hle2
                _ = C.points i := hadd2 i.val i.isLt (by omega)
            · -- Pin c₀: `triple = C.points c₀`
              have heq : i = c₀ := Fin.ext (by omega)
              simp only [TripleSolution.points, TripleSolution.coords, hi0, hi1, hi2, hi3, hi4, ↓reduceDIte,
                TripleCoord.toOrdinal]
              rw [heq, hCc0]

/-- Uniqueness of pointwise-least charts in `[0, 3C]`. -/
theorem solveTriple_unique_least {n : ℕ} {ls : List (Literal n)} {s : TripleSolution n}
    (h : solveTriple ls = some s) {C : Chart triple n}
    (hsat : Satisfies C.points ls)
    (hleast : ∀ D : Chart triple n, Satisfies D.points ls → ∀ i, C.points i ≤ D.points i) :
    ∀ i : Fin n, C.points i = s.points i := by
  intro i
  exact le_antisymm (hleast s.toChart (solveTriple_sound h) i) (solveTriple_least h C hsat i)

private theorem solveTriple_exists_of_sat {n : ℕ} {ls : List (Literal n)}
    (C : Chart triple n) (hsat : Satisfies C.points ls) :
    (solveTriple ls).isSome = true := by
  unfold solveTriple
  cases hsh : findSharedHead ls with
  | none =>
    rw [Option.isSome_map]
    -- Show `rawPairs ls` is well-formed (laminar & endpoint-disjoint) since there is no shared head
    have hwf : Wf (rawPairs ls) 0 n := by
      refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
      · simp only [rawPairs, List.mem_map] at hp
        obtain ⟨⟨a, c⟩, hac, rfl⟩ := hp
        have ⟨_, hgap⟩ := positives_pair_of_sat_triple hsat hac
        exact ⟨Nat.zero_le _, hgap, c.isLt⟩
      · simp only [rawPairs, List.mem_map] at hp hq
        obtain ⟨⟨a, c⟩, hac, rfl⟩ := hp
        obtain ⟨⟨b, d⟩, hbd, rfl⟩ := hq
        have hP := (positives_pair_of_sat_triple hsat hac).1
        have hQ := (positives_pair_of_sat_triple hsat hbd).1
        rcases pairThroughTriple_laminar_or_shared hP hQ with
          ⟨h1, h2⟩ | ⟨h1, h2, ⟨hc1, hd1⟩ | ⟨hc1, hd1⟩⟩ | h1 | h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ea : a = b := C.inc.injective h1
          have ec : c = d := C.inc.injective h2
          subst ea; subst ec; exact Or.inl rfl
        · have ea : a = b := C.inc.injective (h1.trans h2.symm)
          subst ea
          have hcd : c < d := C.inc.lt_iff_lt.mp (by rw [hc1, hd1]; exact target_lt_triple)
          exact absurd (findSharedHead_none hsh (a, c) hac (a, d) hbd rfl) hcd.ne
        · have ea : a = b := C.inc.injective (h1.trans h2.symm)
          subst ea
          have hdc : d < c := C.inc.lt_iff_lt.mp (by rw [hc1, hd1]; exact target_lt_triple)
          exact absurd (findSharedHead_none hsh (a, d) hbd (a, c) hac rfl) hdc.ne
        · exact Or.inr (Or.inl (C.inc.lt_iff_lt.mp h1))
        · exact Or.inr (Or.inr (Or.inl (C.inc.lt_iff_lt.mp h2)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨C.inc.lt_iff_lt.mp h1, C.inc.lt_iff_lt.mp h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨C.inc.lt_iff_lt.mp h1, C.inc.lt_iff_lt.mp h2⟩)))
    have hspec := parseForest_spec n n (rawPairs ls) 0 hwf (Nat.zero_le n) (by omega)
    have hlen : (startPack (parse ls)).pts.length = n := by
      change (allocForest none (parseForest n n (rawPairs ls) 0)).1.pts.length = n
      rw [allocForest_length, hspec.1]; omega
    have hlen' : (allocForest none (parse ls)).1.pts.length = n := hlen
    -- Build a ChartLtLimit n from `startPack (parse ls)` and show it satisfies `ls`
    let f : Fin n → O := fun i => ((startPack (parse ls)).pts.get ⟨i.val, by omega⟩).toOrdinal
    have hf_mono : StrictMono f := fun i j hij =>
      startPack_strictMono (parse ls) (show (⟨i.val, _⟩ : Fin _) < ⟨j.val, _⟩ from hij)
    have hf_cap : ∀ i, f i < limit := fun i => startPack_lt_limit (parse ls) _
    have hf_pair : ∀ a c : Fin n, PairAtSomeScale (f a) (f c) ↔ (a, c) ∈ positives ls := by
      intro a c
      have h1 := allocForest_pair_iff none (parse ls)
        (List.get_mem _ ⟨a.val, by omega⟩) (List.get_mem _ ⟨c.val, by omega⟩)
      have h2 := allocForest_index_pair_iff none 0 (parse ls) a.val c.val (by omega) (by omega)
      simp only [List.get_eq_getElem, Nat.zero_add] at h1 h2
      rw [show f a = ((allocForest none (parse ls)).1.pts[a.val]'(by omega)).toOrdinal by
            simp [f, startPack, List.get_eq_getElem],
          show f c = ((allocForest none (parse ls)).1.pts[c.val]'(by omega)).toOrdinal by
            simp [f, startPack, List.get_eq_getElem]]
      rw [h1, h2]
      change (a.val, c.val) ∈ forestPairs 0 (parseForest n n (rawPairs ls) 0) ↔ _
      rw [hspec.2]
      simp only [rawPairs, List.mem_map]
      constructor
      · rintro ⟨⟨a', c'⟩, hm, heq⟩
        have ha' : a' = a := Fin.ext (congrArg Prod.fst heq)
        have hc' : c' = c := Fin.ext (congrArg Prod.snd heq)
        subst ha'; subst hc'; exact hm
      · intro hm; exact ⟨(a, c), hm, rfl⟩
    have hf_sat : Satisfies f ls := by
      intro lit hlit
      cases hlast : lit.pins.getLast? with
      | none =>
        have hnil : lit.pins = [] := List.getLast?_eq_none_iff.mp hlast
        constructor
        · intro hf'; rw [hnil, List.map_nil] at hf'; cases hf'
        · intro hsign
          have hcf := (hsat lit hlit).mpr hsign
          rw [hnil, List.map_nil] at hcf; cases hcf
      | some c =>
        have hlastF : (lit.pins.map f).getLast? = some (f c) := by rw [List.getLast?_map, hlast]; rfl
        have hlastC : (lit.pins.map C.points).getLast? = some (C.points c) := by
          rw [List.getLast?_map, hlast]; rfl
        rw [exact_below_limit (hf_cap c) hlastF]
        constructor
        · rintro ⟨hpw, hlen_lit, hstep, a', ha', hp⟩
          cases hhead : lit.pins.head? with
          | none =>
            have hnil : lit.pins = [] := List.head?_eq_none_iff.mp hhead
            simp [hnil] at hlast
          | some a =>
            have hheadF : (lit.pins.map f).head? = some (f a) := by rw [List.head?_map, hhead]; rfl
            rw [hheadF] at ha'; cases Option.some.inj ha'
            have hpos : (a, c) ∈ positives ls := (hf_pair a c).mp hp
            have hP := (positives_pair_of_sat_triple hsat hpos).1
            have hpw_C : (lit.pins.map C.points).Pairwise (· < ·) := by
              rw [List.pairwise_map] at hpw ⊢
              exact List.pairwise_iff_get.mpr (fun i j hij =>
                C.inc (hf_mono.lt_iff_lt.mp (List.pairwise_iff_get.mp hpw i j hij)))
            have hheadC : (lit.pins.map C.points).head? = some (C.points a) := by
              rw [List.head?_map, hhead]; rfl
            have hcf : Fact (lit.pins.map C.points) lit.step :=
              (exact_through_triple (C.cap c) hlastC).mpr
                ⟨hpw_C, by simpa using hlen_lit, hstep, C.points a, hheadC, hP⟩
            exact (hsat lit hlit).mp hcf
        · intro hsign
          have hcf := (hsat lit hlit).mpr hsign
          obtain ⟨hpw, hlen_lit, hstep, a', ha', _⟩ :=
            (exact_through_triple (C.cap c) hlastC).mp hcf
          cases hhead : lit.pins.head? with
          | none =>
            have hnil : lit.pins = [] := List.head?_eq_none_iff.mp hhead
            simp [hnil] at hlast
          | some a =>
            have hpos : (a, c) ∈ positives ls := by
              simp only [positives, List.mem_filterMap]
              exact ⟨lit, hlit, by rw [if_pos hsign]; exact (endp_iff lit a c).mpr ⟨hhead, hlast⟩⟩
            have hpw_F : (lit.pins.map f).Pairwise (· < ·) := by
              rw [List.pairwise_map] at hpw ⊢
              exact List.pairwise_iff_get.mpr (fun i j hij =>
                hf_mono (C.inc.lt_iff_lt.mp (List.pairwise_iff_get.mp hpw i j hij)))
            have hheadF : (lit.pins.map f).head? = some (f a) := by rw [List.head?_map, hhead]; rfl
            exact ⟨hpw_F, by simpa using hlen_lit, hstep, f a, hheadF, (hf_pair a c).mpr hpos⟩
    have hnot_none : solve ls ≠ none := fun hnone =>
      (solve_none_iff ls).mp hnone ⟨⟨f, hf_mono, hf_cap⟩, hf_sat⟩
    cases hs : solve ls with
    | none => exact absurd hs hnot_none
    | some _ => rfl
  | some abc =>
    rcases abc with ⟨a₀, b₀, c₀⟩
    obtain ⟨hab_pos, hac_pos, hbc⟩ := findSharedHead_some hsh
    have hPab := (positives_pair_of_sat_triple hsat hab_pos).1
    have hPac := (positives_pair_of_sat_triple hsat hac_pos).1
    have hCbc : C.points b₀ < C.points c₀ := C.inc hbc
    obtain ⟨hCa0, hCb0, hCc0⟩ := pairThroughTriple_shared_head_unique hPab hPac hCbc
    have hab : a₀ < b₀ := C.inc.lt_iff_lt.mp (by rw [hCa0, hCb0]; exact source_lt)
    have hc : c₀.val + 1 = n := by
      by_contra hne
      have hlt : c₀.val + 1 < n := by omega
      let d : Fin n := ⟨c₀.val + 1, hlt⟩
      have hcd : c₀ < d := show c₀.val < c₀.val + 1 by omega
      have hgt : triple < C.points d := hCc0.ge.trans_lt (C.inc hcd)
      exact (hgt.trans_le (C.cap d)).false
    -- Every positive pair other than (a₀, b₀) and (a₀, c₀) lies strictly in Zone 0, 1, or 2
    have hzone_pos : ∀ a c : Fin n, (a, c) ∈ positives ls →
        (a = a₀ ∧ (c = b₀ ∨ c = c₀)) ∨
        c.val < a₀.val ∨
        (a₀.val < a.val ∧ c.val < b₀.val) ∨
        (b₀.val < a.val ∧ c.val < c₀.val) := by
      intro a c hac
      have ⟨hP, hgap⟩ := positives_pair_of_sat_triple hsat hac
      rcases hP with p | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases pairAtSomeScale_avoid_limit p with hlt | hgt
        · right; left
          exact C.inc.lt_iff_lt.mp (hCa0.symm ▸ hlt)
        · rcases pairAtSomeScale_avoid_target p with hlt2 | hgt2
          · right; right; left
            exact ⟨C.inc.lt_iff_lt.mp (hCa0.symm ▸ hgt), C.inc.lt_iff_lt.mp (hCb0.symm ▸ hlt2)⟩
          · right; right; right
            rcases pairAtSomeScale_avoid_triple p with hlt3 | hgt3
            · exact ⟨C.inc.lt_iff_lt.mp (hCb0.symm ▸ hgt2), C.inc.lt_iff_lt.mp (hCc0.symm ▸ hlt3)⟩
            · exact ((C.cap a).trans_lt hgt3).false.elim
      · left; exact ⟨C.inc.injective (h1.trans hCa0.symm), Or.inl (C.inc.injective (h2.trans hCb0.symm))⟩
      · left; exact ⟨C.inc.injective (h1.trans hCa0.symm), Or.inr (C.inc.injective (h2.trans hCc0.symm))⟩
    -- Helper: any subset of `rawPairs ls` whose endpoints are in `(lo, hi)` and are `PairAtSomeScale` is `Wf`
    have hwf_sub : ∀ (lo hi : ℕ) (ps' : RawPairs),
        (∀ p ∈ ps', p ∈ rawPairs ls ∧ lo ≤ p.1 ∧ p.2 < hi ∧
          ∃ hp1 : p.1 < n, ∃ hp2 : p.2 < n, PairAtSomeScale (C.points ⟨p.1, hp1⟩) (C.points ⟨p.2, hp2⟩)) →
        Wf ps' lo hi := by
      intro lo hi ps' hsub
      refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
      · obtain ⟨hmem, h1, h2, _, _, _⟩ := hsub p hp
        simp only [rawPairs, List.mem_map] at hmem
        obtain ⟨⟨a, c⟩, hac, rfl⟩ := hmem
        exact ⟨h1, (positives_pair_of_sat_triple hsat hac).2, h2⟩
      · obtain ⟨_, _, _, hp1, hp2, hP⟩ := hsub p hp
        obtain ⟨_, _, _, hq1, hq2, hQ⟩ := hsub q hq
        rcases pairAtSomeScale_laminar hP hQ with
          ⟨e1, e2⟩ | h1 | h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ea : p.1 = q.1 := congrArg Fin.val (C.inc.injective e1)
          have ec : p.2 = q.2 := congrArg Fin.val (C.inc.injective e2)
          exact Or.inl (Prod.ext ea ec)
        · exact Or.inr (Or.inl (C.inc.lt_iff_lt.mp h1))
        · exact Or.inr (Or.inr (Or.inl (C.inc.lt_iff_lt.mp h2)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨C.inc.lt_iff_lt.mp h1, C.inc.lt_iff_lt.mp h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨C.inc.lt_iff_lt.mp h1, C.inc.lt_iff_lt.mp h2⟩)))
    set ps := rawPairs ls
    set ps0 := ps.filter (fun p => decide (p.2 < a₀.val))
    set ps1 := ps.filter (fun p => decide (a₀.val < p.1 ∧ p.2 < b₀.val))
    set ps2 := ps.filter (fun p => decide (b₀.val < p.1 ∧ p.2 < c₀.val))
    have hwf0 : Wf ps0 0 a₀.val := hwf_sub 0 a₀.val ps0 (fun p hp => by
      simp only [ps0, List.mem_filter, decide_eq_true_eq] at hp
      have hm := hp.1
      simp only [ps, rawPairs, List.mem_map] at hm
      obtain ⟨⟨a, c⟩, hac, rfl⟩ := hm
      have hP := (positives_pair_of_sat_triple hsat hac).1
      have hlt : C.points c < limit := hCa0 ▸ C.inc (show c < a₀ from hp.2)
      exact ⟨hp.1, Nat.zero_le _, hp.2, a.isLt, c.isLt, (pairThroughTriple_lt_limit_iff hlt).mp hP⟩)
    have hwf1 : Wf ps1 (a₀.val + 1) b₀.val := hwf_sub (a₀.val + 1) b₀.val ps1 (fun p hp => by
      simp only [ps1, List.mem_filter, decide_eq_true_eq] at hp
      have hm := hp.1
      simp only [ps, rawPairs, List.mem_map] at hm
      obtain ⟨⟨a, c⟩, hac, rfl⟩ := hm
      have hP := (positives_pair_of_sat_triple hsat hac).1
      have hne : C.points a ≠ limit := (hCa0 ▸ C.inc (show a₀ < a from hp.2.1)).ne'
      have hPa : PairAtSomeScale (C.points a) (C.points c) := by
        rcases hP with p' | ⟨heq, _⟩ | ⟨heq, _⟩
        · exact p'
        · exact absurd heq hne
        · exact absurd heq hne
      exact ⟨hp.1, by omega, hp.2.2, a.isLt, c.isLt, hPa⟩)
    have hwf2 : Wf ps2 (b₀.val + 1) c₀.val := hwf_sub (b₀.val + 1) c₀.val ps2 (fun p hp => by
      simp only [ps2, List.mem_filter, decide_eq_true_eq] at hp
      have hm := hp.1
      simp only [ps, rawPairs, List.mem_map] at hm
      obtain ⟨⟨a, c⟩, hac, rfl⟩ := hm
      have hP := (positives_pair_of_sat_triple hsat hac).1
      have hne : C.points a ≠ limit := (source_lt.trans (hCb0 ▸ C.inc (show b₀ < a from hp.2.1))).ne'
      have hPa : PairAtSomeScale (C.points a) (C.points c) := by
        rcases hP with p' | ⟨heq, _⟩ | ⟨heq, _⟩
        · exact p'
        · exact absurd heq hne
        · exact absurd heq hne
      exact ⟨hp.1, by omega, hp.2.2, a.isLt, c.isLt, hPa⟩)
    set plan0 := parseForest a₀.val a₀.val ps0 0
    set plan1 := parseForest b₀.val (b₀.val - a₀.val - 1) ps1 (a₀.val + 1)
    set plan2 := parseForest c₀.val (c₀.val - b₀.val - 1) ps2 (b₀.val + 1)
    have hsp0 := parseForest_spec a₀.val a₀.val ps0 0 hwf0 (Nat.zero_le _) (by omega)
    have hsp1 := parseForest_spec b₀.val (b₀.val - a₀.val - 1) ps1 (a₀.val + 1) hwf1 (by omega) (by omega)
    have hsp2 := parseForest_spec c₀.val (c₀.val - b₀.val - 1) ps2 (b₀.val + 1) hwf2 (by omega) (by omega)
    have w0 : a₀.val = (startPack plan0).pts.length := by
      change a₀.val = (allocForest none plan0).1.pts.length
      rw [allocForest_length, hsp0.1]; omega
    have w1 : b₀.val - a₀.val - 1 = (bandPack plan1).pts.length := by
      change b₀.val - a₀.val - 1 = (allocForest (some ScaleCoord.zero) plan1).1.pts.length
      rw [allocForest_length, hsp1.1]; omega
    have w2 : c₀.val - b₀.val - 1 = (bandPack plan2).pts.length := by
      change c₀.val - b₀.val - 1 = (allocForest (some ScaleCoord.zero) plan2).1.pts.length
      rw [allocForest_length, hsp2.1]; omega
    have w0' : a₀.val = (allocForest none plan0).1.pts.length := w0
    have w1' : b₀.val - a₀.val - 1 = (allocForest (some ScaleCoord.zero) plan1).1.pts.length := w1
    have w2' : c₀.val - b₀.val - 1 = (allocForest (some ScaleCoord.zero) plan2).1.pts.length := w2
    let s : TripleSolution n := TripleSolution.shared a₀ b₀ c₀ hab hbc hc plan0 plan1 plan2 w0 w1 w2
    -- Exact pair equivalence: `s.hitPair a c = true ↔ (a, c) ∈ positives ls`
    have hhit_iff_pos : ∀ a c : Fin n, s.hitPair a c = true ↔ (a, c) ∈ positives ls := by
      intro a c
      have hraw_iff : (a.val, c.val) ∈ ps ↔ (a, c) ∈ positives ls := by
        simp only [ps, rawPairs, List.mem_map]
        constructor
        · rintro ⟨⟨a', c'⟩, hm, heq⟩
          have ea : a' = a := Fin.ext (congrArg Prod.fst heq)
          have ec : c' = c := Fin.ext (congrArg Prod.snd heq)
          subst ea; subst ec; exact hm
        · intro hm; exact ⟨(a, c), hm, rfl⟩
      dsimp only [s, TripleSolution.hitPair]
      split_ifs with h1 h2 h3 h4
      · simp only [true_iff]
        rcases h1 with ⟨rfl, rfl | rfl⟩
        · exact hab_pos
        · exact hac_pos
      · simp only [hit, decide_eq_true_eq, List.get_eq_getElem]
        have hidx := allocForest_index_pair_iff none 0 plan0 a.val c.val (by omega) (by omega)
        simp only [Nat.zero_add] at hidx
        rw [show ((startPack plan0).pts[a.val]'(by omega), (startPack plan0).pts[c.val]'(by omega)) ∈ (startPack plan0).pairs ↔
              (a.val, c.val) ∈ forestPairs 0 plan0 from hidx]
        rw [hsp0.2]
        simp only [ps0, List.mem_filter, decide_eq_true_eq, h2.2, and_true, hraw_iff]
      · simp only [hit, decide_eq_true_eq, List.get_eq_getElem]
        have hidx := allocForest_index_pair_iff (some ScaleCoord.zero) (a₀.val + 1) plan1
          (a.val - a₀.val - 1) (c.val - a₀.val - 1) (by omega) (by omega)
        have e1 : a₀.val + 1 + (a.val - a₀.val - 1) = a.val := by omega
        have e2 : a₀.val + 1 + (c.val - a₀.val - 1) = c.val := by omega
        rw [e1, e2] at hidx
        rw [show ((bandPack plan1).pts[a.val - a₀.val - 1]'(by omega),
              (bandPack plan1).pts[c.val - a₀.val - 1]'(by omega)) ∈ (bandPack plan1).pairs ↔
              (a.val, c.val) ∈ forestPairs (a₀.val + 1) plan1 from hidx]
        rw [hsp1.2]
        simp only [ps1, List.mem_filter, decide_eq_true_eq, h3.1, h3.2.2.2, and_self, and_true, hraw_iff]
      · simp only [hit, decide_eq_true_eq, List.get_eq_getElem]
        have hidx := allocForest_index_pair_iff (some ScaleCoord.zero) (b₀.val + 1) plan2
          (a.val - b₀.val - 1) (c.val - b₀.val - 1) (by omega) (by omega)
        have e1 : b₀.val + 1 + (a.val - b₀.val - 1) = a.val := by omega
        have e2 : b₀.val + 1 + (c.val - b₀.val - 1) = c.val := by omega
        rw [e1, e2] at hidx
        rw [show ((bandPack plan2).pts[a.val - b₀.val - 1]'(by omega),
              (bandPack plan2).pts[c.val - b₀.val - 1]'(by omega)) ∈ (bandPack plan2).pairs ↔
              (a.val, c.val) ∈ forestPairs (b₀.val + 1) plan2 from hidx]
        rw [hsp2.2]
        simp only [ps2, List.mem_filter, decide_eq_true_eq, h4.1, h4.2.2.2, and_self, and_true, hraw_iff]
      · simp only [false_iff]
        intro hpos
        have hgap := (positives_pair_of_sat_triple hsat hpos).2
        rcases hzone_pos a c hpos with hz1 | hz2 | ⟨hz3a, hz3c⟩ | ⟨hz4a, hz4c⟩
        · exact h1 hz1
        · exact h2 ⟨by omega, hz2⟩
        · exact h3 ⟨hz3a, by omega, by omega, hz3c⟩
        · exact h4 ⟨hz4a, by omega, by omega, hz4c⟩
    have hchk : checkTriple s ls = true := by
      simp only [checkTriple, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [checkSharedPairs, List.all_eq_true, List.mem_finRange, true_implies]
        intro a c
        by_cases hh : s.hitPair a c = true
        · simp only [hh, ↓reduceIte, List.any_eq_true, decide_eq_true_eq]
          exact ⟨(a, c), (hhit_iff_pos a c).mp hh, rfl, rfl⟩
        · simp [hh]
      · simp only [List.all_eq_true, beq_iff_eq]
        intro lit hlit
        cases hsign : lit.sign
        · -- Negative literal: show `truthTriple s lit = false`
          by_contra hne
          have ht : truthTriple s lit = true := by cases hv : truthTriple s lit <;> simp_all
          have hsf : Fact (lit.pins.map s.points) lit.step := (truthTriple_iff_fact s lit).mp ht
          cases hlast : lit.pins.getLast? with
          | none =>
            have hnil : lit.pins = [] := List.getLast?_eq_none_iff.mp hlast
            rw [hnil, List.map_nil] at hsf; cases hsf
          | some c =>
            have hlastS : (lit.pins.map s.points).getLast? = some (s.points c) := by
              rw [List.getLast?_map, hlast]; rfl
            have hlastC : (lit.pins.map C.points).getLast? = some (C.points c) := by
              rw [List.getLast?_map, hlast]; rfl
            obtain ⟨hpw, hlen_lit, hstep, a', ha', hp⟩ :=
              (exact_through_triple (s.points_le_triple c) hlastS).mp hsf
            cases hhead : lit.pins.head? with
            | none =>
              have hnil : lit.pins = [] := List.head?_eq_none_iff.mp hhead
              simp [hnil] at hlast
            | some a =>
              have hheadS : (lit.pins.map s.points).head? = some (s.points a) := by
                rw [List.head?_map, hhead]; rfl
              rw [hheadS] at ha'; cases Option.some.inj ha'
              have hpos : (a, c) ∈ positives ls := (hhit_iff_pos a c).mp ((s.hitPair_iff a c).mpr hp)
              have hP := (positives_pair_of_sat_triple hsat hpos).1
              have hpw_C : (lit.pins.map C.points).Pairwise (· < ·) := by
                rw [List.pairwise_map] at hpw ⊢
                exact List.pairwise_iff_get.mpr (fun i j hij =>
                  C.inc (s.points_strictMono.lt_iff_lt.mp (List.pairwise_iff_get.mp hpw i j hij)))
              have hheadC : (lit.pins.map C.points).head? = some (C.points a) := by
                rw [List.head?_map, hhead]; rfl
              have hcf : Fact (lit.pins.map C.points) lit.step :=
                (exact_through_triple (C.cap c) hlastC).mpr
                  ⟨hpw_C, by simpa using hlen_lit, hstep, C.points a, hheadC, hP⟩
              have := (hsat lit hlit).mp hcf
              rw [hsign] at this; cases this
        · -- Positive literal: show `truthTriple s lit = true`
          have hcf : Fact (lit.pins.map C.points) lit.step := (hsat lit hlit).mpr hsign
          cases hlast : lit.pins.getLast? with
          | none =>
            have hnil : lit.pins = [] := List.getLast?_eq_none_iff.mp hlast
            rw [hnil, List.map_nil] at hcf; cases hcf
          | some c =>
            have hlastC : (lit.pins.map C.points).getLast? = some (C.points c) := by
              rw [List.getLast?_map, hlast]; rfl
            have hlastS : (lit.pins.map s.points).getLast? = some (s.points c) := by
              rw [List.getLast?_map, hlast]; rfl
            obtain ⟨hpw, hlen_lit, hstep, _, _, _⟩ :=
              (exact_through_triple (C.cap c) hlastC).mp hcf
            cases hhead : lit.pins.head? with
            | none =>
              have hnil : lit.pins = [] := List.head?_eq_none_iff.mp hhead
              simp [hnil] at hlast
            | some a =>
              have hpos : (a, c) ∈ positives ls := by
                simp only [positives, List.mem_filterMap]
                exact ⟨lit, hlit, by rw [if_pos hsign]; exact (endp_iff lit a c).mpr ⟨hhead, hlast⟩⟩
              have hP : PairThroughTriple (s.points a) (s.points c) :=
                (s.hitPair_iff a c).mp ((hhit_iff_pos a c).mpr hpos)
              have hpw_S : (lit.pins.map s.points).Pairwise (· < ·) := by
                rw [List.pairwise_map] at hpw ⊢
                exact List.pairwise_iff_get.mpr (fun i j hij =>
                  s.points_strictMono (C.inc.lt_iff_lt.mp (List.pairwise_iff_get.mp hpw i j hij)))
              have hheadS : (lit.pins.map s.points).head? = some (s.points a) := by
                rw [List.head?_map, hhead]; rfl
              exact (truthTriple_iff_fact s lit).mpr
                ((exact_through_triple (s.points_le_triple c) hlastS).mpr
                  ⟨hpw_S, by simpa using hlen_lit, hstep, s.points a, hheadS, hP⟩)
    dsimp only
    rw [dif_pos hab, dif_pos hbc, dif_pos hc, dif_pos w0, dif_pos w1, dif_pos w2]
    change (if checkTriple s ls = true then some s else none).isSome = true
    rw [if_pos hchk]; rfl

/-- Rejection completeness of `solveTriple` on Candidate A's full native core `[0, 3C]`. -/
theorem solveTriple_none_iff {n : ℕ} (ls : List (Literal n)) :
    solveTriple ls = none ↔ ¬ ∃ C : Chart triple n, Satisfies C.points ls := by
  constructor
  · intro hnone ⟨C, hsat⟩
    have hsome := solveTriple_exists_of_sat C hsat
    rw [hnone] at hsome; cases hsome
  · intro hno
    cases hs : solveTriple ls with
    | none => rfl
    | some s => exact absurd ⟨s.toChart, solveTriple_sound hs⟩ hno

/-- Exact dichotomy below `3C`: whenever the positive literals have no shared head,
    satisfiability in `[0, 3C]` is equivalent to satisfiability strictly below `C = ω^(ω²)`. -/
theorem solveTriple_below_iff {n : ℕ} {ls : List (Literal n)}
    (hnone : findSharedHead ls = none) :
    (∃ C : Chart triple n, Satisfies C.points ls) ↔
      (∃ C : ChartLtLimit n, Satisfies C.points ls) := by
  constructor
  · intro ⟨C, hsat⟩
    have hsome := solveTriple_exists_of_sat C hsat
    cases hst : solveTriple ls with
    | none => rw [hst] at hsome; cases hsome
    | some s =>
      unfold solveTriple at hst
      rw [hnone] at hst
      obtain ⟨s0, hs0, rfl⟩ := Option.map_eq_some_iff.mp hst
      have ⟨hmono, hcap, hsat0⟩ := solve_sound hs0
      exact ⟨⟨s0.points, hmono, hcap⟩, hsat0⟩
  · intro ⟨C, hsat⟩
    exact ⟨⟨C.points, C.inc, fun i => le_of_lt ((C.cap i).trans limit_lt_triple)⟩, hsat⟩

/-! ## 4. Executable exact induced-cover comparator through `3C = ω^(ω²) · 3` -/

/-- Exact pair-level characterization of induced covering `Cover A C` on `[0, 3C]`:
    a strictly monotone map `f : Fin n → Fin m` induces a native cover iff it preserves and
    reflects `PairThroughTriple` on all index pairs separated by at least one middle pin
    (`a.val + 1 < c.val`). -/
theorem cover_triple_iff {n m : ℕ} (A : Chart triple n) (C : Chart triple m) :
    Cover A C ↔
      ∃ f : Fin n → Fin m, StrictMono f ∧
        ∀ a c : Fin n, a.val + 1 < c.val →
          (PairThroughTriple (A.points a) (A.points c) ↔
            PairThroughTriple (C.points (f a)) (C.points (f c))) := by
  constructor
  · rintro ⟨f, hf, hcov⟩
    refine ⟨f, hf, fun a c hgap => ?_⟩
    let b : Fin n := ⟨a.val + 1, by omega⟩
    let xs : List (Fin n) := [a, b, c]
    have hlastA : (xs.map A.points).getLast? = some (A.points c) := rfl
    have hlastC : ((xs.map f).map C.points).getLast? = some (C.points (f c)) := rfl
    have hheadA : (xs.map A.points).head? = some (A.points a) := rfl
    have hheadC : ((xs.map f).map C.points).head? = some (C.points (f a)) := rfl
    have hab : a < b := show a.val < a.val + 1 by omega
    have hbc : b < c := show a.val + 1 < c.val from hgap
    have hac : a < c := hab.trans hbc
    have hpwA : (xs.map A.points).Pairwise (· < ·) := by
      simp [xs, A.inc hab, A.inc hbc, A.inc hac]
    have hpwC : ((xs.map f).map C.points).Pairwise (· < ·) := by
      simp [xs, C.inc (hf hab), C.inc (hf hbc), C.inc (hf hac)]
    have hiff := hcov xs 2
    rw [exact_through_triple (A.cap c) hlastA, exact_through_triple (C.cap (f c)) hlastC] at hiff
    constructor
    · intro hP
      obtain ⟨_, _, _, a', ha', hQ⟩ := hiff.mp ⟨hpwA, rfl, le_rfl, A.points a, hheadA, hP⟩
      rw [hheadC] at ha'; cases Option.some.inj ha'; exact hQ
    · intro hQ
      obtain ⟨_, _, _, a', ha', hP⟩ := hiff.mpr ⟨hpwC, rfl, le_rfl, C.points (f a), hheadC, hQ⟩
      rw [hheadA] at ha'; cases Option.some.inj ha'; exact hP
  · rintro ⟨f, hf, hpair⟩
    refine ⟨f, hf, fun xs l => ?_⟩
    cases hlast : xs.getLast? with
    | none =>
      have hnil : xs = [] := List.getLast?_eq_none_iff.mp hlast
      subst hnil
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | some c =>
      have hlastA : (xs.map A.points).getLast? = some (A.points c) := by
        rw [List.getLast?_map, hlast]; rfl
      have hlastC : ((xs.map f).map C.points).getLast? = some (C.points (f c)) := by
        rw [List.getLast?_map, List.getLast?_map, hlast]; rfl
      rw [exact_through_triple (A.cap c) hlastA, exact_through_triple (C.cap (f c)) hlastC]
      cases hhead : xs.head? with
      | none =>
        have hnil : xs = [] := List.head?_eq_none_iff.mp hhead
        simp [hnil] at hlast
      | some a =>
        have hheadA : (xs.map A.points).head? = some (A.points a) := by
          rw [List.head?_map, hhead]; rfl
        have hheadC : ((xs.map f).map C.points).head? = some (C.points (f a)) := by
          rw [List.head?_map, List.head?_map, hhead]; rfl
        have hpw_iff : (xs.map A.points).Pairwise (· < ·) ↔
            ((xs.map f).map C.points).Pairwise (· < ·) := by
          rw [List.pairwise_map, List.pairwise_map, List.pairwise_map]
          refine List.pairwise_iff_get.trans (Iff.trans ?_ List.pairwise_iff_get.symm)
          exact ⟨fun h i j hij => C.inc (hf (A.inc.lt_iff_lt.mp (h i j hij))),
            fun h i j hij => A.inc (hf.lt_iff_lt.mp (C.inc.lt_iff_lt.mp (h i j hij)))⟩
        have hgap_of : xs.Pairwise (· < ·) → xs.length = l + 1 → 2 ≤ l → a.val + 1 < c.val := by
          intro hpw hlen hl
          have hlen3 : 3 ≤ xs.length := by omega
          match hxs : xs with
          | [] => simp at hlen3
          | [_] => simp at hlen3
          | [_, _] => simp at hlen3
          | x :: y :: z :: rest =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            have hmem_c : c ∈ (z :: rest) :=
              List.mem_of_getLast? (by simpa [hxs] using hlast)
            simp only [List.pairwise_cons] at hpw
            have hxy : x.val < y.val := hpw.1 y (by simp)
            have hyc : y.val < c.val := hpw.2.1 c hmem_c
            omega
        constructor
        · rintro ⟨hpw, hlen, hl, a', ha', hP⟩
          rw [hheadA] at ha'; cases Option.some.inj ha'
          have hpw_fin : xs.Pairwise (· < ·) := by
            rw [List.pairwise_map] at hpw
            exact List.pairwise_iff_get.mpr (fun i j hij =>
              A.inc.lt_iff_lt.mp (List.pairwise_iff_get.mp hpw i j hij))
          have hgap := hgap_of hpw_fin (by simpa using hlen) hl
          exact ⟨hpw_iff.mp hpw, by simpa using hlen, hl, C.points (f a), hheadC,
            (hpair a c hgap).mp hP⟩
        · rintro ⟨hpw, hlen, hl, a', ha', hQ⟩
          rw [hheadC] at ha'; cases Option.some.inj ha'
          have hpwA := hpw_iff.mpr hpw
          have hpw_fin : xs.Pairwise (· < ·) := by
            rw [List.pairwise_map] at hpwA
            exact List.pairwise_iff_get.mpr (fun i j hij =>
              A.inc.lt_iff_lt.mp (List.pairwise_iff_get.mp hpwA i j hij))
          have hgap := hgap_of hpw_fin (by simpa using hlen) hl
          exact ⟨hpwA, by simpa using hlen, hl, A.points a, hheadA,
            (hpair a c hgap).mpr hQ⟩

/-- Recursive backtracking search for a strictly increasing list of `k` elements of `Fin m`
    starting at or above `lo` such that `pred (acc ++ chosen) = true`. -/
def existsStrictInc (m : ℕ) : ℕ → ℕ → List (Fin m) → (List (Fin m) → Bool) → Bool
  | 0, _, acc, checkF => checkF acc
  | k + 1, lo, acc, checkF =>
    (List.range m).any fun j =>
      if hj : lo ≤ j ∧ j < m then
        existsStrictInc m k (j + 1) (acc ++ [⟨j, hj.2⟩]) checkF
      else false

private theorem existsStrictInc_iff (m : ℕ) :
    ∀ (k lo : ℕ) (acc : List (Fin m)) (checkF : List (Fin m) → Bool),
      existsStrictInc m k lo acc checkF = true ↔
        ∃ tail : List (Fin m),
          tail.length = k ∧
          tail.Pairwise (· < ·) ∧
          (∀ x ∈ tail, lo ≤ x.val) ∧
          checkF (acc ++ tail) = true
  | 0, lo, acc, checkF => by
    simp only [existsStrictInc]
    constructor
    · intro h; exact ⟨[], rfl, List.Pairwise.nil, (fun _ h' => by cases h'), by simpa using h⟩
    · rintro ⟨tail, hlen, _, _, hp⟩
      cases tail with
      | nil => simpa using hp
      | cons _ _ => simp at hlen
  | k + 1, lo, acc, checkF => by
    simp only [existsStrictInc, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨j, hj_lt, hrec⟩
      split_ifs at hrec with hj
      obtain ⟨tail, hlen, hpw, hge, hp⟩ := (existsStrictInc_iff m k (j + 1) _ checkF).mp hrec
      refine ⟨⟨j, hj.2⟩ :: tail, by simp [hlen], ?_, ?_, by simpa [List.append_assoc] using hp⟩
      · rw [List.pairwise_cons]
        exact ⟨fun x hx => show j < x.val by have := hge x hx; omega, hpw⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hj.1
        · have := hge x hx; omega
    · rintro ⟨tail, hlen, hpw, hge, hp⟩
      cases tail with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        rw [List.pairwise_cons] at hpw
        refine ⟨x.val, x.isLt, ?_⟩
        have hx_lo : lo ≤ x.val := hge x (by simp)
        rw [dif_pos ⟨hx_lo, x.isLt⟩]
        exact (existsStrictInc_iff m k (x.val + 1) _ checkF).mpr
          ⟨xs, hlen, hpw.2, fun y hy => by have : x.val < y.val := hpw.1 y hy; omega,
            by simpa [List.append_assoc] using hp⟩

/-- Checks whether a list `fs` of length `n` in `Fin m` preserves and reflects `hitPair`
    on all pairs with `a.val + 1 < c.val`. -/
def checkCoverList {n m : ℕ} (s1 : TripleSolution n) (s2 : TripleSolution m)
    (fs : List (Fin m)) : Bool :=
  if hlen : fs.length = n then
    (List.finRange n).all fun a =>
      (List.finRange n).all fun c =>
        if a.val + 1 < c.val then
          s1.hitPair a c == s2.hitPair (fs[a.val]'(by omega)) (fs[c.val]'(by omega))
        else true
  else false

/-- Executable exact induced-cover decider between two `TripleSolution`s in `[0, 3C]`. -/
def compareTripleSolutions {n m : ℕ} (s1 : TripleSolution n) (s2 : TripleSolution m) : Bool :=
  existsStrictInc m n 0 [] (checkCoverList s1 s2)

/-- Exact correctness of `compareTripleSolutions` against `Cover s1.toChart s2.toChart`. -/
theorem compareTripleSolutions_iff {n m : ℕ} (s1 : TripleSolution n) (s2 : TripleSolution m) :
    compareTripleSolutions s1 s2 = true ↔ Cover s1.toChart s2.toChart := by
  rw [compareTripleSolutions, existsStrictInc_iff, cover_triple_iff]
  constructor
  · rintro ⟨fs, hlen, hpw, _, hchk⟩
    simp only [List.nil_append, checkCoverList, hlen, ↓reduceDIte, List.all_eq_true,
      List.mem_finRange, true_implies] at hchk
    let f : Fin n → Fin m := fun i => fs[i.val]'(by omega)
    have hf : StrictMono f := fun i j hij => by
      have := List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hij
      exact this
    refine ⟨f, hf, fun a c hgap => ?_⟩
    have hc := hchk a c
    simp only [hgap, ↓reduceIte, beq_iff_eq] at hc
    dsimp only [TripleSolution.toChart]
    rw [← s1.hitPair_iff a c, ← s2.hitPair_iff (f a) (f c)]
    exact hc ▸ Iff.rfl
  · rintro ⟨f, hf, hpair⟩
    let fs : List (Fin m) := (List.finRange n).map f
    refine ⟨fs, by simp [fs], ?_, fun _ _ => Nat.zero_le _, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_iff_get.mpr (fun i j hij =>
        hf (List.pairwise_iff_get.mp (List.pairwise_lt_finRange n) i j hij))
    · simp only [List.nil_append, checkCoverList, show fs.length = n by simp [fs], ↓reduceDIte,
        List.all_eq_true, List.mem_finRange, true_implies]
      intro a c
      split_ifs with hgap
      · simp only [beq_iff_eq]
        have hfa : fs[a.val]'(by simp [fs]) = f a := by simp [fs]
        have hfc : fs[c.val]'(by simp [fs]) = f c := by simp [fs]
        rw [hfa, hfc]
        have hiff : s1.hitPair a c = true ↔ s2.hitPair (f a) (f c) = true := by
          rw [s1.hitPair_iff, s2.hitPair_iff]; exact hpair a c hgap
        cases h1 : s1.hitPair a c <;> cases h2 : s2.hitPair (f a) (f c) <;> simp_all
      · rfl

/-- Executable end-to-end signed comparator on `[0, 3C]`: solves both finite signed tables
    and decides whether the least chart of `ls1` is induced-covered by the least chart of `ls2`. -/
def compareTripleSigned {n m : ℕ} (ls1 : List (Literal n)) (ls2 : List (Literal m)) :
    Option Bool := do
  let s1 ← solveTriple ls1
  let s2 ← solveTriple ls2
  pure (compareTripleSolutions s1 s2)

theorem compareTripleSigned_iff {n m : ℕ} (ls1 : List (Literal n)) (ls2 : List (Literal m))
    (b : Bool) :
    compareTripleSigned ls1 ls2 = some b ↔
      ∃ s1 s2, solveTriple ls1 = some s1 ∧ solveTriple ls2 = some s2 ∧
        (b = true ↔ Cover s1.toChart s2.toChart) := by
  unfold compareTripleSigned
  cases h1 : solveTriple ls1 with
  | none => simp
  | some s1 =>
    cases h2 : solveTriple ls2 with
    | none => simp
    | some s2 =>
      change some (compareTripleSolutions s1 s2) = some b ↔ _
      simp only [Option.some.injEq]
      constructor
      · intro h; subst h
        exact ⟨s1, s2, rfl, rfl, compareTripleSolutions_iff s1 s2⟩
      · rintro ⟨s1', s2', rfl, rfl, hiff⟩
        have hcmp := compareTripleSolutions_iff s1 s2
        cases b <;> cases hc : compareTripleSolutions s1 s2 <;> simp_all

/-! ## 5. Executable `by decide` test suite & `R1Calculator` calibration checks -/

section Tests

/-- Helper to construct a positive 3-pin literal `[a, b, c]` at step 2. -/
private def pos3 {n : ℕ} (a b c : Fin n) : Literal n := ⟨[a, b, c], 2, true⟩

/-- Helper to construct a negative 3-pin literal `[a, b, c]` at step 2. -/
private def neg3 {n : ℕ} (a b c : Fin n) : Literal n := ⟨[a, b, c], 2, false⟩

/-- Test 1: Pure shared head `(0, 2)` and `(0, 4)` on 5 pins (`[C, C+1, 2C, 2C+1, 3C]`). -/
private def lsSharedMin : List (Literal 5) :=
  [pos3 0 1 2, pos3 0 1 4]

example : (solveTriple lsSharedMin).isSome = true := by decide

/-- Test 2: Shared head with nested finite-scale pairs inside all three zones:
    Zone 0: `(0, 2)` below `C` (pin 3 = `C`);
    Zone 1: `(4, 6)` inside `(C, 2C)` (pin 7 = `2C`);
    Zone 2: `(8, 10)` inside `(2C, 3C)` (pin 11 = `3C`);
    Shared head: `(3, 7)` and `(3, 11)`. -/
private def lsThreeZones : List (Literal 12) :=
  [pos3 0 1 2, pos3 3 4 7, pos3 3 7 11, pos3 4 5 6, pos3 8 9 10, neg3 0 3 7, neg3 4 7 11]

example : (solveTriple lsThreeZones).isSome = true := by decide

/-- Test 3: Rejection of a pin strictly after the shared-head roof `3C` (pin 5 > 4). -/
private def lsAfterTriple : List (Literal 6) :=
  [pos3 0 1 2, pos3 0 1 4]

example : solveTriple lsAfterTriple = none := by decide

/-- Test 4: Rejection of a triple-branched shared head `(0, 2), (0, 4), (0, 6)` (impossible ≤ 3C). -/
private def lsTripleBranch : List (Literal 7) :=
  [pos3 0 1 2, pos3 0 1 4, pos3 0 1 6]

example : solveTriple lsTripleBranch = none := by decide

/-- Test 5: Rejection of a crossing pair `(1, 3)` across the shared head `(0, 2), (0, 4)`. -/
private def lsCrossingShared : List (Literal 5) :=
  [pos3 0 1 2, pos3 0 1 4, pos3 1 2 3]

example : solveTriple lsCrossingShared = none := by decide

/-- Test 6: Rejection of a shared high endpoint `(0, 4), (2, 4)` (violates unique head). -/
private def lsSharedRoof : List (Literal 5) :=
  [pos3 0 1 4, pos3 2 3 4]

example : solveTriple lsSharedRoof = none := by decide

/-- Test 7: Dichotomy — single long wave without shared head solves strictly below `C`. -/
private def lsSingleWave : List (Literal 5) :=
  [pos3 0 1 4, pos3 1 2 3]

example : findSharedHead lsSingleWave = none := by decide
example : (solveTriple lsSingleWave).isSome = true := by decide

/-- Test 8: Exact induced-cover comparison via `compareTripleSigned` using a 7-pin shared-head
    table `lsSharedBand1` with a nested pair `(1, 3)` inside Zone 1 `(C, 2C)` (pin 0 = `C`,
    pin 4 = `2C`, pin 6 = `3C`):
    * `lsSharedMin` IS induced-covered by `lsSharedBand1` (mapping `0 ↦ 0, 1 ↦ 1, 2 ↦ 4, 3 ↦ 5, 4 ↦ 6`).
    * `lsSharedBand1` is NOT induced-covered by `lsSharedMin` (7 > 5 pins).
    * `lsSingleWave` is NOT induced-covered by `lsSharedMin` (no nested pair inside `(0, 2)` or `(0, 4)`).
    * `lsSingleWave` IS induced-covered by `lsSharedBand1` (mapping `0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 3, 4 ↦ 4`). -/
private def lsSharedBand1 : List (Literal 7) :=
  [pos3 0 1 4, pos3 0 4 6, pos3 1 2 3]

example : compareTripleSigned lsSharedMin lsSharedBand1 = some true := by decide
example : compareTripleSigned lsSharedBand1 lsSharedMin = some false := by decide
example : compareTripleSigned lsSingleWave lsSharedMin = some false := by decide
example : compareTripleSigned lsSingleWave lsSharedBand1 = some true := by decide

/-- Test 9: `R1Calculator` checks below `ε₀` for `C = ω^(ω²)`, `2C`, `3C`.
    Confirms the exact pure-`R₁` endpoints of `C, 2C, 3C` and verifies that pure `R₁` does not
    reach `2C` from `C` (whereas Candidate A's native `PairThroughTriple` connects `C → 2C, 3C`). -/
private abbrev omegaSqNote : ONote := .oadd (ONote.ofNat 2) 1 0
private abbrev cNote : ONote := .oadd omegaSqNote 1 0
private abbrev c2Note : ONote := .oadd omegaSqNote 2 0
private abbrev c3Note : ONote := .oadd omegaSqNote 3 0

example : R1Calculator.endpoint cNote = .oadd omegaSqNote 1 (.oadd (ONote.ofNat 2) 1 (ONote.ofNat 2)) := by
  decide
example : R1Calculator.endpoint c2Note = .oadd omegaSqNote 2 (.oadd (ONote.ofNat 2) 1 (ONote.ofNat 2)) := by
  decide
example : R1Calculator.endpoint c3Note = .oadd omegaSqNote 3 (.oadd (ONote.ofNat 2) 1 (ONote.ofNat 2)) := by
  decide
example : R1Calculator.intervalCheck ⟨cNote, by decide⟩ ⟨c2Note, by decide⟩ = false := by
  decide
example : R1Calculator.intervalCheck ⟨cNote, by decide⟩
    ⟨.oadd omegaSqNote 1 omegaSqNote, by decide⟩ = true := by
  decide

end Tests

/-! ## 6. Axiom audits -/

#print axioms pairAtSomeScale_limit_add_iff
#print axioms pairAtSomeScale_target_add_iff
#print axioms pairThroughTriple_laminar_or_shared
#print axioms TripleSolution.hitPair_iff
#print axioms solveTriple_sound
#print axioms solveTriple_least
#print axioms solveTriple_unique_least
#print axioms solveTriple_none_iff
#print axioms solveTriple_below_iff
#print axioms cover_triple_iff
#print axioms compareTripleSolutions_iff
#print axioms compareTripleSigned_iff

end LogicUnity.CrossRepo.ReflectionTripleCoreSignedSolver
