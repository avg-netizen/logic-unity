import LogicUnity.CrossRepo.Walls3LocalizedIsoReflection
import LogicUnity.CrossRepo.Walls3GeneralCofinalReflection

/-!
# WALLS3 lane: the type of the top, and what a hard wall at a limit must look like

Claude lane (Opus 5.5), 2026-12-18. Queue target WALLS3 (`HardWallConverseN 3`).

At a least counterexample `H₀` (root `δ`), every finite configuration *below* `H₀` reflects
isomorphically below `δ` (because `rows 1 δ H₀`). So the whole signed obstruction to
`rows 1 δ (H₀ + 1)` sits in one place: the quantifier-free type of the single point `H₀` over
finitely many points below it. This module makes that precise and then removes the signs.

## Results

1. `rowOne_succ_of_typeRealized` (every `n ≥ 1`): if for every finite `X < H` some `z < H`
   above `X` has the same `rows 1..n` type over `X` as `H`, then `rows 1 H (H + 1)`.
   The converse also holds (`rowOne_succ_iff_typeRealized`), so this is exact; it is the
   tool, not the result.
2. **The positive law at `n = 3`** (`rowOne_succ_of_tailedCofinal_three`): let `H > 0` in pure
   `R_3`. Suppose
   * (T1) `rows 1`-predecessors of `H` are cofinal in `H`, and
   * (T3) for every `q <₃ H`, the points `z` with `z ≤₁ H` and `q ≤₃ z` are cofinal in `H`.
   Then `rows 1 H (H + 1)`. Both hypotheses are *positive* (no negated row atom); the
   negative half of the type is produced by the cofinal-gap lemmas of
   `Walls3GeneralCofinalReflection`, and the positive half by row coherence
   (`row_respects_previous`) along the tail `z ≤₁ H`.
3. `rowOne_succ_of_noRowTwoPred` (every `n ≥ 2`): a limit `H` with no `rows 2`-predecessor
   satisfies `rows 1 H (H + 1)`.
4. `rowOne_succ_of_rowOnePred_cofinal_two` (`n = 2`): in pure `R_2`, `rows 1`-predecessors
   cofinal in `H` already give `rows 1 H (H + 1)`. This is the part of the `n = 2` situation
   that survives verbatim; at `n = 3` the extra demand is exactly (T3).
5. **Shape of a hard wall at a limit, `n = 3`** (`hardWall_three_top_shape`): a hard wall
   `H` that is a successor limit has a `rows 2`-predecessor, and either
   * (B) it has no `rows 3`-predecessor and its `rows 1`-predecessors are bounded below `H`, or
   * (A) some `q <₃ H` and `β ∈ [q, H)` have *no* `z ∈ (β, H)` with `z ≤₁ H ∧ q ≤₃ z`
     (`H` is a least "tailed" `≤₃`-target of `q` above `β`).
6. **At a least counterexample** (`leastNonPosWall_three_top_shape`): if `H₀` is a least
   non-positive hard wall of pure `R_3` and a successor limit, then with its root `δ` the
   witnesses `p`, `q`, `β` of (5) all lie in `[δ, H₀)`.
7. `hardWallConverseN_three_of_top_cofinal`: `HardWallConverseN 3` follows if every least
   counterexample is a successor limit satisfying (T1) and (T3) — a hypothesis with no negated
   row atom.

## What is not proved

`HardWallConverseN 3`. The remaining cases are: (A) or (B) at a limit `H₀`, and `H₀` a
successor ordinal (where the realization of the top's type cannot keep the points of
`P₁(H₀)` fixed, since each has `lh₁ = H₀`). See the lane report.
-/

namespace LogicUnity.CrossRepo.Walls3LaneTopType

open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh)
open LogicUnity.CrossRepo.RnSignedWallLemma (PosMinSet)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier (IsLeastNonPosWall)
open LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal (IsIsoOnN)
open LogicUnity.CrossRepo.Walls3OpusCoveringReflection (CoverReflects leastNonPosWall_root_shape)
open LogicUnity.CrossRepo.Walls3LocalizedIsoReflection (rows1_iff_isoReflects)
open LogicUnity.CrossRepo.Walls3GeneralCofinalReflection
  (rowOne_gap_of_not_rowOne rowTwo_gap_of_not_rowTwo rowsK_gap_of_not_rowsK_tail)
open LogicUnity.CrossRepo.R3FirstLaws (third_target_rowOne_cofinal)

abbrev O := Ordinal.{0}

variable {rows : Rows}

/-! ### 0. Small helpers -/

lemma rows_refl {n k : ℕ} (hR : presents (· ≤ n) false rows) (hk : k ≤ n) (a : O) :
    rows k a a := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact (hR.1 a a).mpr le_rfl
  · exact (hR.2 k hpos hk a a).mpr ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- A finite family of "eventually below `H`" conditions has a common bound below `H`. -/
lemma exists_bound_finset {H : O} (hH : 0 < H) (X : Finset O) (Q : O → O → Prop)
    (hQ : ∀ y ∈ X, ∃ b < H, ∀ z, b < z → z < H → Q y z) :
    ∃ β < H, ∀ y ∈ X, ∀ z, β < z → z < H → Q y z := by
  revert hQ
  induction X using Finset.induction_on with
  | empty => intro _; exact ⟨0, hH, by simp⟩
  | @insert a s ha ih =>
    intro hQ
    obtain ⟨β, hβ, hs⟩ := ih (fun y hy => hQ y (Finset.mem_insert_of_mem hy))
    obtain ⟨b, hb, ha'⟩ := hQ a (Finset.mem_insert_self a s)
    refine ⟨max β b, max_lt hβ hb, ?_⟩
    intro y hy z hz hzH
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ha' z (lt_of_le_of_lt (le_max_right _ _) hz) hzH
    · exact hs y hy z (lt_of_le_of_lt (le_max_left _ _) hz) hzH

/-! ### 1. Realizing the type of the top gives `rows 1 H (H + 1)` (every `n ≥ 1`) -/

/-- The one-point type of `H` over `X` (rows `1..n`) is realized by `z`. -/
def RealizesTopType (rows : Rows) (n : ℕ) (X : Finset O) (H z : O) : Prop :=
  z < H ∧ (∀ x ∈ X, x < z) ∧ ∀ x ∈ X, ∀ k, 1 ≤ k → k ≤ n → (rows k x z ↔ rows k x H)

/-- **Top-type reflection.** If the type of `H` over every finite set below `H` is realized
below `H`, then `rows 1 H (H + 1)`. -/
theorem rowOne_succ_of_typeRealized {n : ℕ} (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hreal : ∀ X : Finset O, (∀ x ∈ X, x < H) → ∃ z, RealizesTopType rows n X H z) :
    rows 1 H (H + 1) := by
  rw [rows1_iff_isoReflects hR hn (lt_add_one H).le]
  intro X Y hX hY
  obtain ⟨z, hzH, hXz, htype⟩ := hreal X hX
  have hYH : ∀ y ∈ Y, y = H := fun y hy =>
    le_antisymm (Order.lt_add_one_iff.mp (hY y hy).2) (hY y hy).1
  have hsplit : ∀ t ∈ X ∪ Y, (t ∈ X ∧ t < H) ∨ t = H := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · exact Or.inl ⟨h, hX t h⟩
    · exact Or.inr (hYH t h)
  let f : O → O := fun t => if t = H then z else t
  have hfX : ∀ x, x < H → f x = x := fun x hx => if_neg (ne_of_lt hx)
  have hfH : f H = z := if_pos rfl
  refine ⟨f, ⟨?_, ?_⟩, fun x hx => hfX x (hX x hx), fun y hy => ?_⟩
  · intro a ha b hb hab
    rcases hsplit a (Finset.mem_coe.mp ha) with ⟨haX, haH⟩ | rfl
    · rcases hsplit b (Finset.mem_coe.mp hb) with ⟨_, hbH⟩ | rfl
      · rw [hfX a haH, hfX b hbH]; exact hab
      · rw [hfX a haH, hfH]; exact hXz a haX
    · rcases hsplit b (Finset.mem_coe.mp hb) with ⟨_, hbH⟩ | rfl
      · exact absurd (hab.trans hbH) (lt_irrefl _)
      · exact absurd hab (lt_irrefl _)
  · intro a ha b hb k hk1 hkn
    rcases hsplit a ha with ⟨haX, haH⟩ | rfl
    · rcases hsplit b hb with ⟨_, hbH⟩ | rfl
      · rw [hfX a haH, hfX b hbH]
      · rw [hfX a haH, hfH]; exact htype a haX k hk1 hkn
    · rcases hsplit b hb with ⟨hbX, hbH⟩ | rfl
      · rw [hfH, hfX b hbH]
        constructor
        · intro h
          exact absurd (presented_row_le hR hkn h) (not_le.mpr (hXz b hbX))
        · intro h
          exact absurd (presented_row_le hR hkn h) (not_le.mpr hbH)
      · rw [hfH]
        exact ⟨fun _ => rows_refl hR hkn _, fun _ => rows_refl hR hkn _⟩
  · rw [hYH y hy, hfH]; exact hzH

/-- The converse, so the top-type statement is exact: `rows 1 H (H + 1)` iff the one-point
type of `H` over every finite set below `H` is realized below `H`. -/
theorem rowOne_succ_iff_typeRealized {n : ℕ} (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} :
    rows 1 H (H + 1) ↔
      ∀ X : Finset O, (∀ x ∈ X, x < H) → ∃ z, RealizesTopType rows n X H z := by
  refine ⟨fun h X hX => ?_, rowOne_succ_of_typeRealized hR hn⟩
  obtain ⟨f, hf, hfX, hfY⟩ := (rows1_iff_isoReflects hR hn (lt_add_one H).le).mp h X {H} hX
    (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact ⟨le_rfl, lt_add_one H⟩)
  have hHmem : H ∈ X ∪ {H} := Finset.mem_union_right _ (Finset.mem_singleton_self H)
  refine ⟨f H, hfY H (Finset.mem_singleton_self H), fun x hx => ?_, fun x hx k hk1 hkn => ?_⟩
  · have h := hf.1 (Finset.mem_coe.mpr (Finset.mem_union_left _ hx)) (Finset.mem_coe.mpr hHmem)
      (hX x hx)
    rwa [hfX x hx] at h
  · have h := hf.2 x (Finset.mem_union_left _ hx) H hHmem k hk1 hkn
    rwa [hfX x hx] at h

/-- A hard wall's type over some finite set below it is not realized below it. -/
theorem hardWall_type_not_realized {n : ℕ} (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hW : HardWall rows H) :
    ∃ X : Finset O, (∀ x ∈ X, x < H) ∧ ∀ z, ¬ RealizesTopType rows n X H z := by
  by_contra hall
  push Not at hall
  exact hW H le_rfl (H + 1) (lt_add_one H) (rowOne_succ_of_typeRealized hR hn hall)

/-! ### 2. Negative halves of the type from cofinal gaps -/

/-- Untailed bound (every `n ≥ 2`): for `y < H` with `¬ rows 2 y H`, past some bound below `H`
no `z` is a `rows k`-target of `y` unless `rows k y H`. -/
lemma untailed_negative_bound {n : ℕ} (hR : presents (· ≤ n) false rows) (h2n : 2 ≤ n)
    {H y : O} (hy : y < H) (hno2 : ¬ rows 2 y H) :
    ∃ b < H, ∀ z, b < z → z < H → ∀ k, 1 ≤ k → k ≤ n → rows k y z → rows k y H := by
  by_cases h1 : rows 1 y H
  · obtain ⟨b, hb, hgap⟩ := rowTwo_gap_of_not_rowTwo hR h2n hy hno2
    refine ⟨b, hb, fun z hbz hzH k hk1 hkn hk => ?_⟩
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · exact h1
    · exact absurd (presented_row_down hR h2n hkn hk2 hk) (hgap z hbz hzH)
  · obtain ⟨b, hb, hgap⟩ := rowOne_gap_of_not_rowOne hR (by omega) hy h1
    refine ⟨b, hb, fun z hbz hzH k hk1 hkn hk => ?_⟩
    exact absurd (presented_row_down hR (by omega) hkn hk1 hk) (hgap z hbz hzH)

/-- Tailed bound (`n = 3`): for `y < H`, past some bound below `H`, every `z ≤₁ H` that is a
`rows k`-target of `y` (`k ≤ 3`) has `rows k y H`. -/
lemma tailed_negative_bound_three (hR : presents (· ≤ 3) false rows) {H y : O} (hy : y < H) :
    ∃ b < H, ∀ z, b < z → z < H → rows 1 z H →
      ∀ k, 1 ≤ k → k ≤ 3 → rows k y z → rows k y H := by
  by_cases h3 : rows 3 y H
  · exact ⟨y, hy, fun z _ _ _ k _ hk3 _ =>
      presented_row_down hR hk3 (le_refl 3) hk3 h3⟩
  · by_cases h2 : rows 2 y H
    · obtain ⟨b, hb, hgap⟩ := rowsK_gap_of_not_rowsK_tail hR (le_refl 3) (le_refl 3) hy h3
      refine ⟨b, hb, fun z hbz hzH h1z k hk1 hk3 hk => ?_⟩
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
      · exact presented_row_down hR (by norm_num) (by norm_num) (by norm_num) h2
      · exact h2
      · exact absurd hk (hgap z hbz hzH h1z)
    · obtain ⟨b, hb, hb'⟩ := untailed_negative_bound hR (by norm_num) hy h2
      exact ⟨b, hb, fun z hbz hzH _ => hb' z hbz hzH⟩

/-! ### 3. The positive laws -/

/-- **The positive law for `R_3` tops.** In pure `R_3`, if (T1) the `rows 1`-predecessors of
`H > 0` are cofinal in `H`, and (T3) for every `q <₃ H` the points `z ≤₁ H` with `q ≤₃ z` are
cofinal in `H`, then the type of `H` over every finite set below `H` is realized below `H`. -/
theorem realizesTopType_of_tailedCofinal_three (hR : presents (· ≤ 3) false rows) {H : O}
    (hH : 0 < H)
    (hT1 : ∀ β < H, ∃ z, β < z ∧ z < H ∧ rows 1 z H)
    (hT3 : ∀ q < H, rows 3 q H → ∀ β < H, ∃ z, β < z ∧ z < H ∧ rows 1 z H ∧ rows 3 q z)
    (X : Finset O) (hX : ∀ x ∈ X, x < H) :
    ∃ z, RealizesTopType rows 3 X H z := by
  obtain ⟨β, hβ, hneg⟩ := exists_bound_finset hH X
    (fun y z => y < z ∧ (rows 1 z H → ∀ k, 1 ≤ k → k ≤ 3 → rows k y z → rows k y H))
    (fun y hy => by
      obtain ⟨b, hb, hbz⟩ := tailed_negative_bound_three hR (hX y hy)
      exact ⟨max b y, max_lt hb (hX y hy), fun z hz hzH =>
        ⟨lt_of_le_of_lt (le_max_right _ _) hz,
         hbz z (lt_of_le_of_lt (le_max_left _ _) hz) hzH⟩⟩)
  obtain ⟨z, hβz, hzH, h1z, h3z⟩ : ∃ z, β < z ∧ z < H ∧ rows 1 z H ∧
      ∀ y ∈ X, rows 3 y H → rows 3 y z := by
    by_cases hne : (X.filter (fun y => rows 3 y H)).Nonempty
    · have hqmem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
      obtain ⟨z, hβz, hzH, h1z, h3qz⟩ := hT3 _ (hX _ hqmem.1) hqmem.2 β hβ
      refine ⟨z, hβz, hzH, h1z, fun y hy h3y => ?_⟩
      have hyq : y ≤ (X.filter (fun y => rows 3 y H)).max' hne :=
        Finset.le_max' _ y (Finset.mem_filter.mpr ⟨hy, h3y⟩)
      have h2qH : rows 2 ((X.filter (fun y => rows 3 y H)).max' hne) H :=
        presented_row_down hR (by norm_num) (by norm_num) (by norm_num) hqmem.2
      have h3yq := row_respects_previous hR (k := 2) (by norm_num) (by norm_num) hyq h3y h2qH
      exact presented_row_trans hR (by norm_num) h3yq h3qz
    · obtain ⟨z, hβz, hzH, h1z⟩ := hT1 β hβ
      exact ⟨z, hβz, hzH, h1z, fun y hy h3y =>
        absurd ⟨y, Finset.mem_filter.mpr ⟨hy, h3y⟩⟩ hne⟩
  refine ⟨z, hzH, fun x hx => (hneg x hx z hβz hzH).1, fun x hx k hk1 hk3 =>
    ⟨(hneg x hx z hβz hzH).2 h1z k hk1 hk3, fun hk => ?_⟩⟩
  have hxz : x ≤ z := (hneg x hx z hβz hzH).1.le
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · exact rowOne_between hR (by norm_num) hxz hzH.le hk
  · exact row_respects_previous hR (k := 1) (by norm_num) (by norm_num) hxz hk h1z
  · exact h3z x hx hk

/-- **(T1) + (T3) ⇒ `rows 1 H (H + 1)` in pure `R_3`.** -/
theorem rowOne_succ_of_tailedCofinal_three (hR : presents (· ≤ 3) false rows) {H : O}
    (hH : 0 < H)
    (hT1 : ∀ β < H, ∃ z, β < z ∧ z < H ∧ rows 1 z H)
    (hT3 : ∀ q < H, rows 3 q H → ∀ β < H, ∃ z, β < z ∧ z < H ∧ rows 1 z H ∧ rows 3 q z) :
    rows 1 H (H + 1) :=
  rowOne_succ_of_typeRealized hR (by norm_num) fun X hX =>
    realizesTopType_of_tailedCofinal_three hR hH hT1 hT3 X hX

/-- (T1) is automatic once `H` has a `rows 3`-predecessor (Wilken's Lemma 21.15 via
`third_target_rowOne_cofinal`); so in pure `R_3` (T3) alone suffices when `P₃(H) ≠ ∅`. -/
theorem rowOne_succ_of_rowThreeCofinal_three (hR : presents (· ≤ 3) false rows) {H q₀ : O}
    (hq₀ : q₀ < H) (h3q₀ : rows 3 q₀ H)
    (hT3 : ∀ q < H, rows 3 q H → ∀ β < H, ∃ z, β < z ∧ z < H ∧ rows 1 z H ∧ rows 3 q z) :
    rows 1 H (H + 1) :=
  rowOne_succ_of_tailedCofinal_three hR (lt_of_le_of_lt zero_le hq₀)
    (third_target_rowOne_cofinal hR (by norm_num) (by norm_num) (by norm_num) hq₀ h3q₀) hT3

/-- **No `rows 2`-predecessor (every `n ≥ 2`).** A limit `H` (here: `0 < H` and cofinal
points below `H`) with no `rows 2`-predecessor satisfies `rows 1 H (H + 1)`. -/
theorem rowOne_succ_of_noRowTwoPred {n : ℕ} (hR : presents (· ≤ n) false rows) (h2n : 2 ≤ n)
    {H : O} (hH : 0 < H) (hlim : ∀ β < H, ∃ z, β < z ∧ z < H)
    (hno2 : ∀ p < H, ¬ rows 2 p H) :
    rows 1 H (H + 1) := by
  refine rowOne_succ_of_typeRealized hR (by omega) fun X hX => ?_
  obtain ⟨β, hβ, hneg⟩ := exists_bound_finset hH X
    (fun y z => y < z ∧ ∀ k, 1 ≤ k → k ≤ n → rows k y z → rows k y H)
    (fun y hy => by
      obtain ⟨b, hb, hbz⟩ := untailed_negative_bound hR h2n (hX y hy) (hno2 y (hX y hy))
      exact ⟨max b y, max_lt hb (hX y hy), fun z hz hzH =>
        ⟨lt_of_le_of_lt (le_max_right _ _) hz,
         hbz z (lt_of_le_of_lt (le_max_left _ _) hz) hzH⟩⟩)
  obtain ⟨z, hβz, hzH⟩ := hlim β hβ
  refine ⟨z, hzH, fun x hx => (hneg x hx z hβz hzH).1, fun x hx k hk1 hkn =>
    ⟨(hneg x hx z hβz hzH).2 k hk1 hkn, fun hk => ?_⟩⟩
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · exact rowOne_between hR (by omega) (hneg x hx z hβz hzH).1.le hzH.le hk
  · exact absurd (presented_row_down hR h2n hkn hk2 hk) (hno2 x (hX x hx))

/-- **The `n = 2` law.** In pure `R_2`, `rows 1`-predecessors cofinal in `H > 0` give
`rows 1 H (H + 1)`: the tail `z ≤₁ H` alone carries every `≤₂`-predecessor of `H`. -/
theorem rowOne_succ_of_rowOnePred_cofinal_two (hR : presents (· ≤ 2) false rows) {H : O}
    (hH : 0 < H) (hT1 : ∀ β < H, ∃ z, β < z ∧ z < H ∧ rows 1 z H) :
    rows 1 H (H + 1) := by
  refine rowOne_succ_of_typeRealized hR (by norm_num) fun X hX => ?_
  have hbound : ∀ y ∈ X, ∃ b < H, ∀ z, b < z → z < H →
      y < z ∧ (rows 1 z H → ∀ k, 1 ≤ k → k ≤ 2 → rows k y z → rows k y H) := by
    intro y hy
    by_cases h2 : rows 2 y H
    · exact ⟨y, hX y hy, fun z hz _ => ⟨hz, fun _ k _ hk2 _ =>
        presented_row_down hR hk2 (le_refl 2) hk2 h2⟩⟩
    · obtain ⟨b, hb, hb'⟩ := untailed_negative_bound hR (le_refl 2) (hX y hy) h2
      exact ⟨max b y, max_lt hb (hX y hy), fun z hz hzH =>
        ⟨lt_of_le_of_lt (le_max_right _ _) hz,
         fun _ => hb' z (lt_of_le_of_lt (le_max_left _ _) hz) hzH⟩⟩
  obtain ⟨β, hβ, hneg⟩ := exists_bound_finset hH X _ hbound
  obtain ⟨z, hβz, hzH, h1z⟩ := hT1 β hβ
  refine ⟨z, hzH, fun x hx => (hneg x hx z hβz hzH).1, fun x hx k hk1 hk2 =>
    ⟨(hneg x hx z hβz hzH).2 h1z k hk1 hk2, fun hk => ?_⟩⟩
  have hxz : x ≤ z := (hneg x hx z hβz hzH).1.le
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact rowOne_between hR (by norm_num) hxz hzH.le hk
  · exact row_respects_previous hR (k := 1) (by norm_num) (by norm_num) hxz hk h1z

/-! ### 4. Shape of a hard wall at a limit (`n = 3`) -/

/-- **Shape theorem.** In pure `R_3`, a hard wall `H` that is a successor limit has a
`rows 2`-predecessor, and either (B) it has no `rows 3`-predecessor and its `rows 1`-predecessors
are bounded below `H`, or (A) some `q <₃ H` and `β ∈ [q, H)` admit no `z ∈ (β, H)` with
`z ≤₁ H` and `q ≤₃ z`. -/
theorem hardWall_three_top_shape (hR : presents (· ≤ 3) false rows) {H : O}
    (hW : HardWall rows H) (hlim : Order.IsSuccLimit H) :
    (∃ p < H, rows 2 p H) ∧
    (((∀ q < H, ¬ rows 3 q H) ∧ ∃ β < H, ∀ z, β < z → z < H → ¬ rows 1 z H) ∨
     (∃ q < H, rows 3 q H ∧ ∃ β < H, q ≤ β ∧
        ∀ z, β < z → z < H → rows 1 z H → ¬ rows 3 q z)) := by
  have hH : 0 < H := lt_of_le_of_ne zero_le (Ne.symm hlim.ne_bot)
  have hcof : ∀ β < H, ∃ z, β < z ∧ z < H :=
    fun β hβ => ⟨Order.succ β, Order.lt_succ β, hlim.succ_lt hβ⟩
  have hnot : ¬ rows 1 H (H + 1) := hW H le_rfl (H + 1) (lt_add_one H)
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    exact hnot (rowOne_succ_of_noRowTwoPred hR (by norm_num) hH hcof hno)
  · by_cases hq : ∃ q < H, rows 3 q H
    · right
      obtain ⟨q₀, hq₀, h3q₀⟩ := hq
      by_contra hall
      push Not at hall
      refine hnot (rowOne_succ_of_rowThreeCofinal_three hR hq₀ h3q₀ fun q hqH h3q β hβ => ?_)
      obtain ⟨z, hz, hzH, h1z, h3z⟩ := hall q hqH h3q (max β q) (max_lt hβ hqH) (le_max_right _ _)
      exact ⟨z, lt_of_le_of_lt (le_max_left _ _) hz, hzH, h1z, h3z⟩
    · left
      push Not at hq
      refine ⟨hq, ?_⟩
      by_contra hall
      push Not at hall
      exact hnot (rowOne_succ_of_tailedCofinal_three hR hH hall
        fun q hqH h3q => absurd h3q (hq q hqH))

/-! ### 5. At a least counterexample -/

/-- A `rows 1`-predecessor of `H₀` cannot lie below the `≤₁`-minimal root `δ ≤ H₀`. -/
lemma root_le_of_rowOne (hR : presents (· ≤ 3) false rows) {δ H₀ u : O}
    (hδH : δ ≤ H₀) (hmin1 : Min1 (rows 1) δ) (h1 : rows 1 u H₀) : δ ≤ u := by
  by_contra hlt
  push Not at hlt
  exact hmin1 u hlt (rowOne_between hR (by norm_num) hlt.le hδH h1)

/-- **Least counterexample, limit case.** If `H₀` is a least non-positive hard wall of pure
`R_3` and a successor limit, then with its root `δ` (from `leastNonPosWall_root_shape`):
`H₀` has a `rows 2`-predecessor `p ∈ [δ, H₀)`, and either (B) `H₀` has no `rows 3`-predecessor
and its `rows 1`-predecessors are bounded by some `β ∈ [δ, H₀)`, or (A) some
`δ ≤ q ≤ β < H₀` with `q <₃ H₀` admit no `z ∈ (β, H₀)` with `z ≤₁ H₀ ∧ q ≤₃ z`. -/
theorem leastNonPosWall_three_top_shape (hR : presents (· ≤ 3) false rows) {H₀ : O}
    (hmin : IsLeastNonPosWall rows 3 H₀) (hlim : Order.IsSuccLimit H₀) :
    ∃ δ : O, 0 < δ ∧ δ ≤ H₀ ∧ (∀ β < δ, ∃ W ∈ PosMinSet rows 3, β < W ∧ W < δ) ∧
      Min1 (rows 1) δ ∧ IsLh (rows 1) δ H₀ ∧ CoverReflects rows 3 δ (H₀ + 1) ∧
      (∃ p, δ ≤ p ∧ p < H₀ ∧ rows 2 p H₀) ∧
      (((∀ q < H₀, ¬ rows 3 q H₀) ∧
          ∃ β, δ ≤ β ∧ β < H₀ ∧ ∀ z, β < z → z < H₀ → ¬ rows 1 z H₀) ∨
       (∃ q β, δ ≤ q ∧ q ≤ β ∧ β < H₀ ∧ rows 3 q H₀ ∧
          ∀ z, β < z → z < H₀ → rows 1 z H₀ → ¬ rows 3 q z)) := by
  obtain ⟨δ, hδ0, hδH, hcof, hmin1, hlh, hcr⟩ := leastNonPosWall_root_shape hR (by norm_num) hmin
  obtain ⟨⟨p, hpH, h2p⟩, hcase⟩ := hardWall_three_top_shape hR hmin.1 hlim
  have hδp : δ ≤ p := root_le_of_rowOne hR hδH hmin1
    (presented_row_down hR (by norm_num) (by norm_num) (by norm_num) h2p)
  have hδlt : δ < H₀ := lt_of_le_of_lt hδp hpH
  refine ⟨δ, hδ0, hδH, hcof, hmin1, hlh, hcr, ⟨p, hδp, hpH, h2p⟩, ?_⟩
  rcases hcase with ⟨hno3, β, hβ, hgap⟩ | ⟨q, hqH, h3q, β, hβ, hqβ, hgap⟩
  · left
    refine ⟨hno3, max β δ, le_max_right _ _, max_lt hβ hδlt, fun z hz hzH =>
      hgap z (lt_of_le_of_lt (le_max_left _ _) hz) hzH⟩
  · right
    have hδq : δ ≤ q := root_le_of_rowOne hR hδH hmin1
      (presented_row_down hR (by norm_num) (by norm_num) (by norm_num) h3q)
    exact ⟨q, β, hδq, hqβ, hβ, h3q, hgap⟩

/-- **Positive sufficient condition for WALLS3.** If every least non-positive hard wall of the
canonical pure `R_3` below `coreBoundN 3` were a successor limit satisfying the positive
conditions (T1) and (T3), `HardWallConverseN 3` would follow. (The hypothesis mentions no negated
row atom; by `leastNonPosWall_three_top_shape` its failure at a limit is exactly shape (A) or (B).)
-/
theorem hardWallConverseN_three_of_top_cofinal
    (htop : ∀ H₀ < RnGeneralCoreHierarchy.coreBoundN 3,
      IsLeastNonPosWall (Proofs.N27.canon (· ≤ 3) false) 3 H₀ →
        Order.IsSuccLimit H₀ ∧
        (∀ β < H₀, ∃ z, β < z ∧ z < H₀ ∧ Proofs.N27.canon (· ≤ 3) false 1 z H₀) ∧
        (∀ q < H₀, Proofs.N27.canon (· ≤ 3) false 3 q H₀ → ∀ β < H₀, ∃ z, β < z ∧ z < H₀ ∧
          Proofs.N27.canon (· ≤ 3) false 1 z H₀ ∧ Proofs.N27.canon (· ≤ 3) false 3 q z)) :
    RnGeneralKappaRecursion.HardWallConverseN 3 := by
  by_contra hnot
  obtain ⟨H₀, hlt, hmin⟩ :=
    Walls3GlobalBoundBarrier.exists_leastNonPosWall_of_not_hardWallConverseN (by norm_num) hnot
  obtain ⟨hlim, hT1, hT3⟩ := htop H₀ hlt hmin
  have hH : 0 < H₀ := lt_of_le_of_ne zero_le (Ne.symm hlim.ne_bot)
  exact hmin.1 H₀ le_rfl (H₀ + 1) (lt_add_one H₀)
    (rowOne_succ_of_tailedCofinal_three (Proofs.N27.presents_canon (· ≤ 3) false) hH hT1 hT3)

end LogicUnity.CrossRepo.Walls3LaneTopType

#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.rowOne_succ_of_typeRealized
#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.rowOne_succ_iff_typeRealized
#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.hardWall_type_not_realized
#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.realizesTopType_of_tailedCofinal_three
#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.rowOne_succ_of_tailedCofinal_three
#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.rowOne_succ_of_rowThreeCofinal_three
#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.rowOne_succ_of_noRowTwoPred
#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.rowOne_succ_of_rowOnePred_cofinal_two
#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.hardWall_three_top_shape
#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.leastNonPosWall_three_top_shape
#print axioms LogicUnity.CrossRepo.Walls3LaneTopType.hardWallConverseN_three_of_top_cofinal
