import LogicUnity.CrossRepo.Walls3IsominimalCore
import LogicUnity.CrossRepo.Walls3PureBlockReduction
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import LogicUnity.CrossRepo.RnFiniteDiagramCap
import R1Calculator.Correctness

/-!
# Walls3IsoCoreDownwardCofinal: Pure-`R_n` Reflection Core, Downward-Closure Desert, and 3-Point Signed-Table Elimination for `WALLS3`

Advances Queue Target 2 (`WALLS3`: `HardWallConverseN 3`, downward closure and cofinality of
`IsoCoreN`) in `ROADMAP.md` (components 1, 3, 6, 9) without raising numerical thresholds alone:

1. **Exact `ReflectsInfN` Characterization of `wallSup` in Pure `R_n` (`n ≥ 1`):**
   - `IsIsoOnN rows n U f` (pure-`R_n` isomorphism on a finite set `U`) and `ReflectsInfN rows n κ`
     (pure-`R_n` `κ <₁ ∞`: every finite `X < κ`, `Y ≥ κ` reflects into `(X, κ)` via an
     `R_n`-isomorphism fixing `X`).
   - `reflectsInfN_iff_rowOne_all`: unconditionally for `presents (· ≤ n) false rows` (`1 ≤ n`),
     `ReflectsInfN rows n κ ↔ ∀ y, κ ≤ y → rows 1 κ y`.
   - `wallSup_isLeast_reflectsInfN`: `wallSup rows` is the exact least ordinal satisfying
     `ReflectsInfN rows n`, and `not_reflectsInfN_of_mem_isoCoreN` excludes all of `IsoCoreN`.

2. **Pure-`R_n` Carlson Theorem 5.12 & `EveryFinsetHasIsoCopyN` Bridge:**
   - `EveryFinsetHasIsoCopyN rows n`: every finite `U : Finset O` admits an `n`-isominimal
     isomorphic copy `U.image e`.
   - `everyFinsetHasIsoCopyN_implies_pointwiseLeast`: any such `e` is automatically the unique
     pointwise-least covering on `U`.
   - `everyFinsetHasIsoCopyN_implies_global_converse`: `EveryFinsetHasIsoCopyN rows n` ALONE
     (without assuming downward closure!) implies:
     * `∀ H, HardWall rows H → H ∈ IsoCoreN rows n`,
     * `∀ H, HardWall rows H → H ∈ PosMinSet rows n` (`HardWallConverseN n`),
     * `wallSup rows = coreBoundN n`,
     * `SignedMinSet rows n = PosMinSet rows n` (global equality),
     * `IsoCoreN rows n` is cofinal in `coreBoundN n`.
   - `core_least_outside_reflectsInfN`: pure-`R_n` Carlson Theorem 5.12 (downward closure +
     `EveryFinsetHasIsoCopyN` ⇒ `leastOutsideIsoCore` satisfies `ReflectsInfN`, hence
     `IsoCoreN rows n = Set.Iio (coreBoundN n)`).
   - `everyFinsetHasIsoCopyN_two`: unconditional verification at `n = 2` via `RnCarlson313.coord`.

3. **Unconditional Downward-Closure Obstruction & `[α₀, α₀ · ω)` Desert at `leastOutsideIsoCore`:**
   - `leastOutside_covering_drop`: for any `n`-isominimal `U` and `γ < α₀`, a covering of
     `U ∪ {α₀}` moves `α₀` into `(γ, α₀)` while keeping `u ≤ f u` on `U`.
   - `leastOutside_rowOne_cofinal_of_mem_isoCoreN`: if `β ∈ IsoCoreN rows n`, `α₀ < β`, and
     `rows 1 α₀ β`, then `α₀` has cofinal `rows 1`-predecessors below `α₀` (impossible if
     `Min1 (rows 1) α₀`).
   - `leastOutside_isPrincipal_add_of_isLimitOfHardWalls`: if `α₀` is least outside `IsoCoreN`
     and `IsLimitOfHardWalls rows α₀`, then `Ordinal.IsPrincipal (· + ·) α₀`.
   - `isoCoreN_disjoint_Ico_mul_omega_of_isLimitOfHardWalls`: if `α₀` is an additively principal
     limit of hard walls outside `IsoCoreN rows n`, then `IsoCoreN rows n` is completely disjoint
     from `[α₀, α₀ * ω)` (using `min1_shift_iff_N` + `shift_iff_N`).

4. **Unconditional Elimination of 3-Point Pure-Block Signed Tables in `WALLS3` (`size ≥ 4`):**
   - `leastNonPosWall_three_pureBlock_has_row3_edge`: any pure-block signed table for a least
     non-positive hard wall `H₀` in `R_3` must contain a strict `R 3`-edge (else `RnCarlson313`
     realizes it below `coreBound`).
   - `leastNonPosWall_pureBlock_has_interior_neg_edge`: for any `level ≥ 1`, any pure-block
     signed table starting at `prevWallSup rows H₀` must contain a negative edge strictly inside
     `{1, ..., m'}` (via `root (rows 1) (u 0)` replacement).
   - `leastNonPosWall_three_pureBlock_size_ge_four`: unconditionally in pure `R_3`, any
     pure-block signed table witnessing `IsLeastNonPosWall R 3 H₀` has `m' ≥ 3` (`size ≥ 4`),
     eliminating all 3-point pure-block signed tables.

5. **`R1Calculator` `< ε₀` Verification (`by decide`):**
   - Verifies the two 3-point `R₁` pure-block realizations `(ω², ω² + 1, ω² + 2)` and
     `(ω^ω, ω^ω + ω, ω^ω + ω + 1)`.
-/

namespace LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem root_le root_min)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3PureBlockReduction
open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma rows_le_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma rows_down_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows)
    {k j : ℕ} (hkl : k ≤ level) (hjk : j ≤ k) {a b : O}
    (h : rows k a b) : rows j a b :=
  Proofs.N61.presented_row_down hR (hjk.trans hkl) hkl hjk h

private lemma hardWall_not_rows_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (_hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := fun h =>
  hH u hu y hy (rows_down_pres hR hkl hk1 h)

/-! ### 1. Exact `ReflectsInfN` Characterization of `wallSup` in Pure `R_n` (`n ≥ 1`) -/

section ReflectsInfN

variable {rows : Rows} {n : ℕ}

/-- A pure-`R_n` isomorphism on a finite set `U : Finset O`: strictly order-preserving,
preserving and reflecting `rows k` for all `1 ≤ k ≤ n`. -/
def IsIsoOnN (rows : Rows) (n : ℕ) (U : Finset O) (f : O → O) : Prop :=
  StrictMonoOn f U ∧
  ∀ x ∈ U, ∀ y ∈ U, ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (f x) (f y) ↔ rows k x y)

lemma IsIsoOnN.toCoveringN {U : Finset O} {f : O → O} (hf : IsIsoOnN rows n U f) :
    IsCoveringN rows n U f :=
  ⟨hf.1, fun x hx y hy k hk1 hkn hr => (hf.2 x hx y hy k hk1 hkn).mpr hr⟩

lemma IsIsoOnN.injOn {U : Finset O} {f : O → O} (hf : IsIsoOnN rows n U f) :
    Set.InjOn f U :=
  hf.1.injOn

/-- Every `IsIsoOnN rows n U f` admits an inverse `g : O → O` that is an `R_n`-isomorphism on
`U.image f` with `g (f x) = x` on `U` and `f (g y) = y` on `U.image f`. -/
lemma IsIsoOnN.exists_inv {U : Finset O} {f : O → O} (hf : IsIsoOnN rows n U f) :
    ∃ g : O → O, IsIsoOnN rows n (U.image f) g ∧
      (∀ x ∈ U, g (f x) = x) ∧
      (∀ y ∈ U.image f, g y ∈ U ∧ f (g y) = y) := by
  let g : O → O := fun y =>
    if hy : ∃ x ∈ U, f x = y then hy.choose else 0
  have hg_img : ∀ y ∈ U.image f, g y ∈ U ∧ f (g y) = y := by
    intro y hy
    have hex : ∃ x ∈ U, f x = y := Finset.mem_image.mp hy
    simp only [g, dif_pos hex]
    exact hex.choose_spec
  have hg_left : ∀ x ∈ U, g (f x) = x := by
    intro x hx
    have hmem : f x ∈ U.image f := Finset.mem_image_of_mem f hx
    obtain ⟨hgU, hfg⟩ := hg_img (f x) hmem
    exact hf.injOn hgU hx hfg
  refine ⟨g, ⟨?_, ?_⟩, hg_left, hg_img⟩
  · intro y₁ hy₁ y₂ hy₂ hy
    obtain ⟨h1U, hf1⟩ := hg_img y₁ hy₁
    obtain ⟨h2U, hf2⟩ := hg_img y₂ hy₂
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with hEq | hlt
    · rw [← hf1, ← hf2, hEq] at hy
      exact lt_irrefl _ hy
    · have := hf.1 h2U h1U hlt
      rw [hf1, hf2] at this
      exact hy.not_gt this
  · intro y₁ hy₁ y₂ hy₂ k hk1 hkn
    obtain ⟨h1U, hf1⟩ := hg_img y₁ hy₁
    obtain ⟨h2U, hf2⟩ := hg_img y₂ hy₂
    have hiff := hf.2 (g y₁) h1U (g y₂) h2U k hk1 hkn
    rw [hf1, hf2] at hiff
    exact hiff.symm

/-- Pure-`R_n` reflection property `κ <₁ ∞`: every finite `X < κ` and finite `Y ≥ κ` reflect
simultaneously into `(X, κ)` via a pure-`R_n` isomorphism on `X ∪ Y` fixing `X`. -/
def ReflectsInfN (rows : Rows) (n : ℕ) (κ : O) : Prop :=
  ∀ (X Y : Finset O), (∀ x ∈ X, x < κ) → (∀ y ∈ Y, κ ≤ y) →
    ∃ f : O → O,
      (∀ x ∈ X, f x = x) ∧
      (∀ y ∈ Y, f y < κ ∧ ∀ x ∈ X, x < f y) ∧
      IsIsoOnN rows n (X ∪ Y) f

/-- Helper: build a quantifier-free `Matrix` encoding the exact signed pure-`R_n` type of a
function `w : ℕ → O` on indices `< N`. -/
private noncomputable def pairDiag (rows : Rows) (n : ℕ) (w : ℕ → O) (i j : ℕ) : Mx :=
  let ordMat : Mx :=
    if w i ≤ w j then .le i j else .neg (.le i j)
  (List.range n).foldl (fun acc r =>
    let atom : Mx :=
      if rows (r + 1) (w i) (w j) then .row (r + 1) i j else .neg (.row (r + 1) i j)
    .conj acc atom) ordMat

private lemma pairDiag_inScope {rows : Rows} {n N i j : ℕ} (hi : i < N) (hj : j < N)
    (w : ℕ → O) : (pairDiag rows n w i j).inScope N := by
  unfold pairDiag
  have hbase : (if w i ≤ w j then (OriginalProblems.Patterns.Matrix.le i j)
      else OriginalProblems.Patterns.Matrix.neg (.le i j)).inScope N := by
    split_ifs <;> exact ⟨hi, hj⟩
  have hfold : ∀ (L : List ℕ) (acc : Mx), acc.inScope N →
      (L.foldl (fun acc r =>
        let atom : Mx :=
          if rows (r + 1) (w i) (w j) then .row (r + 1) i j else .neg (.row (r + 1) i j)
        .conj acc atom) acc).inScope N := by
    intro L
    induction L with
    | nil => intro acc hacc; exact hacc
    | cons r rs ih =>
      intro acc hacc
      apply ih
      refine ⟨hacc, ?_⟩
      split_ifs <;> exact ⟨hi, hj⟩
  exact hfold (List.range n) _ hbase

private lemma pairDiag_eval {rows : Rows} {n i j : ℕ} (w u : ℕ → O) :
    (pairDiag rows n w i j).eval rows (· ≤ n) false u ↔
      (u i ≤ u j ↔ w i ≤ w j) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j)) := by
  unfold pairDiag
  have hfold : ∀ (L : List ℕ) (acc : Mx),
      (L.foldl (fun acc r =>
        let atom : Mx :=
          if rows (r + 1) (w i) (w j) then .row (r + 1) i j else .neg (.row (r + 1) i j)
        .conj acc atom) acc).eval rows (· ≤ n) false u ↔
        acc.eval rows (· ≤ n) false u ∧
        ∀ r ∈ L, ((r + 1 ≤ n ∧ rows (r + 1) (u i) (u j)) ↔ rows (r + 1) (w i) (w j)) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons r rs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [OriginalProblems.Patterns.Matrix.eval, List.mem_cons, forall_eq_or_imp]
      have hatom : (if rows (r + 1) (w i) (w j) then OriginalProblems.Patterns.Matrix.row (r + 1) i j
          else OriginalProblems.Patterns.Matrix.neg (.row (r + 1) i j)).eval rows (· ≤ n) false u ↔
          ((r + 1 ≤ n ∧ rows (r + 1) (u i) (u j)) ↔ rows (r + 1) (w i) (w j)) := by
        split_ifs with hr <;> simp [OriginalProblems.Patterns.Matrix.eval, hr]
      rw [hatom, and_assoc]
  rw [hfold]
  have hord : (if w i ≤ w j then OriginalProblems.Patterns.Matrix.le i j
      else OriginalProblems.Patterns.Matrix.neg (.le i j)).eval
      rows (· ≤ n) false u ↔ (u i ≤ u j ↔ w i ≤ w j) := by
    split_ifs with h <;> simp [OriginalProblems.Patterns.Matrix.eval, h]
  rw [hord]
  apply and_congr_right
  intro _
  constructor
  · intro h k hk1 hkn
    have hmem : k - 1 ∈ List.range n := List.mem_range.mpr (by omega)
    have h1 := h (k - 1) hmem
    have hkeq : k - 1 + 1 = k := by omega
    rw [hkeq] at h1
    simpa [hkn] using h1
  · intro h r hr
    have hrn : r + 1 ≤ n := by have := List.mem_range.mp hr; omega
    simpa [hrn] using h (r + 1) (by omega) hrn

private noncomputable def fullDiag (rows : Rows) (n N : ℕ) (w : ℕ → O) : Mx :=
  (List.range N).foldl (fun acc i =>
    (List.range N).foldl (fun acc' j => .conj acc' (pairDiag rows n w i j)) acc) (.eqn 0 0)

private lemma fullDiag_inScope {rows : Rows} {n N : ℕ} (hN : 0 < N) (w : ℕ → O) :
    (fullDiag rows n N w).inScope N := by
  unfold fullDiag
  have hinner : ∀ (i : ℕ), i < N → ∀ (L : List ℕ), (∀ j ∈ L, j < N) → ∀ (acc : Mx),
      acc.inScope N →
      (L.foldl (fun acc' j => OriginalProblems.Patterns.Matrix.conj acc' (pairDiag rows n w i j)) acc).inScope N := by
    intro i hi L
    induction L with
    | nil => intro _ acc hacc; exact hacc
    | cons j js ih =>
      intro hL acc hacc
      apply ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact ⟨hacc, pairDiag_inScope hi (hL j List.mem_cons_self) w⟩
  have houter : ∀ (L : List ℕ), (∀ i ∈ L, i < N) → ∀ (acc : Mx), acc.inScope N →
      (L.foldl (fun acc i =>
        (List.range N).foldl (fun acc' j => OriginalProblems.Patterns.Matrix.conj acc' (pairDiag rows n w i j)) acc)
        acc).inScope N := by
    intro L
    induction L with
    | nil => intro _ acc hacc; exact hacc
    | cons i is ih =>
      intro hL acc hacc
      apply ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact hinner i (hL i List.mem_cons_self) (List.range N)
        (fun j hj => List.mem_range.mp hj) acc hacc
  exact houter (List.range N) (fun i hi => List.mem_range.mp hi) (.eqn 0 0) ⟨hN, hN⟩

private lemma fullDiag_eval {rows : Rows} {n N : ℕ} (w u : ℕ → O) :
    (fullDiag rows n N w).eval rows (· ≤ n) false u ↔
      ∀ i < N, ∀ j < N,
        (u i ≤ u j ↔ w i ≤ w j) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j)) := by
  unfold fullDiag
  have hinner : ∀ (i : ℕ) (L : List ℕ) (acc : Matrix),
      (L.foldl (fun acc' j => Matrix.conj acc' (pairDiag rows n w i j)) acc).eval
        rows (· ≤ n) false u ↔
      acc.eval rows (· ≤ n) false u ∧
      ∀ j ∈ L, (u i ≤ u j ↔ w i ≤ w j) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j)) := by
    intro i L
    induction L with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [Matrix.eval, pairDiag_eval, List.mem_cons, forall_eq_or_imp, and_assoc]
  have houter : ∀ (L : List ℕ) (acc : Matrix),
      (L.foldl (fun acc i =>
        (List.range N).foldl (fun acc' j => Matrix.conj acc' (pairDiag rows n w i j)) acc)
        acc).eval rows (· ≤ n) false u ↔
      acc.eval rows (· ≤ n) false u ∧
      ∀ i ∈ L, ∀ j < N,
        (u i ≤ u j ↔ w i ≤ w j) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j)) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons i is ih =>
      intro acc
      rw [List.foldl_cons, ih, hinner]
      simp only [List.mem_range, List.mem_cons, forall_eq_or_imp, and_assoc]
  rw [houter]
  simp [Matrix.eval]

/-- **Exact reflection characterization (`reflectsInfN_iff_rowOne_all`):**
Unconditionally in any pure `R_n` (`1 ≤ n`), `ReflectsInfN rows n κ` holds iff
`∀ y, κ ≤ y → rows 1 κ y`. -/
theorem reflectsInfN_iff_rowOne_all
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) (κ : O) :
    ReflectsInfN rows n κ ↔ ∀ y : O, κ ≤ y → rows 1 κ y := by
  constructor
  · intro hrefl y hy
    rw [hR.2 1 one_pos hn κ y]
    refine ⟨hy, ?_⟩
    intro blocks hlen p_n p hp v hv
    match blocks with
    | [] => exact Iff.rfl
    | [m] =>
      change (∃ x : Fin m → O, (∀ i, x i < κ) ∧ ¬ evN rows n p (push m x v)) ↔
        (∃ x : Fin m → O, (∀ i, x i < y) ∧ ¬ evN rows n p (push m x v))
      constructor
      · rintro ⟨x, hx, hev⟩
        exact ⟨x, fun i => lt_of_lt_of_le (hx i) hy, hev⟩
      · rintro ⟨x, hx, hev⟩
        let S : Finset O :=
          ((Finset.range p_n).image v) ∪ ((Finset.univ : Finset (Fin m)).image x)
        let X : Finset O := S.filter (· < κ)
        let Y : Finset O := S.filter (κ ≤ ·)
        have hX : ∀ a ∈ X, a < κ := fun a ha => (Finset.mem_filter.mp ha).2
        have hY : ∀ b ∈ Y, κ ≤ b := fun b hb => (Finset.mem_filter.mp hb).2
        have hXY : ∀ z, z ∈ X ∪ Y ↔ z ∈ S := by
          intro z
          simp only [Finset.mem_union, X, Y, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hz
            rcases lt_or_ge z κ with hlt | hge
            · exact Or.inl ⟨hz, hlt⟩
            · exact Or.inr ⟨hz, hge⟩
        obtain ⟨f, hfix, hmap, hiso⟩ := hrefl X Y hX hY
        let x' : Fin m → O := fun i => f (x i)
        have hx'_lt : ∀ i, x' i < κ := by
          intro i
          have hmemS : x i ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
          rcases lt_or_ge (x i) κ with hlt | hge
          · have hmemX : x i ∈ X := Finset.mem_filter.mpr ⟨hmemS, hlt⟩
            simpa [x', hfix (x i) hmemX] using hlt
          · have hmemY : x i ∈ Y := Finset.mem_filter.mpr ⟨hmemS, hge⟩
            exact (hmap (x i) hmemY).1
        have hpush_mem : ∀ idx < m + p_n, push m x v idx ∈ X ∪ Y := by
          intro idx hidx
          rw [hXY]
          by_cases hm : idx < m
          · have : push m x v idx = x ⟨idx, hm⟩ := by simp [push, hm]
            rw [this]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_univ _))
          · have hjn : idx - m < p_n := by omega
            have : push m x v idx = v (idx - m) := by simp [push, hm]
            rw [this]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_range.mpr hjn))
        have hpush_eq : ∀ idx < m + p_n, push m x' v idx = f (push m x v idx) := by
          intro idx hidx
          by_cases hm : idx < m
          · simp [push, hm, x']
          · have hjn : idx - m < p_n := by omega
            have hmemX : v (idx - m) ∈ X := Finset.mem_filter.mpr
              ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_range.mpr hjn)),
               hv (idx - m) hjn⟩
            simp [push, hm, hfix (v (idx - m)) hmemX]
        have hSame : SameTypeN rows n (m + p_n) (push m x' v) (push m x v) := by
          intro i hi j hj
          rw [hpush_eq i hi, hpush_eq j hj]
          have hiU := hpush_mem i hi
          have hjU := hpush_mem j hj
          refine ⟨?_, fun k hk1 hkn => hiso.2 _ hiU _ hjU k hk1 hkn⟩
          exact hiso.1.le_iff_le hiU hjU
        have hp' : p.inScope (m + p_n) := by simpa using hp
        exact ⟨x', hx'_lt, fun h => hev ((eval_congrN hR p (m + p_n) _ _ hp' hSame).mp h)⟩
    | _ :: _ :: _ => simp at hlen
  · intro hall X Y hX hY
    by_cases hYne : Y.Nonempty
    · let m : ℕ := Y.card
      have hm : 0 < m := Finset.card_pos.mpr hYne
      let p_n : ℕ := X.card
      let eY : Fin m ≃o Y := Y.orderIsoOfFin rfl
      let eX : Fin p_n ≃o X := X.orderIsoOfFin rfl
      let wY : Fin m → O := fun i => (eY i).1
      let vX : ℕ → O := fun j => if hj : j < p_n then (eX ⟨j, hj⟩).1 else 0
      let b : O := Y.max' hYne + 1
      have hκb : κ ≤ b := (hY (Y.max' hYne) (Finset.max'_mem Y hYne)).trans (lt_add_one _).le
      have hrow1 : rows 1 κ b := hall b hκb
      have hNpos : 0 < m + p_n := by omega
      let w0 : ℕ → O := RnFiniteDiagramCap.assign wY vX
      let p : Matrix := fullDiag rows n (m + p_n) w0
      have hp_scope : p.inScope (m + p_n) := fullDiag_inScope hNpos w0
      have hvX_lt : ∀ j < p_n, vX j < κ := by
        intro j hj
        simp only [vX, dif_pos hj]
        exact hX _ (eX ⟨j, hj⟩).2
      have hreal_b : RnFiniteDiagramCap.RealizedBelow rows (· ≤ n) false m p vX b := by
        refine ⟨wY, ?_, ?_⟩
        · intro i
          exact (Finset.le_max' Y (wY i) (eY i).2).trans_lt (lt_add_one _)
        · rw [fullDiag_eval]
          intro i _ j _
          exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
      obtain ⟨uY, huY_lt, huY_eval⟩ :=
        (RnFiniteDiagramCap.finite_diagram_iff hR one_pos hn hrow1 m p_n p hp_scope vX hvX_lt).2
          hreal_b
      rw [fullDiag_eval] at huY_eval
      let u0 : ℕ → O := RnFiniteDiagramCap.assign uY vX
      let f : O → O := fun z =>
        if hz : z ∈ Y then uY (eY.symm ⟨z, hz⟩) else z
      have hfX : ∀ x ∈ X, f x = x := by
        intro x hx
        have hnotY : x ∉ Y := fun hxY => (hX x hx).not_ge (hY x hxY)
        simp [f, hnotY]
      have hfY : ∀ (y : O) (hy : y ∈ Y), f y = uY (eY.symm ⟨y, hy⟩) := fun y hy => by simp [f, hy]
      have hidx : ∀ z ∈ X ∪ Y, ∃ idx < m + p_n, w0 idx = z ∧ u0 idx = f z := by
        intro z hz
        rcases Finset.mem_union.mp hz with hzX | hzY
        · let j : Fin p_n := eX.symm ⟨z, hzX⟩
          refine ⟨m + j.val, by omega, ?_, ?_⟩
          · simp [w0, RnFiniteDiagramCap.assign, vX, j.isLt, j]
          · simp [u0, RnFiniteDiagramCap.assign, vX, j.isLt, j, hfX z hzX]
        · let i : Fin m := eY.symm ⟨z, hzY⟩
          refine ⟨i.val, by omega, ?_, ?_⟩
          · simp [w0, RnFiniteDiagramCap.assign, wY, i.isLt, i]
          · simp [u0, RnFiniteDiagramCap.assign, i.isLt, i, hfY z hzY]
      have hiso : IsIsoOnN rows n (X ∪ Y) f := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          obtain ⟨ia, hia, hwa, hua⟩ := hidx a ha
          obtain ⟨ib, hib, hwb, hub⟩ := hidx b hb
          have hle : u0 ib ≤ u0 ia ↔ w0 ib ≤ w0 ia := (huY_eval ib hib ia hia).1
          rw [hwa, hwb, hua, hub] at hle
          exact lt_of_not_ge (fun hge => hab.not_ge (hle.mp hge))
        · intro a ha b hb k hk1 hkn
          obtain ⟨ia, hia, hwa, hua⟩ := hidx a ha
          obtain ⟨ib, hib, hwb, hub⟩ := hidx b hb
          have hrows : rows k (u0 ia) (u0 ib) ↔ rows k (w0 ia) (w0 ib) :=
            (huY_eval ia hia ib hib).2 k hk1 hkn
          rwa [hwa, hwb, hua, hub] at hrows
      refine ⟨f, hfX, fun y hy => ⟨?_, fun x hx => ?_⟩, hiso⟩
      · rw [hfY y hy]; exact huY_lt _
      · rw [← hfX x hx]
        exact hiso.1 (Finset.mem_union_left Y hx) (Finset.mem_union_right X hy)
          ((hX x hx).trans_le (hY y hy))
    · rw [Finset.not_nonempty_iff_eq_empty] at hYne
      subst hYne
      refine ⟨id, fun _ _ => rfl, fun y hy => absurd hy (Finset.notMem_empty y), ?_⟩
      exact ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- **`wallSup rows` is the exact least ordinal satisfying `ReflectsInfN rows n`.** -/
theorem wallSup_isLeast_reflectsInfN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    ReflectsInfN rows n (wallSup rows) ∧
      ∀ α < wallSup rows, ¬ ReflectsInfN rows n α := by
  refine ⟨(reflectsInfN_iff_rowOne_all hR hn (wallSup rows)).mpr (fun y hy =>
    wallSup_rowOne_all hR hn hy), fun α hα hrefl => ?_⟩
  have hall := (reflectsInfN_iff_rowOne_all hR hn α).mp hrefl
  have hlim := isLimitOfHardWalls_wallSup hR hn
  obtain ⟨H, hαH, _, hHW⟩ := hlim.2 α hα
  exact hHW α hαH.le (H + 1) (lt_add_one H) (hall (H + 1) (hαH.le.trans (lt_add_one H).le))

/-- No element of `IsoCoreN rows n` can satisfy `ReflectsInfN rows n`. -/
theorem not_reflectsInfN_of_mem_isoCoreN {κ : O}
    (hcore : κ ∈ IsoCoreN rows n) : ¬ ReflectsInfN rows n κ := by
  intro hrefl
  obtain ⟨U, hκU, hIso⟩ := hcore
  let X := U.filter (· < κ)
  let Y := U.filter (κ ≤ ·)
  have hXY : X ∪ Y = U := by
    ext z
    simp only [Finset.mem_union, X, Y, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hz
      rcases lt_or_ge z κ with hlt | hge
      · exact Or.inl ⟨hz, hlt⟩
      · exact Or.inr ⟨hz, hge⟩
  obtain ⟨f, _, hmap, hiso⟩ := hrefl X Y (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
  rw [hXY] at hiso
  have hle : κ ≤ f κ := hIso f hiso.toCoveringN κ hκU
  have hlt : f κ < κ := (hmap κ (Finset.mem_filter.mpr ⟨hκU, le_rfl⟩)).1
  exact hle.not_gt hlt

end ReflectsInfN

/-! ### 2. Pure-`R_n` Carlson Theorem 5.12 & `EveryFinsetHasIsoCopyN` Bridge -/

section IsoCopyBridge

variable {rows : Rows} {n : ℕ}

/-- Every finite subset `U` of `Ordinal` has an `n`-isominimal pure-`R_n` isomorphic copy. -/
def EveryFinsetHasIsoCopyN (rows : Rows) (n : ℕ) : Prop :=
  ∀ U : Finset O, ∃ e : O → O, IsIsoOnN rows n U e ∧ IsominimalN rows n (U.image e)

/-- Every finite subset `U` of `Ordinal` has a pointwise-least `R_n`-covering. -/
def EveryFinsetHasPointwiseLeastCovN (rows : Rows) (n : ℕ) : Prop :=
  ∀ U : Finset O, ∃ f : O → O, IsCoveringN rows n U f ∧
    ∀ g : O → O, IsCoveringN rows n U g → ∀ x ∈ U, f x ≤ g x

/-- Any `n`-isominimal isomorphic copy `e` of `U` is automatically the unique pointwise-least
covering of `U`. -/
theorem isoCopy_is_pointwiseLeastCov {U : Finset O} {e : O → O}
    (he : IsIsoOnN rows n U e) (hiso : IsominimalN rows n (U.image e)) :
    IsCoveringN rows n U e ∧ ∀ g : O → O, IsCoveringN rows n U g → ∀ x ∈ U, e x ≤ g x := by
  refine ⟨he.toCoveringN, fun g hg x hx => ?_⟩
  obtain ⟨eInv, heInv, hleft, hright⟩ := he.exists_inv
  have hcomp : IsCoveringN rows n (U.image e) (g ∘ eInv) := by
    refine ⟨?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hy
      exact hg.1 _ (hright y₁ hy₁).1 _ (hright y₂ hy₂).1 (heInv.1 hy₁ hy₂ hy)
    · intro y₁ hy₁ y₂ hy₂ k hk1 hkn hr
      exact hg.2 _ (hright y₁ hy₁).1 _ (hright y₂ hy₂).1 k hk1 hkn
        ((heInv.2 y₁ hy₁ y₂ hy₂ k hk1 hkn).mpr hr)
  have hle := hiso (g ∘ eInv) hcomp (e x) (Finset.mem_image_of_mem e hx)
  simpa [Function.comp, hleft x hx] using hle

/-- `EveryFinsetHasIsoCopyN` implies `EveryFinsetHasPointwiseLeastCovN`. -/
theorem everyFinsetHasIsoCopyN_implies_pointwiseLeast
    (hCopy : EveryFinsetHasIsoCopyN rows n) :
    EveryFinsetHasPointwiseLeastCovN rows n := by
  intro U
  obtain ⟨e, he, hiso⟩ := hCopy U
  exact ⟨e, isoCopy_is_pointwiseLeastCov he hiso⟩

/-- **`EveryFinsetHasIsoCopyN` ALONE settles `HardWallConverseN`, `wallSup = coreBoundN`,
global `SignedMinSet = PosMinSet`, and cofinality of `IsoCoreN` (without downward closure!):**
If every finite `U` has an `n`-isominimal isomorphic copy, then every hard wall lies in
`IsoCoreN rows n` and in `PosMinSet rows n`, `wallSup rows = coreBoundN n`,
`SignedMinSet rows n = PosMinSet rows n`, and `IsoCoreN rows n` is cofinal in `coreBoundN n`. -/
theorem everyFinsetHasIsoCopyN_implies_global_converse
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    (hCopy : EveryFinsetHasIsoCopyN rows n) :
    (∀ H : O, HardWall rows H → H ∈ IsoCoreN rows n) ∧
    (∀ H : O, HardWall rows H → H ∈ PosMinSet rows n) ∧
    wallSup rows = coreBoundN n ∧
    SignedMinSet rows n = PosMinSet rows n ∧
    (∀ α < coreBoundN n, ∃ β ∈ IsoCoreN rows n, α < β) := by
  have hHW_core : ∀ H : O, HardWall rows H → H ∈ IsoCoreN rows n := by
    intro H hHW
    have hS : H ∈ SignedMinSet rows n := hardWall_subset_signedMinSet hR hn hHW
    obtain ⟨m, T, ⟨w, hw_mono, hw_real, hw_last⟩, hmin⟩ := hS
    let S : Finset O := (Finset.univ : Finset (Fin (m + 1))).image w
    obtain ⟨e, he, hiso⟩ := hCopy S
    let u : Fin (m + 1) → O := fun i => e (w i)
    have hu_mono : StrictMono u := fun i j hij =>
      he.1 (Finset.mem_image_of_mem w (Finset.mem_univ i))
        (Finset.mem_image_of_mem w (Finset.mem_univ j)) (hw_mono hij)
    have hu_real : RealizesTbl rows n m T u := by
      rw [← hw_real]
      funext i j
      refine Prod.ext ?_ ?_
      · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt,
          ↓reduceDIte]
        exact decide_eq_decide.2 (hu_mono.le_iff_le.trans hw_mono.le_iff_le.symm)
      · funext r
        simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt,
          ↓reduceDIte]
        exact decide_eq_decide.2 (he.2 (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i))
          (w j) (Finset.mem_image_of_mem w (Finset.mem_univ j)) (r.val + 1) (by omega) r.isLt)
    have hH_le : H ≤ e H := by
      have h := hmin u hu_real
      simpa [u, hw_last] using h
    have hH_mem : H ∈ S := hw_last ▸ Finset.mem_image_of_mem w (Finset.mem_univ (Fin.last m))
    have he_le : e H ≤ H := (isoCopy_is_pointwiseLeastCov he hiso).2 id
      ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ hr => hr⟩ H hH_mem
    have hEq : e H = H := le_antisymm he_le hH_le
    exact ⟨S.image e, hEq ▸ Finset.mem_image_of_mem e hH_mem, hiso⟩
  have hHW_pos : ∀ H : O, HardWall rows H → H ∈ PosMinSet rows n := fun H hHW =>
    hardWall_mem_posMinSet_of_mem_isoCoreN hR hn hHW (hHW_core H hHW)
  have hwallSup : wallSup rows = coreBoundN n := by
    rw [wallSup_eq_coreBoundN_iff hR hn]
    intro H hHW
    exact isoCoreN_subset_Iio_coreBoundN hR hn (hHW_core H hHW)
  have hEqSP : SignedMinSet rows n = PosMinSet rows n :=
    (signedMinSet_eq_posMinSet_iff hR hn).mpr ⟨fun H _ hHW => hHW_pos H hHW, hwallSup⟩
  have hcof : ∀ α < coreBoundN n, ∃ β ∈ IsoCoreN rows n, α < β := by
    intro α hα
    rw [← hwallSup] at hα
    obtain ⟨H, hαH, _, hHW⟩ := (isLimitOfHardWalls_wallSup hR hn).2 α hα
    exact ⟨H, hHW_core H hHW, hαH⟩
  exact ⟨hHW_core, hHW_pos, hwallSup, hEqSP, hcof⟩

/-- **Pure-`R_n` Carlson (2001) Theorem 5.12 (`core_least_outside_reflectsInfN`):**
If `IsoCoreN rows n` is downward closed and `EveryFinsetHasIsoCopyN rows n` holds, then the
least ordinal `κ` outside `IsoCoreN rows n` satisfies `ReflectsInfN rows n κ`, and
`κ = coreBoundN n = wallSup rows` with `IsoCoreN rows n = Set.Iio (coreBoundN n)`. -/
theorem core_least_outside_reflectsInfN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    (hdown : ∀ α β : O, α < β → β ∈ IsoCoreN rows n → α ∈ IsoCoreN rows n)
    (hCopy : EveryFinsetHasIsoCopyN rows n)
    {κ : O} (hκ_not : κ ∉ IsoCoreN rows n) (hbelow : ∀ α < κ, α ∈ IsoCoreN rows n) :
    ReflectsInfN rows n κ ∧ κ = coreBoundN n ∧ κ = wallSup rows ∧
      IsoCoreN rows n = Set.Iio (coreBoundN n) := by
  have hrefl : ReflectsInfN rows n κ := by
    intro X Y hX hY
    have hUX : ∃ P : Finset O, (∀ x ∈ X, x ∈ P) ∧ IsominimalN rows n P := by
      induction X using Finset.induction_on with
      | empty => exact ⟨∅, by simp, isominimalN_empty⟩
      | @insert a s _ ih =>
        obtain ⟨Ps, hPs, hPs_iso⟩ := ih (fun x hx => hX x (Finset.mem_insert_of_mem hx))
        obtain ⟨Pa, haPa, hPa_iso⟩ := hbelow a (hX a (Finset.mem_insert_self a s))
        refine ⟨Pa ∪ Ps, ?_, isominimalN_union hPa_iso hPs_iso⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Finset.mem_union_left Ps haPa
        · exact Finset.mem_union_right Pa (hPs x hxs)
    obtain ⟨P, hXP, hP_iso⟩ := hUX
    let S : Finset O := P ∪ Y
    obtain ⟨e, he, he_iso⟩ := hCopy S
    have hSstar_lt : ∀ z ∈ S.image e, z < κ := by
      intro z hz
      have hzCore : z ∈ IsoCoreN rows n := ⟨S.image e, hz, he_iso⟩
      by_contra hge
      push Not at hge
      rcases hge.eq_or_lt with rfl | hlt
      · exact hκ_not hzCore
      · exact hκ_not (hdown κ z hlt hzCore)
    have he_fixP : ∀ z ∈ P, e z = z := by
      intro z hz
      have hle : z ≤ e z :=
        hP_iso e (he.toCoveringN.mono Finset.subset_union_left) z hz
      have hge : e z ≤ z :=
        (isoCopy_is_pointwiseLeastCov he he_iso).2 id
          ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ hr => hr⟩ z (Finset.mem_union_left Y hz)
      exact le_antisymm hge hle
    have hXY_sub : X ∪ Y ⊆ S := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzX | hzY
      · exact Finset.mem_union_left Y (hXP z hzX)
      · exact Finset.mem_union_right P hzY
    refine ⟨e, fun x hx => he_fixP x (hXP x hx), fun y hy => ⟨?_, fun x hx => ?_⟩, ?_⟩
    · exact hSstar_lt (e y) (Finset.mem_image_of_mem e (Finset.mem_union_right P hy))
    · rw [← he_fixP x (hXP x hx)]
      exact he.1 (Finset.mem_union_left Y (hXP x hx)) (Finset.mem_union_right P hy)
        ((hX x hx).trans_le (hY y hy))
    · exact ⟨he.1.mono (Finset.coe_subset.mpr hXY_sub),
        fun a ha b hb k hk1 hkn => he.2 a (hXY_sub ha) b (hXY_sub hb) k hk1 hkn⟩
  have hwall_le : wallSup rows ≤ κ := by
    by_contra hlt
    push Not at hlt
    exact (wallSup_isLeast_reflectsInfN hR hn).2 κ hlt hrefl
  have hκ_le_cb : κ ≤ coreBoundN n := by
    by_contra hlt
    push Not at hlt
    have hcb : coreBoundN n ∈ IsoCoreN rows n := hbelow (coreBoundN n) hlt
    exact (lt_irrefl _) (Set.mem_Iio.mp (isoCoreN_subset_Iio_coreBoundN hR hn hcb))
  have hcb_le_wall : coreBoundN n ≤ wallSup rows := coreBoundN_le_wallSup hR hn
  have hκ_cb : κ = coreBoundN n := le_antisymm hκ_le_cb (hcb_le_wall.trans hwall_le)
  have hκ_wall : κ = wallSup rows := le_antisymm (hκ_le_cb.trans hcb_le_wall) hwall_le
  have hEq : IsoCoreN rows n = Set.Iio (coreBoundN n) := by
    apply Set.Subset.antisymm (isoCoreN_subset_Iio_coreBoundN hR hn)
    intro α hα
    exact hbelow α (hκ_cb.symm ▸ hα)
  exact ⟨hrefl, hκ_cb, hκ_wall, hEq⟩

/-- **Base-level verification (`n = 2`):**
`EveryFinsetHasIsoCopyN (canon (· ≤ 2) false) 2` holds unconditionally, witnessed by
`RnCarlson313.coord` on the induced level-2 code of any finite set `U`. -/
theorem everyFinsetHasIsoCopyN_two :
    EveryFinsetHasIsoCopyN (canon (· ≤ 2) false) 2 := by
  have hR2 := presents_canon (· ≤ 2) false
  have hcb2 : coreBoundN 2 = coreBound := coreBoundN_two_eq_coreBound
  have hAgree2 : ∀ {y : O}, y < coreBound → ∀ k, 1 ≤ k → k ≤ 2 → ∀ x,
      canon (· ≤ 2) false k x y ↔ RnCarlson313.rows k x y := by
    intro y hy k hk1 hk2 x
    have hy_le : y ≤ coreBoundN 2 := hcb2.symm ▸ hy.le
    have h1 := (all_row_coreAgreement_N hR2 (by decide : 1 ≤ 2) (fun _ _ h => h) y hy_le k hk2 x).2
    have h2 := (all_row_coreAgreement_N RnWilken313.presents_rows (by decide : 1 ≤ 2)
      (fun _ _ h => h) y hy_le k hk2 x).2
    have h3 : RnWilken313.rows k x y ↔ RnCarlson313.rows k x y := by
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact (RnCoreConverse313.agreement x y hy).1
      · exact (RnCoreConverse313.agreement x y hy).2
    exact (h1.trans h2.symm).trans h3
  intro U
  by_cases hU : U.Nonempty
  · have hcard : 0 < U.card := Finset.card_pos.mpr hU
    let m : ℕ := U.card - 1
    have hm : m + 1 = U.card := Nat.sub_add_cancel hcard
    let eOrd : Fin (m + 1) ≃o U := U.orderIsoOfFin hm.symm
    let w : Fin (m + 1) → O := fun i => (eOrd i).1
    have hw_mono : StrictMono w := fun i j hij => eOrd.strictMono hij
    have hw_mem : ∀ i, w i ∈ U := fun i => (eOrd i).2
    have hcode : ∃ c : ℕ, ∃ hsz : size c = m + 1, pattern 2 c ∧
        (∀ i j : Fin (m + 1), ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
          (rel c k (Fin.cast hsz.symm i).val (Fin.cast hsz.symm j).val ↔
            canon (· ≤ 2) false k (w i) (w j))) := by
      refine ⟨inducedCode (canon (· ≤ 2) false) 2 m w, induced_size,
        induced_pattern hR2 hw_mono, ?_⟩
      intro i j k _ hk2
      simpa only [Fin.val_cast] using induced_edge hR2 hw_mono (k := k) hk2 i j
    obtain ⟨c, hsz, hc, hrel_c⟩ := hcode
    let u : Fin (m + 1) → O := fun i => RnCarlson313.coord c (Fin.cast hsz.symm i)
    have hu_lt : ∀ i, u i < coreBound := by
      intro i
      obtain ⟨⟨g, hg_cov, hg_top⟩, _⟩ := RnCarlson313.valueIs_value hc
      have hle : u i ≤ RnCarlson313.value c :=
        (RnCarlson313.coord_le hc hg_cov (Fin.cast hsz.symm i)).trans (hg_top.2 ⟨_, rfl⟩)
      exact hle.trans_lt (RnCarlson313.value_lt_coreBound c)
    let f : O → O := fun z => if hz : z ∈ U then u (eOrd.symm ⟨z, hz⟩) else 0
    have hf_w : ∀ i, f (w i) = u i := by
      intro i
      simp only [f, hw_mem i, ↓reduceDIte]
      have hEq : eOrd.symm ⟨w i, hw_mem i⟩ = i := eOrd.symm_apply_apply i
      rw [hEq]
    have hf_iso : IsIsoOnN (canon (· ≤ 2) false) 2 U f := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        let ix := eOrd.symm ⟨x, hx⟩
        let iy := eOrd.symm ⟨y, hy⟩
        have hx' : w ix = x := congrArg Subtype.val (eOrd.apply_symm_apply ⟨x, hx⟩)
        have hy' : w iy = y := congrArg Subtype.val (eOrd.apply_symm_apply ⟨y, hy⟩)
        rw [← hx', ← hy', hf_w ix, hf_w iy]
        have hlt : ix < iy := by
          by_contra hge
          push Not at hge
          have := hw_mono.monotone hge
          rw [hx', hy'] at this
          exact hxy.not_ge this
        exact (RnCarlson313.coord_covers hc).1 (show Fin.cast hsz.symm ix < Fin.cast hsz.symm iy from hlt)
      · intro x hx y hy k hk1 hk2
        let ix := eOrd.symm ⟨x, hx⟩
        let iy := eOrd.symm ⟨y, hy⟩
        have hx' : w ix = x := congrArg Subtype.val (eOrd.apply_symm_apply ⟨x, hx⟩)
        have hy' : w iy = y := congrArg Subtype.val (eOrd.apply_symm_apply ⟨y, hy⟩)
        rw [← hx', ← hy', hf_w ix, hf_w iy]
        rw [hAgree2 (hu_lt iy) k hk1 hk2 (u ix)]
        have hedge := hrel_c ix iy k hk1 hk2
        have hex := RnCarlson313.exact_rows hc (Fin.cast hsz.symm ix) (Fin.cast hsz.symm iy)
        rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
        · exact hex.1.symm.trans hedge
        · exact hex.2.symm.trans hedge
    have hUimg_eq : U.image f = Finset.univ.image (RnCarlson313.coord c) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Fin.cast hsz.symm (eOrd.symm ⟨x, hx⟩), by simp [f, hx, u]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨w (Fin.cast hsz i), hw_mem _, by rw [hf_w]; simp [u]⟩
    have hUimg_iso : IsominimalN (canon (· ≤ 2) false) 2 (U.image f) := by
      have hCarlson := RnCarlson313.isominimal hc
      rw [← hUimg_eq] at hCarlson
      have hUimg_lt : ∀ z ∈ U.image f, z < coreBound := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        simp only [f, dif_pos hx]
        exact hu_lt _
      intro g hg
      have hg_cov_carlson : ∀ x ∈ U.image f, x ≤ g x := by
        -- Lift `g` below `coreBound` identically to `Iio_coreBound_subset_isoCoreN`
        by_cases hall : ∀ z ∈ U.image f, coreBound ≤ g z
        · intro x hx; exact (hUimg_lt x hx).le.trans (hall x hx)
        · push Not at hall
          let Ulow := (U.image f).filter (fun z => g z < coreBound)
          have hUlow_ne : Ulow.Nonempty := by
            obtain ⟨z, hz, hgz⟩ := hall
            exact ⟨z, Finset.mem_filter.mpr ⟨hz, hgz⟩⟩
          let M : O := (Ulow.image g).max' (hUlow_ne.image g)
          have hM_lt : M < coreBound := by
            refine (Finset.max'_lt_iff _ _).mpr fun y hy => ?_
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
            exact (Finset.mem_filter.mp hz).2
          obtain ⟨H, hH_unm, hMH⟩ :=
            RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound
              (RnUnmarkedCore313.add_one_lt_coreBound hM_lt)
          have hM_lt_H : M < H := (lt_add_one M).trans_le hMH
          have hH_lt : H < coreBound :=
            (RnUnmarkedCore313.mem_unmarkedMaxima_iff_carlsonHardWall.mp hH_unm).1
          have hH_wallC := (RnUnmarkedCore313.mem_unmarkedMaxima_iff_carlsonHardWall.mp hH_unm).2
          have hH_wallW : HardWall RnWilken313.rows H :=
            (RnUnmarkedCore313.carlsonHardWall_iff_wilken hH_lt).mp hH_wallC
          have hH_wall2 : HardWall (canon (· ≤ 2) false) H := by
            intro a ha b hb hr
            have hsucc_lt : H + 1 < coreBound := RnUnmarkedCore313.add_one_lt_coreBound hH_lt
            have hr1 : canon (· ≤ 2) false 1 a (H + 1) :=
              Proofs.N61.rowOne_between hR2 (by decide)
                (ha.trans (lt_add_one H).le) (Order.add_one_le_of_lt hb) hr
            have hr1_c := (hAgree2 hsucc_lt 1 le_rfl (by decide) a).mp hr1
            have hr1_w := (RnCoreConverse313.agreement a (H + 1) hsucc_lt).1.mpr hr1_c
            exact hH_wallW a ha (H + 1) (lt_add_one H) hr1_w
          let g' : O → O := fun z => if g z < coreBound then g z else H + z
          have hg'_lt : ∀ z ∈ U.image f, g' z < coreBound := by
            intro z hz
            dsimp only [g']
            split_ifs with hlt
            · exact hlt
            · exact RnUnmarkedCore313.add_lt_coreBound_of_hardWall hH_unm (hUimg_lt z hz)
          have hg'_cov : covers RnCarlson313.rows 2 c (fun i => g' (RnCarlson313.coord c i)) := by
            refine ⟨?_, ?_⟩
            · intro i j hij
              have hci : RnCarlson313.coord c i ∈ U.image f := by
                rw [hUimg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              have hcj : RnCarlson313.coord c j ∈ U.image f := by
                rw [hUimg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
              have hlt_ij : RnCarlson313.coord c i < RnCarlson313.coord c j :=
                (RnCarlson313.coord_covers hc).1 hij
              by_cases hgi : g (RnCarlson313.coord c i) < coreBound <;>
              by_cases hgj : g (RnCarlson313.coord c j) < coreBound
              · simp only [g', hgi, hgj, ↓reduceIte]
                exact hg.1 _ hci _ hcj hlt_ij
              · simp only [g', hgi, hgj, ↓reduceIte]
                have hleM : g (RnCarlson313.coord c i) ≤ M :=
                  Finset.le_max' _ _ (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨hci, hgi⟩))
                exact (hleM.trans_lt hM_lt_H).trans_le le_self_add
              · exact absurd ((hg.1 _ hci _ hcj hlt_ij).trans hgj) hgi
              · simp only [g', hgi, hgj, ↓reduceIte]
                exact (add_lt_add_iff_left H).mpr hlt_ij
            · intro k hk i j hrel
              have hci : RnCarlson313.coord c i ∈ U.image f := by
                rw [hUimg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              have hcj : RnCarlson313.coord c j ∈ U.image f := by
                rw [hUimg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · have hle_ij : i ≤ j := hrel
                rcases hle_ij.lt_or_eq with hlt | rfl
                · have hlt_ij : RnCarlson313.coord c i < RnCarlson313.coord c j :=
                    (RnCarlson313.coord_covers hc).1 hlt
                  by_cases hgi : g (RnCarlson313.coord c i) < coreBound <;>
                  by_cases hgj : g (RnCarlson313.coord c j) < coreBound
                  · simp only [g', hgi, hgj, ↓reduceIte]
                    exact (hg.1 _ hci _ hcj hlt_ij).le
                  · simp only [g', hgi, hgj, ↓reduceIte]
                    have hleM : g (RnCarlson313.coord c i) ≤ M :=
                      Finset.le_max' _ _ (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨hci, hgi⟩))
                    exact ((hleM.trans_lt hM_lt_H).trans_le le_self_add).le
                  · exact absurd ((hg.1 _ hci _ hcj hlt_ij).trans hgj) hgi
                  · simp only [g', hgi, hgj, ↓reduceIte]
                    exact ((add_lt_add_iff_left H).mpr hlt_ij).le
                · exact le_rfl
              · have hrC : RnCarlson313.rows k (RnCarlson313.coord c i) (RnCarlson313.coord c j) :=
                  (RnCarlson313.coord_covers hc).2 k hk i j hrel
                have hr2 : canon (· ≤ 2) false k (RnCarlson313.coord c i) (RnCarlson313.coord c j) :=
                  (hAgree2 (hUimg_lt _ hcj) k hkpos hk _).mpr hrC
                have hgr2 : canon (· ≤ 2) false k (g (RnCarlson313.coord c i)) (g (RnCarlson313.coord c j)) :=
                  hg.2 _ hci _ hcj k hkpos hk hr2
                by_cases hgi : g (RnCarlson313.coord c i) < coreBound <;>
                by_cases hgj : g (RnCarlson313.coord c j) < coreBound
                · simp only [g', hgi, hgj, ↓reduceIte]
                  exact (hAgree2 hgj k hkpos hk _).mp hgr2
                · have hleM : g (RnCarlson313.coord c i) ≤ M :=
                    Finset.le_max' _ _ (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨hci, hgi⟩))
                  exact absurd hgr2 (hardWall_not_rows_pres hR2 (by decide) hH_wall2 hkpos hk
                    (hleM.trans_lt hM_lt_H).le (hH_lt.trans_le (le_of_not_gt hgj)))
                · have hle_g : g (RnCarlson313.coord c i) ≤ g (RnCarlson313.coord c j) :=
                    rows_le_pres hR2 hk hgr2
                  exact absurd (hle_g.trans_lt hgj) hgi
                · simp only [g', hgi, hgj, ↓reduceIte]
                  have hle_c : RnCarlson313.coord c i ≤ RnCarlson313.coord c j :=
                    rows_le_pres hR2 hk hr2
                  have hr2_shift : canon (· ≤ 2) false k (H + RnCarlson313.coord c i) (H + RnCarlson313.coord c j) :=
                    (shift_iff_N hR2 (by decide) hH_wall2 _ _ hle_c k hkpos hk).mpr hr2
                  exact (hAgree2 (RnUnmarkedCore313.add_lt_coreBound_of_hardWall hH_unm (hUimg_lt _ hcj))
                    k hkpos hk _).mp hr2_shift
          intro x hx
          have hx' : x ∈ Finset.univ.image (RnCarlson313.coord c) := hUimg_eq ▸ hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
          have hle := RnCarlson313.coord_le hc hg'_cov i
          by_cases hgi : g (RnCarlson313.coord c i) < coreBound
          · simpa only [g', hgi, ↓reduceIte] using hle
          · exact (hUimg_lt _ hx).le.trans (le_of_not_gt hgi)
      exact hg_cov_carlson
    exact ⟨f, hf_iso, hUimg_iso⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    subst hU
    exact ⟨id, ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => Iff.rfl⟩, by simpa using isominimalN_empty⟩

end IsoCopyBridge

/-! ### 3. Unconditional Downward-Closure Obstruction & `[α₀, α₀ · ω)` Desert at `leastOutsideIsoCore` -/

section DownwardClosureObstruction

variable {rows : Rows} {n : ℕ}

/-- **Covering-drop lemma at `leastOutsideIsoCore` (`leastOutside_covering_drop`):**
If `α₀` is the least ordinal outside `IsoCoreN rows n` (`∀ x < α₀, x ∈ IsoCoreN rows n` and
`α₀ ∉ IsoCoreN rows n`), then for any `n`-isominimal finite set `U` and any `γ < α₀`, there
exists a covering `f` of `U ∪ {α₀}` such that `γ < f α₀ < α₀` and `∀ u ∈ U, u ≤ f u`. -/
theorem leastOutside_covering_drop
    {α₀ : O} (hnot : α₀ ∉ IsoCoreN rows n) (hbelow : ∀ x < α₀, x ∈ IsoCoreN rows n)
    {U : Finset O} (hU : IsominimalN rows n U) {γ : O} (hγ : γ < α₀) :
    ∃ f : O → O, IsCoveringN rows n (insert α₀ U) f ∧
      γ < f α₀ ∧ f α₀ < α₀ ∧ ∀ u ∈ U, u ≤ f u := by
  obtain ⟨W, hγW, hW⟩ := hbelow γ hγ
  let U' : Finset O := U ∪ W
  have hU' : IsominimalN rows n U' := isominimalN_union hU hW
  have hnot_iso : ¬ IsominimalN rows n (insert α₀ U') := fun h =>
    hnot ⟨insert α₀ U', Finset.mem_insert_self α₀ U', h⟩
  unfold IsominimalN at hnot_iso
  push Not at hnot_iso
  obtain ⟨f, hf, z, hz, hfz⟩ := hnot_iso
  have hfU' : ∀ u ∈ U', u ≤ f u := hU' f (hf.mono (Finset.subset_insert α₀ U'))
  have hz_eq : z = α₀ := by
    rcases Finset.mem_insert.mp hz with rfl | hzU'
    · rfl
    · exact absurd (hfU' z hzU') hfz.not_ge
  rw [hz_eq] at hfz
  have hγ_le : γ ≤ f γ := hfU' γ (Finset.mem_union_right U hγW)
  have hfγ_lt : f γ < f α₀ :=
    hf.1 γ (Finset.mem_insert_of_mem (Finset.mem_union_right U hγW))
      α₀ (Finset.mem_insert_self α₀ U') hγ
  have hf_sub : IsCoveringN rows n (insert α₀ U) f := by
    refine hf.mono fun x hx => ?_
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · exact Finset.mem_insert_self x U'
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left W hxU)
  exact ⟨f, hf_sub, hγ_le.trans_lt hfγ_lt, hfz, fun u hu => hfU' u (Finset.mem_union_left W hu)⟩

/-- **Cofinal `rows 1`-predecessor barrier (`leastOutside_rowOne_cofinal_of_mem_isoCoreN`):**
If `α₀` is least outside `IsoCoreN rows n` and some `β ∈ IsoCoreN rows n` above `α₀` receives
`rows 1 α₀ β`, then `α₀` has cofinally many strict `rows 1`-predecessors below `α₀`.
In particular, if `Min1 (rows 1) α₀`, then NO `β ∈ IsoCoreN rows n` with `α₀ < β` can satisfy
`rows 1 x β` for any `x ≤ α₀`. -/
theorem leastOutside_rowOne_cofinal_of_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ : O} (hnot : α₀ ∉ IsoCoreN rows n) (hbelow : ∀ x < α₀, x ∈ IsoCoreN rows n)
    {β : O} (hβ : β ∈ IsoCoreN rows n) (hαβ : α₀ < β) (hr1 : rows 1 α₀ β) :
    ∀ γ < α₀, ∃ x : O, γ < x ∧ x < α₀ ∧ rows 1 x α₀ := by
  obtain ⟨U, hβU, hU⟩ := hβ
  intro γ hγ
  obtain ⟨f, hf, hγf, hfα, hfU⟩ := leastOutside_covering_drop hnot hbelow hU hγ
  have hfr : rows 1 (f α₀) (f β) :=
    hf.2 α₀ (Finset.mem_insert_self α₀ U) β (Finset.mem_insert_of_mem hβU) 1 le_rfl hn hr1
  have hβle : β ≤ f β := hfU β hβU
  have hr_mid : rows 1 (f α₀) α₀ :=
    Proofs.N61.rowOne_between hR hn hfα.le (hαβ.le.trans hβle) hfr
  exact ⟨f α₀, hγf, hfα, hr_mid⟩

/-- If `Min1 (rows 1) α₀` holds at `α₀` (least outside `IsoCoreN rows n`), then no `x ≤ α₀`
can reach any `β ∈ IsoCoreN rows n` above `α₀` by `rows 1`. -/
theorem leastOutside_min1_no_rowOne_to_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ : O} (hnot : α₀ ∉ IsoCoreN rows n) (hbelow : ∀ x < α₀, x ∈ IsoCoreN rows n)
    (hmin1 : Min1 (rows 1) α₀)
    {x β : O} (hx : x ≤ α₀) (hβ : β ∈ IsoCoreN rows n) (hαβ : α₀ < β) :
    ¬ rows 1 x β := by
  intro hr1
  rcases hx.lt_or_eq with hlt | hx_eq
  · exact hmin1 x hlt (Proofs.N61.rowOne_between hR hn hlt.le hαβ.le hr1)
  · rw [hx_eq] at hr1
    have hα0 : 0 < α₀ := by
      by_contra h0
      have hEq : α₀ = 0 := le_antisymm (le_of_not_gt h0) (zero_le : 0 ≤ α₀)
      rw [hEq] at hαβ hr1
      exact hardWall_not_rows_pres hR hn (hardWall_zero_N hR hn) le_rfl hn le_rfl hαβ hr1
    obtain ⟨w, _, hwα, hrw⟩ :=
      leastOutside_rowOne_cofinal_of_mem_isoCoreN hR hn hnot hbelow hβ hαβ hr1 0 hα0
    exact hmin1 w hwα hrw

/-- Hard-wall shift closure of `IsominimalN` without requiring `0 ∉ U`:
for any hard wall `H`, any `n`-isominimal `V ∋ H`, and any `n`-isominimal `U`,
`V ∪ U.image (H + ·)` is `n`-isominimal. -/
private theorem isominimalN_shift_union_of_hardWall_any
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hHW : HardWall rows H)
    {V U : Finset O} (hV : IsominimalN rows n V) (hHV : H ∈ V)
    (hU : IsominimalN rows n U) :
    IsominimalN rows n (V ∪ U.image (H + ·)) := by
  let W : Finset O := V ∪ U.image (H + ·)
  intro f hf
  have hfV : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
  have hH_le : H ≤ f H := hfV H hHV
  have hH_le_fHu : ∀ u ∈ U, H ≤ f (H + u) := by
    intro u hu
    rcases eq_zero_or_pos u with rfl | hu0
    · simpa using hH_le
    · have hlt : H < H + u := lt_add_of_pos_right H hu0
      have hmem : H + u ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem (H + ·) hu)
      exact (hH_le.trans_lt (hf.1 H (Finset.mem_union_left _ hHV) (H + u) hmem hlt)).le
  let g : O → O := fun u => f (H + u) - H
  have hg_eq : ∀ u ∈ U, H + g u = f (H + u) :=
    fun u hu => Ordinal.add_sub_cancel_of_le (hH_le_fHu u hu)
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hHx : H + x ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hx)
      have hHy : H + y ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hy)
      have hflt : f (H + x) < f (H + y) :=
        hf.1 (H + x) hHx (H + y) hHy ((add_lt_add_iff_left H).mpr hxy)
      rw [← hg_eq x hx, ← hg_eq y hy] at hflt
      exact (add_lt_add_iff_left H).mp hflt
    · intro x hx y hy k hk1 hkn hr
      have hxy : x ≤ y := rows_le_pres hR hkn hr
      have hHx : H + x ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hx)
      have hHy : H + y ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hy)
      have hHr : rows k (H + x) (H + y) :=
        (shift_iff_N hR hn hHW y x hxy k hk1 hkn).mpr hr
      have hfr : rows k (f (H + x)) (f (H + y)) := hf.2 (H + x) hHx (H + y) hHy k hk1 hkn hHr
      rw [← hg_eq x hx, ← hg_eq y hy] at hfr
      have hg_le : g x ≤ g y :=
        (add_le_add_iff_left H).mp (rows_le_pres hR hkn hfr)
      exact (shift_iff_N hR hn hHW (g y) (g x) hg_le k hk1 hkn).mp hfr
  have hg_ge : ∀ u ∈ U, u ≤ g u := hU g hg_cov
  intro x hx
  rcases Finset.mem_union.mp hx with hxV | hxImg
  · exact hfV x hxV
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxImg
    rw [← hg_eq u hu]
    exact (add_le_add_iff_left H).mpr (hg_ge u hu)

/-- **Additive principality of a limit-of-hard-walls `leastOutsideIsoCore`:**
If `α₀` is the least ordinal outside `IsoCoreN rows n` and `IsLimitOfHardWalls rows α₀`,
then `Ordinal.IsPrincipal (· + ·) α₀` holds unconditionally. -/
theorem leastOutside_isPrincipal_add_of_isLimitOfHardWalls
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ : O} (hnot : α₀ ∉ IsoCoreN rows n) (hbelow : ∀ x < α₀, x ∈ IsoCoreN rows n)
    (hlim : IsLimitOfHardWalls rows α₀) :
    Ordinal.IsPrincipal (· + ·) α₀ := by
  rw [Ordinal.isPrincipal_add_iff_add_left_eq_self]
  intro x hx
  obtain ⟨H, hxH, hHα, hHW⟩ := hlim.2 x hx
  have hsub_ge : α₀ ≤ α₀ - H := by
    by_contra hlt
    push Not at hlt
    obtain ⟨V, hHV, hV⟩ := hbelow H hHα
    obtain ⟨U, hsubU, hU⟩ := hbelow (α₀ - H) hlt
    exact hnot ⟨V ∪ U.image (H + ·), by
      rw [← Ordinal.add_sub_cancel_of_le hHα.le]
      exact Finset.mem_union_right V (Finset.mem_image_of_mem (H + ·) hsubU),
      isominimalN_shift_union_of_hardWall_any hR hn hHW hV hHV hU⟩
  have hH_add : H + α₀ = α₀ := by
    have h1 : H + (α₀ - H) = α₀ := Ordinal.add_sub_cancel_of_le hHα.le
    have h2 : α₀ - H = α₀ := le_antisymm (Ordinal.sub_le_self α₀ H) hsub_ge
    rwa [h2] at h1
  exact le_antisymm ((add_le_add hxH.le le_rfl).trans hH_add.le) le_add_self

/-- Helper: for an additively principal ordinal `α₀`, every `H < α₀` and `d < α₀ * ω` satisfy
`H + d < α₀ + d`. -/
private lemma add_lt_add_right_of_principal_mul_omega
    {α₀ H d : O} (hP : Ordinal.IsPrincipal (· + ·) α₀) (hH : H < α₀) (hd : d < α₀ * ω) :
    H + d < α₀ + d := by
  have hα0 : 0 < α₀ := (zero_le : 0 ≤ H).trans_lt hH
  have hN := Ordinal.isNormal_mul_right hα0
  have hsup : α₀ * ω = ⨆ k : ℕ, α₀ * (k : O) := by
    rw [← Ordinal.iSup_natCast]
    exact hN.map_iSup ⟨ω, by rintro _ ⟨k, rfl⟩; exact (Ordinal.natCast_lt_omega0 k).le⟩
  rw [hsup] at hd
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hd
  clear hd
  have hmul_comm_one : ∀ m : ℕ, α₀ * ((m + 1 : ℕ) : O) = α₀ + α₀ * (m : O) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have h1 : α₀ * ((m + 1 + 1 : ℕ) : O) = α₀ * ((m + 1 : ℕ) : O) + α₀ := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have h2 : α₀ * ((m + 1 : ℕ) : O) = α₀ * (m : O) + α₀ := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [h1, ihm, add_assoc, ← h2, ihm]
  revert d
  induction k with
  | zero =>
    intro d hd
    simp only [Nat.cast_zero, mul_zero] at hd
    exact absurd hd (not_lt_of_ge (zero_le : 0 ≤ d))
  | succ k ih =>
    intro d hd
    rcases lt_or_ge d α₀ with hdα | hαd
    · exact (hP hH hdα).trans_le le_self_add
    · have hHα : H + α₀ = α₀ := (Ordinal.isPrincipal_add_iff_add_left_eq_self.1 hP) H hH
      let d' : O := d - α₀
      have hd_eq : α₀ + d' = d := Ordinal.add_sub_cancel_of_le hαd
      have hd'_lt : d' < α₀ * (k : O) := by
        rw [hmul_comm_one k, ← hd_eq] at hd
        exact (add_lt_add_iff_left α₀).mp hd
      have h1 : H + d = d := by
        calc H + d = H + (α₀ + d') := by rw [hd_eq]
          _ = (H + α₀) + d' := (add_assoc H α₀ d').symm
          _ = α₀ + d' := by rw [hHα]
          _ = d := hd_eq
      rw [h1, ← hd_eq]
      have h2 : d' < α₀ + d' := by
        have hlt_step := ih hd'_lt
        exact le_add_self.trans_lt hlt_step
      exact (add_lt_add_iff_left α₀).mpr h2

/-- Helper: every strict limit of hard walls is `Min1 (rows 1)`. -/
private lemma min1_of_isLimitOfHardWalls
    {σ : O} (hlim : IsLimitOfHardWalls rows σ) : Min1 (rows 1) σ := by
  intro u hu hr
  obtain ⟨H, huH, hHσ, hHW⟩ := hlim.2 u hu
  exact hHW u huH.le σ hHσ hr

/-- **Unconditional `[α₀, α₀ · ω)` desert theorem (`isoCoreN_disjoint_Ico_mul_omega_of_isLimitOfHardWalls`):**
In any pure `R_n` (`1 ≤ n`), if `α₀` is an additively principal limit of hard walls outside
`IsoCoreN rows n`, then NO ordinal in `[α₀, α₀ * ω)` belongs to `IsoCoreN rows n`. -/
theorem isoCoreN_disjoint_Ico_mul_omega_of_isLimitOfHardWalls
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ : O} (hnot : α₀ ∉ IsoCoreN rows n)
    (hlim : IsLimitOfHardWalls rows α₀) (hP : Ordinal.IsPrincipal (· + ·) α₀) :
    ∀ y : O, α₀ ≤ y → y < α₀ * ω → y ∉ IsoCoreN rows n := by
  have hmin1 : Min1 (rows 1) α₀ := min1_of_isLimitOfHardWalls hlim
  intro y hαy hyω hyCore
  rcases hαy.eq_or_lt with rfl | hαy_lt
  · exact hnot hyCore
  · obtain ⟨U, hyU, hIso⟩ := hyCore
    have hα_not_U : α₀ ∉ U := fun h => hnot ⟨U, h, hIso⟩
    let Ulow : Finset O := U.filter (· < α₀)
    have hH_ex : ∃ H : O, (∀ x ∈ Ulow, x < H) ∧ H < α₀ ∧ HardWall rows H := by
      by_cases hne : Ulow.Nonempty
      · let M : O := Ulow.max' hne
        have hM_lt : M < α₀ := (Finset.max'_lt_iff Ulow hne).mpr fun x hx =>
          (Finset.mem_filter.mp hx).2
        obtain ⟨H, hMH, hHα, hHW⟩ := hlim.2 M hM_lt
        exact ⟨H, fun x hx => (Finset.le_max' Ulow x hx).trans_lt hMH, hHα, hHW⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        obtain ⟨H, _, hHα, hHW⟩ := hlim.2 0 hlim.1
        exact ⟨H, fun x hx => absurd (hne ▸ hx) (Finset.notMem_empty x), hHα, hHW⟩
    obtain ⟨H, hUlow_H, hHα, hHW⟩ := hH_ex
    let g : O → O := fun z => if z < α₀ then z else H + (z - α₀)
    have hg_cov : IsCoveringN rows n U g := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        by_cases haα : a < α₀ <;> by_cases hbα : b < α₀
        · simp only [g, haα, hbα, ↓reduceIte]; exact hab
        · simp only [g, haα, hbα, ↓reduceIte]
          have haH : a < H := hUlow_H a (Finset.mem_filter.mpr ⟨ha, haα⟩)
          exact haH.trans_le le_self_add
        · exact absurd (hab.trans hbα) haα
        · simp only [g, haα, hbα, ↓reduceIte]
          have hαa : α₀ < a := lt_of_le_of_ne (le_of_not_gt haα) (fun h => hα_not_U (h ▸ ha))
          have hαb : α₀ < b := hαa.trans hab
          have hsub_lt : a - α₀ < b - α₀ := by
            have h1 := Ordinal.add_sub_cancel_of_le hαa.le
            have h2 := Ordinal.add_sub_cancel_of_le hαb.le
            rw [← h1, ← h2] at hab
            exact (add_lt_add_iff_left α₀).mp hab
          exact (add_lt_add_iff_left H).mpr hsub_lt
      · intro a ha b hb k hk1 hkn hr
        have hab : a ≤ b := rows_le_pres hR hkn hr
        by_cases haα : a < α₀ <;> by_cases hbα : b < α₀
        · simp only [g, haα, hbα, ↓reduceIte]; exact hr
        · exfalso
          exact min1_not_rows_lt_N hR hn hmin1 hk1 hkn haα (le_of_not_gt hbα) hr
        · exact absurd (hab.trans_lt hbα) haα
        · simp only [g, haα, hbα, ↓reduceIte]
          have hαa : α₀ < a := lt_of_le_of_ne (le_of_not_gt haα) (fun h => hα_not_U (h ▸ ha))
          have hαb : α₀ < b := hαa.trans_le hab
          have hda_pos : 0 < a - α₀ := by
            by_contra h0
            have hEq : a - α₀ = 0 := le_antisymm (le_of_not_gt h0) (zero_le : 0 ≤ a - α₀)
            have h1 := Ordinal.add_sub_cancel_of_le hαa.le
            rw [hEq, add_zero] at h1
            exact hαa.ne h1
          have hsub_le : a - α₀ ≤ b - α₀ := by
            have h1 := Ordinal.add_sub_cancel_of_le hαa.le
            have h2 := Ordinal.add_sub_cancel_of_le hαb.le
            rw [← h1, ← h2] at hab
            exact (add_le_add_iff_left α₀).mp hab
          have hr_raw : rows k (a - α₀) (b - α₀) := by
            have h1 := Ordinal.add_sub_cancel_of_le hαa.le
            have h2 := Ordinal.add_sub_cancel_of_le hαb.le
            rw [← h1, ← h2] at hr
            exact (min1_shift_iff_N hR hn hmin1 (b - α₀) (a - α₀) hda_pos hsub_le k hk1 hkn).mp hr
          exact (shift_iff_N hR hn hHW (b - α₀) (a - α₀) hsub_le k hk1 hkn).mpr hr_raw
    have hy_le : y ≤ g y := hIso g hg_cov y hyU
    have hgy_eq : g y = H + (y - α₀) := by simp [g, hαy_lt.not_gt]
    rw [hgy_eq] at hy_le
    have hdy_lt : y - α₀ < α₀ * ω := (Ordinal.sub_le_self y α₀).trans_lt hyω
    have hlt := add_lt_add_right_of_principal_mul_omega hP hHα hdy_lt
    rw [Ordinal.add_sub_cancel_of_le hαy_lt.le] at hlt
    exact hlt.not_ge hy_le

/-- Corollary for `α₀ = leastOutsideIsoCore`: if `α₀` is least outside `IsoCoreN rows n` and
is a limit of hard walls, then `IsoCoreN rows n` has zero elements in `[α₀, α₀ * ω)`. -/
theorem leastOutside_desert_mul_omega
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ : O} (hnot : α₀ ∉ IsoCoreN rows n) (hbelow : ∀ x < α₀, x ∈ IsoCoreN rows n)
    (hlim : IsLimitOfHardWalls rows α₀) :
    Ordinal.IsPrincipal (· + ·) α₀ ∧
      ∀ y : O, α₀ ≤ y → y < α₀ * ω → y ∉ IsoCoreN rows n := by
  have hP := leastOutside_isPrincipal_add_of_isLimitOfHardWalls hR hn hnot hbelow hlim
  exact ⟨hP, isoCoreN_disjoint_Ico_mul_omega_of_isLimitOfHardWalls hR hn hnot hlim hP⟩

end DownwardClosureObstruction

/-! ### 4. Unconditional Elimination of 3-Point Pure-Block Signed Tables in `WALLS3` (`size ≥ 4`) -/

section PureBlockSizeFour

variable {rows : Rows} {level : ℕ}

/-- **Every pure-block signed table for `IsLeastNonPosWall R 3 H₀` contains a strict `R 3`-edge:**
If `(T', w')` had no strict `R 3`-edges, then `RnCarlson313.coord` on the induced level-2 code
would realize `T'` strictly below `coreBound`, forcing `H₀ < coreBound` and hence
`H₀ ∈ PosMinSet R 3`, contradiction. -/
theorem leastNonPosWall_three_pureBlock_has_row3_edge
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {m' : ℕ} {T' : TblN 3 (m' + 1)} {w' : Fin (m' + 1) → O}
    (hT' : IsSignedMinOf R 3 m' T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 m' T' w') :
    ∃ i j : Fin (m' + 1), i < j ∧ R 3 (w' i) (w' j) := by
  by_contra hno3
  push Not at hno3
  have hcb2 : coreBoundN 2 = coreBound := coreBoundN_two_eq_coreBound
  have hA2 : ∀ k, 1 ≤ k → k ≤ 2 → (· ≤ 3) k := fun k _ hk => by omega
  have hAgree : ∀ {y : O}, y < coreBound → ∀ k, 1 ≤ k → k ≤ 2 → ∀ x,
      R k x y ↔ RnCarlson313.rows k x y := by
    intro y hy k hk1 hk2 x
    have hy_le : y ≤ coreBoundN 2 := hcb2.symm ▸ hy.le
    have h1 := (all_row_coreAgreement_N hR (by decide : 1 ≤ 2) hA2 y hy_le k hk2 x).2
    have h2 := (all_row_coreAgreement_N RnWilken313.presents_rows (by decide : 1 ≤ 2)
      (fun _ _ h => h) y hy_le k hk2 x).2
    have h3 : RnWilken313.rows k x y ↔ RnCarlson313.rows k x y := by
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact (RnCoreConverse313.agreement x y hy).1
      · exact (RnCoreConverse313.agreement x y hy).2
    exact (h1.trans h2.symm).trans h3
  have hcode : ∃ c : ℕ, ∃ hsz : size c = m' + 1, pattern 2 c ∧
      (∀ i j : Fin (m' + 1), ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        (rel c k (Fin.cast hsz.symm i).val (Fin.cast hsz.symm j).val ↔ R k (w' i) (w' j))) := by
    have hc3 : pattern 3 (inducedCode R 3 m' w') := induced_pattern hR hw'_mono
    refine ⟨inducedCode R 3 m' w', induced_size, ⟨hc3.1, fun k hk => hc3.2 k (by omega)⟩, ?_⟩
    intro i j k _ hk2
    simpa only [Fin.val_cast] using induced_edge hR hw'_mono (k := k) (by omega : k ≤ 3) i j
  obtain ⟨c, hsz, hc, hrel_c⟩ := hcode
  let u : Fin (m' + 1) → O := fun i => RnCarlson313.coord c (Fin.cast hsz.symm i)
  have hu_mono : StrictMono u := fun i j hij =>
    (RnCarlson313.coord_covers hc).1 (show Fin.cast hsz.symm i < Fin.cast hsz.symm j from hij)
  have hu_lt : ∀ i, u i < coreBound := by
    intro i
    obtain ⟨⟨g, hg_cov, hg_top⟩, _⟩ := RnCarlson313.valueIs_value hc
    have hle : u i ≤ RnCarlson313.value c :=
      (RnCarlson313.coord_le hc hg_cov (Fin.cast hsz.symm i)).trans (hg_top.2 ⟨_, rfl⟩)
    exact hle.trans_lt (RnCarlson313.value_lt_coreBound c)
  have hu_real : RealizesTbl R 3 m' T' u := by
    rw [← hw'_real]
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu_mono.le_iff_le.trans hw'_mono.le_iff_le.symm)
    · funext r
      simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      apply decide_eq_decide.2
      fin_cases r
      · -- r = 0 (row 1)
        rw [hAgree (hu_lt j) 1 le_rfl (by decide) (u i)]
        have hex := (RnCarlson313.exact_rows hc (Fin.cast hsz.symm i) (Fin.cast hsz.symm j)).1
        exact hex.symm.trans (hrel_c i j 1 le_rfl (by decide))
      · -- r = 1 (row 2)
        rw [hAgree (hu_lt j) 2 (by decide) le_rfl (u i)]
        have hex := (RnCarlson313.exact_rows hc (Fin.cast hsz.symm i) (Fin.cast hsz.symm j)).2
        exact hex.symm.trans (hrel_c i j 2 (by decide) le_rfl)
      · -- r = 2 (row 3)
        rcases lt_trichotomy i j with hij | rfl | hji
        · refine iff_of_false ?_ (hno3 i j hij)
          intro hr3
          have hcore := no_proper_higher_row_le_coreBoundN hR (by decide : 1 ≤ 2) hA2 3
            (by decide) (by decide) (u i) (u j) (hu_mono hij) hr3
          rw [hcb2] at hcore
          exact (hu_lt j).not_gt hcore
        · exact iff_of_true (rows_refl_pres hR (by decide) le_rfl _)
            (rows_refl_pres hR (by decide) le_rfl _)
        · exact iff_of_false
            (fun h => (hu_mono hji).not_ge (rows_le_pres hR le_rfl h))
            (fun h => (hw'_mono hji).not_ge (rows_le_pres hR le_rfl h))
  have hH₀_lt : H₀ < coreBound := (hT'.2 u hu_real).trans_lt (hu_lt (Fin.last m'))
  have hH₀_core : H₀ ∈ IsoCoreN R 3 := Iio_coreBound_subset_isoCoreN (by decide) hR hH₀_lt
  exact hmin.2.1 (hardWall_mem_posMinSet_of_mem_isoCoreN hR (by decide) hmin.1 hH₀_core)

/-- **Every pure-block signed table starting at `prevWallSup rows H₀` has a negative edge
strictly inside `{1, ..., m'}` (`leastNonPosWall_pureBlock_has_interior_neg_edge`):**
If every pair `1 ≤ i < j ≤ m'` satisfied `rows level (w' i) (w' j)`, then for any `u`
satisfying `posPart T'`, replacing `u 0` by `root (rows 1) (u 0)` would realize the exact
signed table `T'` with the same top `u (Fin.last m')`, placing `H₀ ∈ PosMinSet rows level`. -/
theorem leastNonPosWall_pureBlock_has_interior_neg_edge
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m' : ℕ} {T' : TblN level (m' + 1)} {w' : Fin (m' + 1) → O}
    (hT' : IsSignedMinOf rows level m' T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl rows level m' T' w')
    (hw'_row1 : ∀ i : Fin (m' + 1), rows 1 (prevWallSup rows H₀) (w' i))
    (hw'0 : w' ⟨0, Nat.zero_lt_succ m'⟩ = prevWallSup rows H₀) :
    ∃ (i j : Fin (m' + 1)) (r : Fin level),
      0 < i.val ∧ i < j ∧ ¬ rows (r.val + 1) (w' i) (w' j) := by
  have hmin1_δ : Min1 (rows 1) (prevWallSup rows H₀) :=
    min1_of_isLimitOfHardWalls (leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin)
  by_contra hno
  push Not at hno
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  let i0 : Fin (m' + 1) := ⟨0, Nat.zero_lt_succ m'⟩
  let u' : Fin (m' + 1) → O := fun i => if i = i0 then root (rows 1) (u i0) else u i
  have hroot_le : root (rows 1) (u i0) ≤ u i0 :=
    root_le (rowOneLaws_N hR hl) (u i0)
  have hroot_min1 : Min1 (rows 1) (root (rows 1) (u i0)) :=
    root_min (rowOneLaws_N hR hl) (u i0)
  have hu'_mono : StrictMono u' := by
    intro i j hij
    by_cases hi : i = i0
    · subst hi
      have hj : j ≠ i0 := ne_of_gt hij
      simp only [u', ↓reduceIte, hj]
      exact hroot_le.trans_lt (hu_sat.1 hij)
    · have hj : j ≠ i0 := fun h => by
        subst h; exact (Fin.zero_le i).not_gt hij
      simp only [u', hi, hj, ↓reduceIte]
      exact hu_sat.1 hij
  have hu'_last : u' (Fin.last m') = u (Fin.last m') := by
    have hge2 : 2 ≤ m' :=
      leastNonPosWall_pureBlock_size_ge_three hR hl hmin hT'
    have hne : Fin.last m' ≠ i0 := by
      intro h
      have := congrArg Fin.val h
      simp [i0] at this; omega
    simp [u', hne]
  have hu'_real : RealizesTbl rows level m' T' u' := by
    rw [← hw'_real]
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu'_mono.le_iff_le.trans hw'_mono.le_iff_le.symm)
    · funext r
      simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      apply decide_eq_decide.2
      rcases lt_trichotomy i j with hij | rfl | hji
      · by_cases hi : i = i0
        · subst hi
          have hj : j ≠ i0 := ne_of_gt hij
          simp only [u', ↓reduceIte, hj]
          rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
          · have hr1 : r.val + 1 = 1 := by omega
            rw [hr1]
            have hT0j : (T' i0 j).2 ⟨0, hl⟩ = true :=
              leastNonPosWall_pureBlock_start_eq_sup_no_neg_row1 hl hw'_real hw'_row1 hw'0 j
            have hu_r1 : rows 1 (u i0) (u j) := hu_sat.2 i0 j ⟨0, hl⟩ hT0j
            have hu'_r1 : rows 1 (root (rows 1) (u i0)) (u j) :=
              (rowOneLaws_N hR hl).trans (root_mem (rowOneLaws_N hR hl) (u i0)) hu_r1
            exact iff_of_true hu'_r1 (hw'0.symm ▸ hw'_row1 j)
          · have hr2 : 2 ≤ r.val + 1 := by omega
            have hnu' : ¬ rows (r.val + 1) (root (rows 1) (u i0)) (u j) :=
              min1_not_rows_ge_two_N hR hl hroot_min1 hr2 r.isLt
                (hroot_le.trans_lt (hu_sat.1 hij))
            have hnw' : ¬ rows (r.val + 1) (w' i0) (w' j) := by
              rw [hw'0]
              exact min1_not_rows_ge_two_N hR hl hmin1_δ hr2 r.isLt (hw'0 ▸ hw'_mono hij)
            exact iff_of_false hnu' hnw'
        · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
          have hj : j ≠ i0 := fun h => by
            subst h; exact (Fin.zero_le i).not_gt hij
          simp only [u', hi, hj, ↓reduceIte]
          have hwr : rows (r.val + 1) (w' i) (w' j) := hno i j r hi_pos hij
          have hTij : (T' i j).2 r = true := by
            have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw'_real i) j)) r
            simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt,
              ↓reduceDIte] at hEq
            rw [← hEq, decide_eq_true_eq]
            exact hwr
          exact iff_of_true (hu_sat.2 i j r hTij) hwr
      · exact iff_of_true (rows_refl_pres hR (by omega) r.isLt _)
          (rows_refl_pres hR (by omega) r.isLt _)
      · exact iff_of_false
          (fun h => (hu'_mono hji).not_ge (rows_le_pres hR r.isLt h))
          (fun h => (hw'_mono hji).not_ge (rows_le_pres hR r.isLt h))
  have hle : H₀ ≤ u' (Fin.last m') := hT'.2 u' hu'_real
  rw [hu'_last] at hle
  exact hu_lt.not_ge hle

/-- **Unconditional elimination of ALL 3-point pure-block signed tables in `WALLS3` (`size ≥ 4`):**
For `presents (· ≤ 3) false R`, any pure-block signed table `(m', T', w')` witnessing a least
non-positive hard wall `H₀` (starting at `prevWallSup R H₀`) satisfies `3 ≤ m'` (at least 4 points). -/
theorem leastNonPosWall_three_pureBlock_size_ge_four
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {m' : ℕ} {T' : TblN 3 (m' + 1)} {w' : Fin (m' + 1) → O}
    (hT' : IsSignedMinOf R 3 m' T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 m' T' w')
    (hw'_row1 : ∀ i : Fin (m' + 1), R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' ⟨0, Nat.zero_lt_succ m'⟩ = prevWallSup R H₀) :
    3 ≤ m' := by
  have hge2 : 2 ≤ m' := leastNonPosWall_pureBlock_size_ge_three hR (by decide) hmin hT'
  by_contra hlt3
  have hm2 : m' = 2 := by omega
  subst hm2
  have hmin1_δ : Min1 (R 1) (prevWallSup R H₀) :=
    min1_of_isLimitOfHardWalls (leastNonPosWall_sup_isLimitOfHardWalls hR (by decide) hmin)
  obtain ⟨i3, j3, hij3, hr3⟩ :=
    leastNonPosWall_three_pureBlock_has_row3_edge hR hmin hT' hw'_mono hw'_real
  have hi3_pos : 0 < i3.val := by
    by_contra h0
    have hi30 : i3 = ⟨0, by decide⟩ := Fin.ext (by change i3.val = 0; omega)
    subst hi30
    rw [hw'0] at hr3
    exact min1_not_rows_ge_two_N hR (by decide) hmin1_δ (by decide) le_rfl
      (hw'0 ▸ hw'_mono hij3) hr3
  have hi3_1 : i3 = ⟨1, by decide⟩ :=
    Fin.ext (by change i3.val = 1; have := i3.isLt; have := j3.isLt; have : i3.val < j3.val := hij3; omega)
  have hj3_2 : j3 = ⟨2, by decide⟩ :=
    Fin.ext (by change j3.val = 2; have := i3.isLt; have := j3.isLt; have : i3.val < j3.val := hij3; omega)
  subst hi3_1; subst hj3_2
  obtain ⟨in1, jn1, r, hin_pos, hijn, hnr⟩ :=
    leastNonPosWall_pureBlock_has_interior_neg_edge hR (by decide) hmin hT' hw'_mono hw'_real
      hw'_row1 hw'0
  have hin_1 : in1 = ⟨1, by decide⟩ :=
    Fin.ext (by change in1.val = 1; have := in1.isLt; have := jn1.isLt; have : in1.val < jn1.val := hijn; omega)
  have hjn_2 : jn1 = ⟨2, by decide⟩ :=
    Fin.ext (by change jn1.val = 2; have := in1.isLt; have := jn1.isLt; have : in1.val < jn1.val := hijn; omega)
  subst hin_1; subst hjn_2
  exact hnr (rows_down_pres hR le_rfl r.isLt hr3)

end PureBlockSizeFour

/-! ### 5. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def cOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def cTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def cOmega : NONote := ⟨ONote.oadd cOne.val 1 ONote.zero, by decide⟩
private def cOmegaPlus1 : NONote := ⟨ONote.oadd cOne.val 1 cOne.val, by decide⟩
private def cOmegaSq : NONote := ⟨ONote.oadd cTwo.val 1 ONote.zero, by decide⟩
private def cOmegaSqPlus1 : NONote := ⟨ONote.oadd cTwo.val 1 cOne.val, by decide⟩
private def cOmegaSqPlus2 : NONote := ⟨ONote.oadd cTwo.val 1 cTwo.val, by decide⟩
private def cOmegaPowOmega : NONote := ⟨ONote.oadd cOmega.val 1 ONote.zero, by decide⟩
private def cOmegaPowOmegaPlusOmega : NONote := ⟨ONote.oadd cOmega.val 1 cOmega.val, by decide⟩
private def cOmegaPowOmegaPlusOmegaPlus1 : NONote :=
  ⟨ONote.oadd cOmega.val 1 cOmegaPlus1.val, by decide⟩

/-- 3-point `R₁` pure-block witness `(ω², ω² + 1, ω² + 2)`:
`R₁(ω², ω² + 1)`, `R₁(ω², ω² + 2)`, and `¬ R₁(ω² + 1, ω² + 2)`. -/
theorem r1calc_3pt_omegaSq :
    endpoint cOmegaSq.val = cOmegaSqPlus2.val ∧
    intervalCheck cOmegaSq cOmegaSqPlus1 = true ∧
    intervalCheck cOmegaSq cOmegaSqPlus2 = true ∧
    intervalCheck cOmegaSqPlus1 cOmegaSqPlus2 = false := by decide

/-- 3-point `R₁` pure-block witness `(ω^ω, ω^ω + ω, ω^ω + ω + 1)`:
`R₁(ω^ω, ω^ω + ω)`, `R₁(ω^ω, ω^ω + ω + 1)`, and `R₁(ω^ω + ω, ω^ω + ω + 1)`. -/
theorem r1calc_3pt_omegaPowOmega :
    endpoint cOmegaPowOmega.val = cOmegaPowOmegaPlusOmegaPlus1.val ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlusOmega = true ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlusOmegaPlus1 = true ∧
    intervalCheck cOmegaPowOmegaPlusOmega cOmegaPowOmegaPlusOmegaPlus1 = true := by decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal

#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.reflectsInfN_iff_rowOne_all
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.wallSup_isLeast_reflectsInfN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.not_reflectsInfN_of_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.isoCopy_is_pointwiseLeastCov
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.everyFinsetHasIsoCopyN_implies_pointwiseLeast
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.everyFinsetHasIsoCopyN_implies_global_converse
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.core_least_outside_reflectsInfN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.everyFinsetHasIsoCopyN_two
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.leastOutside_covering_drop
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.leastOutside_rowOne_cofinal_of_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.leastOutside_min1_no_rowOne_to_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.leastOutside_isPrincipal_add_of_isLimitOfHardWalls
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.isoCoreN_disjoint_Ico_mul_omega_of_isLimitOfHardWalls
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.leastOutside_desert_mul_omega
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.leastNonPosWall_three_pureBlock_has_row3_edge
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.leastNonPosWall_pureBlock_has_interior_neg_edge
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.leastNonPosWall_three_pureBlock_size_ge_four
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.r1calc_3pt_omegaSq
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal.r1calc_3pt_omegaPowOmega
