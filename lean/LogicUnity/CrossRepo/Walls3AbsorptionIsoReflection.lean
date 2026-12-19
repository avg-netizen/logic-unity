import LogicUnity.CrossRepo.Walls3OpusCoveringReflection
import LogicUnity.CrossRepo.Walls3LeastMin1Reach
import LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal
import LogicUnity.CrossRepo.Walls3CaseBElimination
import LogicUnity.CrossRepo.Walls3PureBlockReduction
import LogicUnity.CrossRepo.Walls3MinCardAnatomy
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking

/-!
# Walls3AbsorptionIsoReflection: Universal `δ`-Absorption Elimination for `R_n`-Isomorphism Reflection, Unconditional `SignedTopMinimal` Truncation to `[δ * ω, H₀]`, and `AbsorbedIsoReflectsAtLimitsN`

Target: `ROADMAP.md` Queue #3 (`WALLS3`, `HardWallConverseN 3`, components 1, 3, 6, 9),
building directly on `A-R1602` (`Walls3OpusCoveringReflection`) and `Walls3LeastMin1Reach`.

All results are unconditional in every pure `R_n` presentation (`presents (· ≤ n) false rows`,
`1 ≤ n`), with zero `sorry`, zero `native_decide`, and standard axioms
`[propext, Classical.choice, Quot.sound]` only.

## Main results

1. **Three Fundamental Invariances of `IsoReflectsBelow` at `IsLeastNonPosWall` (`1 ≤ n`):**
   At any `IsLeastNonPosWall rows n H₀` with `δ := prevWallSup rows H₀`:
   - `isoReflectsBelow_filter_ge_iff`: dropping elements `< δ` preserves and reflects
     `IsoReflectsBelow rows n δ U` for every finite `U : Finset O` (via two separating hard walls
     `< δ`, `leastNonPosWall_sup_isPrincipal`, and `shift_iff_N_all`).
   - `isoReflectsBelow_insert_sup_iff`: inserting `δ` preserves and reflects
     `IsoReflectsBelow rows n δ Z` for every finite `Z ⊆ (δ, H₀]` (via `hardWall_one`,
     `leastNonPosWall_sup_leastMin1Reach_lt`, `min1_shift_iff_N_all`, `not_rowTwo_of_min1`, and
     `rowOne_between`).
   - `isoReflectsBelow_sub_sup_iff`: subtracting `δ` preserves and reflects
     `IsoReflectsBelow rows n δ Z` for every finite `Z ⊆ (δ, H₀]` (via `min1_shift_iff_N_all`).

2. **Universal `δ * ω`-Absorption Elimination & Exact `< δ` vs `< H₀` Equivalence (`1 ≤ n`):**
   - `isoReflectsBelow_iff_filter_ge_sup_mul_omega`: for **every** finite `Y ⊆ [0, H₀]`,
     `IsoReflectsBelow rows n δ Y ↔ IsoReflectsBelow rows n δ (Y.filter (δ * ω ≤ ·))`.
   - `isoReflectsBelow_sup_iff_lt_top`: for **every** finite `Y ⊆ [0, H₀]`,
     `IsoReflectsBelow rows n δ Y ↔ IsoReflectsBelow rows n H₀ Y`.
   - `isoReflectsBelow_three_way_iff`: combines both into a 3-way equivalence.

3. **Unconditional `SignedTopMinimal` Truncation & Inclusion-Minimal Anatomy (`1 ≤ n`):**
   - `signedTopMinimal_filter_ge_sup_mul_omega`: **every** `SignedTopMinimal` witness `Y` of `H₀`
     (arbitrary cardinality, no `IsMinCardSignedMinOf` or `2 ≤ n` required) truncates to a
     `SignedTopMinimal` witness `Y.filter (δ * ω ≤ ·)` of `H₀`.
   - `leastNonPosWall_sup_mul_omega_lt_of_absorption`: `δ * ω < H₀` unconditionally for all `1 ≤ n`.
   - `signedTopMinimal_absorbed_card_ge_two`: every `SignedTopMinimal` witness `Y` of `H₀` has at
     least two points in `[δ * ω, H₀]` (including some `y ∈ Y` with `δ * ω ≤ y < H₀`).
   - `inclusionMinimal_signedTopMinimal_subset_absorbed`: every inclusion-minimal `SignedTopMinimal`
     witness `Y` of `H₀` satisfies `∀ y ∈ Y, δ * ω ≤ y` and every proper subset `Y' ⊂ Y`
     iso-reflects below `δ`.
   - `isSignedMinOf_exists_absorbed_subtable` & `isMinCardSignedMinOf_sup_mul_omega_le_bottom`:
     lifts truncation directly to `IsSignedMinOf` and proves `δ * ω ≤ w 0` for every
     `IsMinCardSignedMinOf` witness at every `1 ≤ n`.

4. **Exact `AbsorbedIsoReflectsAtLimitsN` Characterization (`1 ≤ n`):**
   - `hardWallConverseN_iff_absorbedIsoReflectsAtLimitsN`: for every `1 ≤ n`,
     `HardWallConverseN n ↔ AbsorbedIsoReflectsAtLimitsN n`.
   - `walls3_iff_absorbedIsoReflectsAtLimits_three`: `HardWallConverseN 3 ↔ AbsorbedIsoReflectsAtLimitsN 3`.
-/

namespace LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking (not_rowTwo_of_min1)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3PureBlockReduction
open LogicUnity.CrossRepo.Walls3MinCardAnatomy (IsMinCardSignedMinOf tblN_eq_iff_of_strictMono)
open LogicUnity.CrossRepo.Walls3CaseBElimination
open LogicUnity.CrossRepo.Walls3LeastMin1Reach
open LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal (IsIsoOnN)
open LogicUnity.CrossRepo.Walls3OpusCoveringReflection
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 0. Core Definitions and Basic Helpers -/

/-- A finite set `Y : Finset O` admits an `R_n`-isomorphism into `Set.Iio B`. -/
def IsoReflectsBelow (rows : Rows) (n : ℕ) (B : O) (Y : Finset O) : Prop :=
  ∃ f : O → O, IsIsoOnN rows n Y f ∧ ∀ y ∈ Y, f y < B

/-- `Y` is a signed top-minimal witness for `H`: `H` is the greatest element of `Y` and no
`R_n`-isomorphism of `Y` moves `H` strictly below `H`. -/
def SignedTopMinimal (rows : Rows) (n : ℕ) (Y : Finset O) (H : O) : Prop :=
  H ∈ Y ∧ (∀ y ∈ Y, y ≤ H) ∧ ∀ f : O → O, IsIsoOnN rows n Y f → H ≤ f H

/-- `Y` is an inclusion-minimal `SignedTopMinimal` witness for `H`. -/
def InclusionMinimalSignedTop (rows : Rows) (n : ℕ) (Y : Finset O) (H : O) : Prop :=
  SignedTopMinimal rows n Y H ∧ ∀ Y' : Finset O, Y' ⊂ Y → ¬ SignedTopMinimal rows n Y' H

/-- Absorbed isomorphism reflection: every finite subset of `[δ * ω, b)` admits an
`R_n`-isomorphism into `Set.Iio δ`. -/
def AbsorbedIsoReflects (rows : Rows) (n : ℕ) (δ b : O) : Prop :=
  ∀ Y : Finset O, (∀ y ∈ Y, δ * ω ≤ y ∧ y < b) → IsoReflectsBelow rows n δ Y

/-- Absorbed isomorphism reflection at additively principal positive limits of canonical order-`n`
values below `coreBoundN n`. -/
def AbsorbedIsoReflectsAtLimitsN (n : ℕ) : Prop :=
  ∀ δ b : O, 0 < δ → Ordinal.IsPrincipal (· + ·) δ → δ ≤ b → b ≤ coreBoundN n →
    (∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ) →
    CoverReflects (canon (· ≤ n) false) n δ b →
    AbsorbedIsoReflects (canon (· ≤ n) false) n δ b

section Basics

variable {rows : Rows} {n : ℕ}

private lemma rows_le_p (hR : presents (· ≤ n) false rows) {k : ℕ} (hk : k ≤ n)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_p (hR : presents (· ≤ n) false rows) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkn a

private lemma rows_down_p (hR : presents (· ≤ n) false rows)
    {k j : ℕ} (hkl : k ≤ n) (hjk : j ≤ k) {a b : O} (h : rows k a b) : rows j a b :=
  Proofs.N61.presented_row_down hR (hjk.trans hkl) hkl hjk h

lemma isIsoOnN_id (U : Finset O) : IsIsoOnN rows n U id :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => Iff.rfl⟩

lemma isIsoOnN_mono {U V : Finset O} {f : O → O} (hf : IsIsoOnN rows n V f) (hUV : U ⊆ V) :
    IsIsoOnN rows n U f :=
  ⟨fun _ hx _ hy hxy => hf.1 (hUV hx) (hUV hy) hxy,
   fun x hx y hy k hk1 hkn => hf.2 x (hUV hx) y (hUV hy) k hk1 hkn⟩

lemma isIsoOnN_comp {U : Finset O} {f g : O → O}
    (hf : IsIsoOnN rows n U f) (hg : IsIsoOnN rows n (U.image f) g) :
    IsIsoOnN rows n U (g ∘ f) :=
  ⟨fun _ hx _ hy hxy =>
      hg.1 (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy) (hf.1 hx hy hxy),
   fun x hx y hy k hk1 hkn =>
      (hg.2 (f x) (Finset.mem_image_of_mem f hx) (f y) (Finset.mem_image_of_mem f hy) k hk1 hkn).trans
        (hf.2 x hx y hy k hk1 hkn)⟩

private lemma isIsoOnN_inv_loc {U : Finset O} {g : O → O} (hg : IsIsoOnN rows n U g) :
    ∃ gInv : O → O, IsIsoOnN rows n (U.image g) gInv ∧
      (∀ u ∈ U, gInv (g u) = u) ∧
      (∀ y ∈ U.image g, gInv y ∈ U ∧ g (gInv y) = y) := by
  have hg_inj : ∀ a ∈ U, ∀ b ∈ U, g a = g b → a = b := by
    intro a ha b hb hEq
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd hEq (hg.1 ha hb hab).ne
    · rfl
    · exact absurd hEq.symm (hg.1 hb ha hba).ne
  let gInv : O → O := fun y =>
    if hy : y ∈ U.image g then (Finset.mem_image.mp hy).choose else 0
  have hgInv_mem : ∀ y (hy : y ∈ U.image g), gInv y ∈ U ∧ g (gInv y) = y := by
    intro y hy
    simp only [gInv, dif_pos hy]
    exact (Finset.mem_image.mp hy).choose_spec
  have hgInv_left : ∀ u ∈ U, gInv (g u) = u := by
    intro u hu
    have hmem := hgInv_mem (g u) (Finset.mem_image_of_mem g hu)
    exact hg_inj (gInv (g u)) hmem.1 u hu hmem.2
  refine ⟨gInv, ⟨?_, ?_⟩, hgInv_left, hgInv_mem⟩
  · intro x hx y hy hxy
    have hx' := hgInv_mem x hx
    have hy' := hgInv_mem y hy
    rcases lt_trichotomy (gInv x) (gInv y) with hlt | hEq | hgt
    · exact hlt
    · exfalso
      have : x = y := by rw [← hx'.2, ← hy'.2, hEq]
      exact hxy.ne this
    · exfalso
      have : y < x := by rw [← hx'.2, ← hy'.2]; exact hg.1 hy'.1 hx'.1 hgt
      exact hxy.not_gt this
  · intro x hx y hy k hk1 hkn
    have hx' := hgInv_mem x hx
    have hy' := hgInv_mem y hy
    have hiff := hg.2 (gInv x) hx'.1 (gInv y) hy'.1 k hk1 hkn
    rw [hx'.2, hy'.2] at hiff
    exact hiff.symm

lemma isoReflectsBelow_empty (B : O) : IsoReflectsBelow rows n B ∅ :=
  ⟨id, isIsoOnN_id ∅, fun _ hx => absurd hx (Finset.notMem_empty _)⟩

lemma isoReflectsBelow_singleton (hR : presents (· ≤ n) false rows) {B a : O} (hB : 0 < B) :
    IsoReflectsBelow rows n B {a} := by
  refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
    exact absurd hxy (lt_irrefl _)
  · intro x hx y hy k hk1 hkn
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact iff_of_true (rows_refl_p hR hk1 hkn 0) (rows_refl_p hR hk1 hkn a)
  · intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact hB

lemma isoReflectsBelow_mono {B : O} {U V : Finset O} (hUV : U ⊆ V)
    (hV : IsoReflectsBelow rows n B V) : IsoReflectsBelow rows n B U := by
  obtain ⟨f, hf, hlt⟩ := hV
  exact ⟨f, isIsoOnN_mono hf hUV, fun u hu => hlt u (hUV hu)⟩

lemma isoReflectsBelow_of_iso {B : O} {U : Finset O} {g : O → O}
    (hg : IsIsoOnN rows n U g) (himg : IsoReflectsBelow rows n B (U.image g)) :
    IsoReflectsBelow rows n B U := by
  obtain ⟨f, hf, hlt⟩ := himg
  exact ⟨f ∘ g, isIsoOnN_comp hg hf, fun u hu => hlt (g u) (Finset.mem_image_of_mem g hu)⟩

lemma isoReflectsBelow_image_iff {B : O} {U : Finset O} {g : O → O}
    (hg : IsIsoOnN rows n U g) :
    IsoReflectsBelow rows n B U ↔ IsoReflectsBelow rows n B (U.image g) := by
  constructor
  · intro ⟨f, hf, hlt⟩
    obtain ⟨gInv, hgInv, _, himg⟩ := isIsoOnN_inv_loc hg
    refine ⟨f ∘ gInv, isIsoOnN_comp hgInv ?_, ?_⟩
    · refine isIsoOnN_mono hf ?_
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (himg y hy).1
    · intro y hy
      exact hlt (gInv y) (himg y hy).1
  · exact isoReflectsBelow_of_iso hg

lemma signedTopMinimal_iff_not_isoReflectsBelow {Y : Finset O} {H : O}
    (hHY : H ∈ Y) (hYle : ∀ y ∈ Y, y ≤ H) :
    SignedTopMinimal rows n Y H ↔ ¬ IsoReflectsBelow rows n H Y := by
  constructor
  · rintro ⟨_, _, hmin⟩ ⟨f, hf, hlt⟩
    exact (hlt H hHY).not_ge (hmin f hf)
  · intro hnot
    refine ⟨hHY, hYle, fun f hf => ?_⟩
    by_contra hlt
    push Not at hlt
    refine hnot ⟨f, hf, fun y hy => ?_⟩
    exact lt_of_le_of_lt ((hf.1.le_iff_le hy hHY).2 (hYle y hy)) hlt

private lemma sup_lt_of_forall_lt {s : Finset O} {B : O} (hB : 0 < B) (hs : ∀ x ∈ s, x < B) :
    s.sup id < B :=
  (Finset.sup_lt_iff (by rw [Ordinal.bot_eq_zero]; exact hB)).2 hs

/-- From `rows 1 δ b`, every finite subset of `[0, b)` (in particular `[δ, b)`) admits an
`R_n`-isomorphism into `Set.Iio δ`. -/
private noncomputable def pairDiagLoc (rows : Rows) (n : ℕ) (w : ℕ → O) (i j : ℕ) : Mx :=
  let ordMat : Mx := if w i ≤ w j then .le i j else .neg (.le i j)
  (List.range n).foldl (fun acc r =>
    let atom : Mx :=
      if rows (r + 1) (w i) (w j) then .row (r + 1) i j else .neg (.row (r + 1) i j)
    .conj acc atom) ordMat

private lemma pairDiagLoc_inScope {N i j : ℕ} (hi : i < N) (hj : j < N) (w : ℕ → O) :
    (pairDiagLoc rows n w i j).inScope N := by
  unfold pairDiagLoc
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

private lemma pairDiagLoc_eval {i j : ℕ} (w u : ℕ → O) :
    (pairDiagLoc rows n w i j).eval rows (· ≤ n) false u ↔
      (u i ≤ u j ↔ w i ≤ w j) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j)) := by
  unfold pairDiagLoc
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

private noncomputable def fullDiagLoc (rows : Rows) (n N : ℕ) (w : ℕ → O) : Mx :=
  (List.range N).foldl (fun acc i =>
    (List.range N).foldl (fun acc' j => .conj acc' (pairDiagLoc rows n w i j)) acc) (.eqn 0 0)

private lemma fullDiagLoc_inScope {N : ℕ} (hN : 0 < N) (w : ℕ → O) :
    (fullDiagLoc rows n N w).inScope N := by
  unfold fullDiagLoc
  have hinner : ∀ (i : ℕ), i < N → ∀ (L : List ℕ), (∀ j ∈ L, j < N) → ∀ (acc : Mx),
      acc.inScope N →
      (L.foldl (fun acc' j => OriginalProblems.Patterns.Matrix.conj acc' (pairDiagLoc rows n w i j)) acc).inScope N := by
    intro i hi L
    induction L with
    | nil => intro _ acc hacc; exact hacc
    | cons j js ih =>
      intro hL acc hacc
      apply ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact ⟨hacc, pairDiagLoc_inScope hi (hL j List.mem_cons_self) w⟩
  have houter : ∀ (L : List ℕ), (∀ i ∈ L, i < N) → ∀ (acc : Mx), acc.inScope N →
      (L.foldl (fun acc i =>
        (List.range N).foldl (fun acc' j => OriginalProblems.Patterns.Matrix.conj acc' (pairDiagLoc rows n w i j)) acc)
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

private lemma fullDiagLoc_eval {N : ℕ} (w u : ℕ → O) :
    (fullDiagLoc rows n N w).eval rows (· ≤ n) false u ↔
      ∀ i < N, ∀ j < N,
        (u i ≤ u j ↔ w i ≤ w j) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j)) := by
  unfold fullDiagLoc
  have hinner : ∀ (i : ℕ) (L : List ℕ) (acc : Matrix),
      (L.foldl (fun acc' j => Matrix.conj acc' (pairDiagLoc rows n w i j)) acc).eval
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
      simp only [Matrix.eval, pairDiagLoc_eval, List.mem_cons, forall_eq_or_imp, and_assoc]
  have houter : ∀ (L : List ℕ) (acc : Matrix),
      (L.foldl (fun acc i =>
        (List.range N).foldl (fun acc' j => Matrix.conj acc' (pairDiagLoc rows n w i j)) acc)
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

/-- If `rows 1 δ b` holds, then every finite set `Y ⊆ [0, b)` admits an `R_n`-isomorphism into
`Set.Iio δ`. -/
theorem isoReflectsBelow_of_rowOne (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ b : O} (hrow : rows 1 δ b) {Y : Finset O} (hYb : ∀ y ∈ Y, y < b) :
    IsoReflectsBelow rows n δ Y := by
  rcases Finset.eq_empty_or_nonempty Y with rfl | hYne
  · exact isoReflectsBelow_empty δ
  let m : ℕ := Y.card
  have hm : 0 < m := Finset.card_pos.mpr hYne
  let eY : Fin m ≃o Y := Y.orderIsoOfFin rfl
  let wY : Fin m → O := fun i => (eY i).1
  let v0 : ℕ → O := fun _ => 0
  let w0 : ℕ → O := RnFiniteDiagramCap.assign wY v0
  let p : Matrix := fullDiagLoc rows n m w0
  have hp_scope : p.inScope (m + 0) := by
    simpa using fullDiagLoc_inScope (rows := rows) (n := n) hm w0
  have hreal_b : RnFiniteDiagramCap.RealizedBelow rows (· ≤ n) false m p v0 b := by
    refine ⟨wY, fun i => hYb (wY i) (eY i).2, ?_⟩
    rw [fullDiagLoc_eval]
    intro i _ j _
    exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
  obtain ⟨uY, huY_lt, huY_eval⟩ :=
    (RnFiniteDiagramCap.finite_diagram_iff hR one_pos hn hrow m 0 p hp_scope v0
      (fun j hj => absurd hj (Nat.not_lt_zero j))).2 hreal_b
  rw [fullDiagLoc_eval] at huY_eval
  let f : O → O := fun z => if hz : z ∈ Y then uY (eY.symm ⟨z, hz⟩) else 0
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    have hx' : (eY.symm ⟨x, hx⟩).val < m := (eY.symm ⟨x, hx⟩).isLt
    have hy' : (eY.symm ⟨y, hy⟩).val < m := (eY.symm ⟨y, hy⟩).isLt
    have hle1 := (huY_eval _ hx' _ hy').1
    have hle2 := (huY_eval _ hy' _ hx').1
    simp only [w0, wY, RnFiniteDiagramCap.assign, hx', hy', ↓reduceDIte, Fin.eta,
      OrderIso.apply_symm_apply] at hle1 hle2
    simp only [f, dif_pos (Finset.mem_coe.mp hx), dif_pos (Finset.mem_coe.mp hy)]
    exact lt_of_le_of_ne (hle1.2 hxy.le) fun hEq =>
      hxy.not_ge (hle2.1 (by rw [hEq]))
  · intro x hx y hy k hk1 hkn
    have hx' : (eY.symm ⟨x, hx⟩).val < m := (eY.symm ⟨x, hx⟩).isLt
    have hy' : (eY.symm ⟨y, hy⟩).val < m := (eY.symm ⟨y, hy⟩).isLt
    have hr := (huY_eval _ hx' _ hy').2 k hk1 hkn
    simp only [w0, wY, RnFiniteDiagramCap.assign, hx', hy', ↓reduceDIte, Fin.eta,
      OrderIso.apply_symm_apply] at hr
    simp only [f, dif_pos hx, dif_pos hy]
    exact hr
  · intro y hy
    simp only [f, dif_pos hy]
    exact huY_lt _

end Basics

/-! ### 1. Three Fundamental Invariances of `IsoReflectsBelow` at `IsLeastNonPosWall` (`1 ≤ n`) -/

section Invariances

variable {rows : Rows} {n : ℕ}

/-- **Invariance 1 (Hard-wall dropping of `< δ`).**
At any additively principal positive limit of hard walls `δ`, dropping all elements `< δ`
preserves and reflects `IsoReflectsBelow rows n δ U` for every finite `U : Finset O`. -/
theorem isoReflectsBelow_filter_ge_iff_of_principal_limit
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ : O} (hδ0 : 0 < δ) (hδp : Ordinal.IsPrincipal (· + ·) δ)
    (hcof : ∀ β < δ, ∃ W : O, β < W ∧ W < δ ∧ HardWall rows W)
    (U : Finset O) :
    IsoReflectsBelow rows n δ U ↔ IsoReflectsBelow rows n δ (U.filter (δ ≤ ·)) := by
  constructor
  · exact isoReflectsBelow_mono (Finset.filter_subset _ U)
  · intro ⟨g, hg, hglt⟩
    let X : Finset O := U.filter (· < δ)
    let Z : Finset O := U.filter (δ ≤ ·)
    have hXlt : ∀ x ∈ X, x < δ := fun x hx => (Finset.mem_filter.mp hx).2
    obtain ⟨W₁, hXW₁, hW₁δ, hW₁wall⟩ := hcof _ (sup_lt_of_forall_lt hδ0 hXlt)
    obtain ⟨W₂, hW₁W₂, hW₂δ, hW₂wall⟩ := hcof W₁ hW₁δ
    have hx_lt_W₁ : ∀ x ∈ X, x < W₁ := fun x hx => (Finset.le_sup (f := id) hx).trans_lt hXW₁
    let f : O → O := fun u => if u < δ then u else W₂ + g u
    have hfX : ∀ u ∈ U, u < δ → f u = u := fun u _ hu => if_pos hu
    have hfZ : ∀ u ∈ U, δ ≤ u → f u = W₂ + g u := fun u _ hu => if_neg (not_lt.mpr hu)
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rcases lt_or_ge x δ with hxδ | hxδ <;> rcases lt_or_ge y δ with hyδ | hyδ
      · rw [hfX x hx hxδ, hfX y hy hyδ]; exact hxy
      · rw [hfX x hx hxδ, hfZ y hy hyδ]
        have hxW₁ : x < W₁ := hx_lt_W₁ x (Finset.mem_filter.mpr ⟨hx, hxδ⟩)
        exact (hxW₁.trans hW₁W₂).trans_le le_self_add
      · exact absurd hxy (not_lt.mpr (hyδ.le.trans hxδ))
      · rw [hfZ x hx hxδ, hfZ y hy hyδ]
        have hxZ : x ∈ Z := Finset.mem_filter.mpr ⟨hx, hxδ⟩
        have hyZ : y ∈ Z := Finset.mem_filter.mpr ⟨hy, hyδ⟩
        exact (add_lt_add_iff_left W₂).2 (hg.1 hxZ hyZ hxy)
    · intro x hx y hy k hk1 hkn
      rcases lt_or_ge x δ with hxδ | hxδ <;> rcases lt_or_ge y δ with hyδ | hyδ
      · rw [hfX x hx hxδ, hfX y hy hyδ]
      · rw [hfX x hx hxδ, hfZ y hy hyδ]
        have hxW₁ : x < W₁ := hx_lt_W₁ x (Finset.mem_filter.mpr ⟨hx, hxδ⟩)
        have hnot1 : ¬ rows k x (W₂ + g y) :=
          hardWall_not_rowsK hR hn hW₁wall hk1 hkn hxW₁.le (hW₁W₂.trans_le le_self_add)
        have hnot2 : ¬ rows k x y :=
          hardWall_not_rowsK hR hn hW₁wall hk1 hkn hxW₁.le (hW₁δ.trans_le hyδ)
        exact iff_of_false hnot1 hnot2
      · rw [hfZ x hx hxδ, hfX y hy hyδ]
        have hyW₁ : y < W₁ := hx_lt_W₁ y (Finset.mem_filter.mpr ⟨hy, hyδ⟩)
        have hnot1 : ¬ rows k (W₂ + g x) y := fun h =>
          ((hyW₁.trans hW₁W₂).trans_le le_self_add).not_ge (rows_le_p hR hkn h)
        have hnot2 : ¬ rows k x y := fun h =>
          (hyδ.trans_le hxδ).not_ge (rows_le_p hR hkn h)
        exact iff_of_false hnot1 hnot2
      · rw [hfZ x hx hxδ, hfZ y hy hyδ]
        have hxZ : x ∈ Z := Finset.mem_filter.mpr ⟨hx, hxδ⟩
        have hyZ : y ∈ Z := Finset.mem_filter.mpr ⟨hy, hyδ⟩
        exact (shift_iff_N_all hR hn hW₂wall hk1 hkn (g x) (g y)).trans
          (hg.2 x hxZ y hyZ k hk1 hkn)
    · intro u hu
      rcases lt_or_ge u δ with huδ | huδ
      · rw [hfX u hu huδ]; exact huδ
      · rw [hfZ u hu huδ]
        have huZ : u ∈ Z := Finset.mem_filter.mpr ⟨hu, huδ⟩
        exact hδp hW₂δ (hglt u huZ)

/-- **Invariance 1 specialized to `IsLeastNonPosWall`.** -/
theorem isoReflectsBelow_filter_ge_iff
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀) (U : Finset O) :
    IsoReflectsBelow rows n (prevWallSup rows H₀) U ↔
    IsoReflectsBelow rows n (prevWallSup rows H₀) (U.filter (prevWallSup rows H₀ ≤ ·)) := by
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin
  have hprinc := leastNonPosWall_sup_isPrincipal hR hn hmin
  exact isoReflectsBelow_filter_ge_iff_of_principal_limit hR hn hlim.1 hprinc hlim.2 U

/-- **Invariance 2 (Dropping `δ` via `IsLeastMin1Reach`).**
At any `IsLeastNonPosWall rows n H₀` (`1 ≤ n`) with `δ := prevWallSup rows H₀`, for every finite
`Z ⊆ (δ, H₀]`, inserting `δ` preserves and reflects `IsoReflectsBelow rows n δ Z`. -/
theorem isoReflectsBelow_insert_sup_iff
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Z : Finset O} (hZ : ∀ z ∈ Z, prevWallSup rows H₀ < z ∧ z ≤ H₀) :
    IsoReflectsBelow rows n (prevWallSup rows H₀) (insert (prevWallSup rows H₀) Z) ↔
    IsoReflectsBelow rows n (prevWallSup rows H₀) Z := by
  set δ := prevWallSup rows H₀
  constructor
  · exact isoReflectsBelow_mono (Finset.subset_insert δ Z)
  · intro ⟨g, hg, hglt⟩
    have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin
    have hprinc := leastNonPosWall_sup_isPrincipal hR hn hmin
    have hδ0 : 0 < δ := hlim.1
    have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hn hmin
    have hδ_row1_H₀ : rows 1 δ H₀ := leastNonPosWall_rowOne_from_sup hR hn hmin
    have h1_lt_δ : (1 : O) < δ := by
      obtain ⟨W, h0W, hWδ, _⟩ := hlim.2 0 hδ0
      exact lt_of_le_of_lt (Order.one_le_iff_pos.mpr h0W) hWδ
    have h1_wall : HardWall rows 1 := hardWall_one hR hn
    -- Shift `g` by `1` so every image point is strictly positive and `< δ`.
    let g1 : O → O := fun z => 1 + g z
    have hg1_pos : ∀ z ∈ Z, 0 < g1 z := fun z _ =>
      lt_of_lt_of_le zero_lt_one le_self_add
    have hg1_lt : ∀ z ∈ Z, g1 z < δ := fun z hz => hprinc h1_lt_δ (hglt z hz)
    have hg1_iso : IsIsoOnN rows n Z g1 := by
      refine ⟨fun x hx y hy hxy => (add_lt_add_iff_left 1).2 (hg.1 hx hy hxy), ?_⟩
      intro x hx y hy k hk1 hkn
      exact (shift_iff_N_all hR hn h1_wall hk1 hkn (g x) (g y)).trans (hg.2 x hx y hy k hk1 hkn)
    -- Bound `g1(Z)` by a positive hard wall `W < δ`, then pull `M` with `M + W < δ`.
    have hsup_lt : (Z.image g1).sup id < δ := by
      refine sup_lt_of_forall_lt hδ0 ?_
      intro u hu
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
      exact hg1_lt z hz
    obtain ⟨W, hsupW, hWδ, hWwall⟩ := hlim.2 ((Z.image g1).sup id) hsup_lt
    have hW0 : 0 < W := lt_of_le_of_lt zero_le hsupW
    have hg1_le_W : ∀ z ∈ Z, g1 z ≤ W := fun z hz =>
      ((Finset.le_sup (f := id) (Finset.mem_image_of_mem g1 hz)).trans_lt hsupW).le
    obtain ⟨M, hMδ, hML, hMWδ, _, _, _, _⟩ :=
      leastNonPosWall_sup_leastMin1Reach_lt hR hn hmin hW0 hWwall hWδ
    have hM_min1 : Min1 (rows 1) M := hML.1
    have hM_reach_W : rows 1 M (M + W) := hML.2.1
    -- Define `f` sending `δ ↦ M` and `z ∈ Z ↦ M + g1 z`.
    let f : O → O := fun x => if x = δ then M else M + g1 x
    have hfδ : f δ = M := if_pos rfl
    have hfz : ∀ z ∈ Z, f z = M + g1 z := fun z hz => if_neg (hZ z hz).1.ne'
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxZ <;>
        rcases Finset.mem_insert.mp hy with rfl | hyZ
      · exact absurd hxy (lt_irrefl _)
      · rw [hfδ, hfz y hyZ]
        exact lt_add_of_pos_right M (hg1_pos y hyZ)
      · exact absurd hxy (not_lt.mpr (hZ x hxZ).1.le)
      · rw [hfz x hxZ, hfz y hyZ]
        exact (add_lt_add_iff_left M).2 (hg1_iso.1 hxZ hyZ hxy)
    · intro x hx y hy k hk1 hkn
      rcases Finset.mem_insert.mp hx with rfl | hxZ <;>
        rcases Finset.mem_insert.mp hy with rfl | hyZ
      · rw [hfδ]
        exact iff_of_true (rows_refl_p hR hk1 hkn M) (rows_refl_p hR hk1 hkn δ)
      · rw [hfδ, hfz y hyZ]
        rcases hk1.eq_or_lt with rfl | hk2
        · have hleft : rows 1 M (M + g1 y) :=
            Proofs.N61.rowOne_between hR hn le_self_add
              ((add_le_add_iff_left M).2 (hg1_le_W y hyZ)) hM_reach_W
          have hright : rows 1 δ y :=
            Proofs.N61.rowOne_between hR hn (hZ y hyZ).1.le (hZ y hyZ).2 hδ_row1_H₀
          exact iff_of_true hleft hright
        · have h2le : 2 ≤ k := hk2
          have h2n : 2 ≤ n := h2le.trans hkn
          have hnotL : ¬ rows k M (M + g1 y) := fun h =>
            not_rowTwo_of_min1 hR hn h2n hM_min1 (lt_add_of_pos_right M (hg1_pos y hyZ))
              (rows_down_p hR hkn h2le h)
          have hnotR : ¬ rows k δ y := fun h =>
            not_rowTwo_of_min1 hR hn h2n hδ_min1 (hZ y hyZ).1 (rows_down_p hR hkn h2le h)
          exact iff_of_false hnotL hnotR
      · rw [hfz x hxZ, hfδ]
        have hnotL : ¬ rows k (M + g1 x) M := fun h =>
          (lt_add_of_pos_right M (hg1_pos x hxZ)).not_ge (rows_le_p hR hkn h)
        have hnotR : ¬ rows k x δ := fun h =>
          (hZ x hxZ).1.not_ge (rows_le_p hR hkn h)
        exact iff_of_false hnotL hnotR
      · rw [hfz x hxZ, hfz y hyZ]
        exact (min1_shift_iff_N_all hR hn hM_min1 hk1 hkn (hg1_pos x hxZ) (hg1_pos y hyZ)).trans
          (hg1_iso.2 x hxZ y hyZ k hk1 hkn)
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huZ
      · rw [hfδ]; exact hMδ
      · rw [hfz u huZ]
        exact ((add_le_add_iff_left M).2 (hg1_le_W u huZ)).trans_lt hMWδ

/-- **Invariance 3 (`δ`-subtraction on `(δ, ∞)`).**
For any `Min1 (rows 1) δ` and any finite `Z` with `∀ z ∈ Z, δ < z`, `z ↦ z - δ` is an
`R_n`-isomorphism on `Z`, so `Z` iso-reflects below `B` iff `Z.image (· - δ)` does. -/
theorem isIsoOnN_sub_min1
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ : O} (hδ_min1 : Min1 (rows 1) δ)
    {Z : Finset O} (hZ : ∀ z ∈ Z, δ < z) :
    IsIsoOnN rows n Z (· - δ) := by
  have hadd : ∀ z ∈ Z, δ + (z - δ) = z := fun z hz =>
    Ordinal.add_sub_cancel_of_le (hZ z hz).le
  have hpos : ∀ z ∈ Z, 0 < z - δ := fun z hz =>
    lt_of_le_of_ne zero_le fun h0 => by
      have h := hadd z hz
      rw [← h0, add_zero] at h
      exact (hZ z hz).ne h
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hlt := hxy
    rw [← hadd x hx, ← hadd y hy] at hlt
    exact (add_lt_add_iff_left δ).1 hlt
  · intro x hx y hy k hk1 hkn
    have h := min1_shift_iff_N_all hR hn hδ_min1 hk1 hkn (hpos x hx) (hpos y hy)
    rw [hadd x hx, hadd y hy] at h
    exact h.symm

theorem isoReflectsBelow_sub_sup_iff
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Z : Finset O} (hZ : ∀ z ∈ Z, prevWallSup rows H₀ < z) :
    IsoReflectsBelow rows n (prevWallSup rows H₀) Z ↔
    IsoReflectsBelow rows n (prevWallSup rows H₀) (Z.image (· - prevWallSup rows H₀)) :=
  isoReflectsBelow_image_iff (isIsoOnN_sub_min1 hR hn (leastNonPosWall_sup_min1 hR hn hmin) hZ)

/-- **One-step absorption reduction:** for every finite `Y ⊆ [0, H₀]`,
`IsoReflectsBelow rows n δ Y ↔ IsoReflectsBelow rows n δ ((Y.filter (δ < ·)).image (· - δ))`. -/
theorem isoReflectsBelow_step_sub_sup
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : ∀ y ∈ Y, y ≤ H₀) :
    IsoReflectsBelow rows n (prevWallSup rows H₀) Y ↔
    IsoReflectsBelow rows n (prevWallSup rows H₀)
      ((Y.filter (prevWallSup rows H₀ < ·)).image (· - prevWallSup rows H₀)) := by
  set δ := prevWallSup rows H₀
  rw [isoReflectsBelow_filter_ge_iff hR hn hmin Y]
  set Z : Finset O := Y.filter (δ < ·)
  have hZ : ∀ z ∈ Z, δ < z ∧ z ≤ H₀ := fun z hz =>
    ⟨(Finset.mem_filter.mp hz).2, hY z (Finset.mem_filter.mp hz).1⟩
  have hge_eq : Y.filter (δ ≤ ·) = if δ ∈ Y then insert δ Z else Z := by
    split_ifs with hδY
    · ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Z]
      constructor
      · rintro ⟨hxY, hle⟩
        rcases hle.eq_or_lt with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hxY, hlt⟩
      · rintro (rfl | ⟨hxY, hlt⟩)
        · exact ⟨hδY, le_rfl⟩
        · exact ⟨hxY, hlt.le⟩
    · ext x
      simp only [Finset.mem_filter, Z]
      constructor
      · rintro ⟨hxY, hle⟩
        rcases hle.eq_or_lt with rfl | hlt
        · exact absurd hxY hδY
        · exact ⟨hxY, hlt⟩
      · rintro ⟨hxY, hlt⟩
        exact ⟨hxY, hlt.le⟩
  rw [hge_eq]
  split_ifs
  · rw [isoReflectsBelow_insert_sup_iff hR hn hmin hZ]
    exact isoReflectsBelow_sub_sup_iff hR hn hmin (fun z hz => (hZ z hz).1)
  · exact isoReflectsBelow_sub_sup_iff hR hn hmin (fun z hz => (hZ z hz).1)

end Invariances

/-! ### 2. Universal `δ * ω`-Absorption Elimination & Exact `< δ` vs `< H₀` Equivalence (`1 ≤ n`) -/

section AbsorptionElimination

variable {rows : Rows} {n : ℕ}

/-- One step of `δ`-subtraction pruning on finite ordinal sets. -/
noncomputable def subStep (δ : O) (Y : Finset O) : Finset O :=
  (Y.filter (δ < ·)).image (· - δ)

private lemma mul_omega_absorb_left {δ y : O} (hy : δ * ω ≤ y) :
    δ + y = y ∧ y - δ = y := by
  have hω : δ + δ * ω = δ * ω := by
    have h1 : δ * 1 + δ * ω = δ * (1 + ω) := (mul_add δ 1 ω).symm
    have h2 : (1 : O) + ω = ω := by
      have h := Ordinal.natCast_add_omega0 1
      simp only [Nat.cast_one] at h
      exact h
    rw [mul_one, h2] at h1
    exact h1
  have hadd : δ + y = y := by
    have hsub := Ordinal.add_sub_cancel_of_le hy
    calc
      δ + y = δ + (δ * ω + (y - δ * ω)) := by rw [hsub]
      _ = (δ + δ * ω) + (y - δ * ω) := by rw [add_assoc]
      _ = δ * ω + (y - δ * ω) := by rw [hω]
      _ = y := hsub
  refine ⟨hadd, ?_⟩
  have hδy : δ ≤ y := (le_mul_of_one_le_right (zero_le : (0 : O) ≤ δ) Ordinal.one_lt_omega0.le).trans hy
  have hcancel : δ + (y - δ) = δ + y := by
    rw [Ordinal.add_sub_cancel_of_le hδy, hadd]
  exact add_left_cancel hcancel

private lemma sub_lt_mul_nat_of_lt_succ {δ y : O} {k : ℕ}
    (hδy : δ ≤ y) (hy : y < δ * ((k + 1 : ℕ) : O)) :
    y - δ < δ * (k : O) := by
  by_contra hge
  push Not at hge
  have h1 : δ + δ * (k : O) ≤ δ + (y - δ) := (add_le_add_iff_left δ).2 hge
  have h2 : δ + δ * (k : O) = δ * ((k + 1 : ℕ) : O) := by
    have hcomm : (1 : O) + (k : O) = ((k + 1 : ℕ) : O) := by
      rw [← Nat.cast_one, ← Nat.cast_add, add_comm]
    calc
      δ + δ * (k : O) = δ * 1 + δ * (k : O) := by rw [mul_one]
      _ = δ * (1 + (k : O)) := (mul_add δ 1 (k : O)).symm
      _ = δ * ((k + 1 : ℕ) : O) := by rw [hcomm]
  rw [h2, Ordinal.add_sub_cancel_of_le hδy] at h1
  exact hy.not_ge h1

private lemma subStep_le_bound {δ H₀ : O} {Y : Finset O}
    (hY : ∀ y ∈ Y, y ≤ H₀) : ∀ y ∈ subStep δ Y, y ≤ H₀ := by
  intro u hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
  exact (Ordinal.sub_le_self y δ).trans (hY y (Finset.mem_filter.mp hy).1)

private lemma subStep_iter_le_bound {δ H₀ : O} {Y : Finset O}
    (hY : ∀ y ∈ Y, y ≤ H₀) : ∀ k : ℕ, ∀ y ∈ (subStep δ)^[k] Y, y ≤ H₀ := by
  intro k
  induction k with
  | zero => exact hY
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact subStep_le_bound ih

/-- Iterated `k`-step `δ`-subtraction preserves `IsoReflectsBelow rows n δ`. -/
theorem isoReflectsBelow_iter_subStep
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : ∀ y ∈ Y, y ≤ H₀) (k : ℕ) :
    IsoReflectsBelow rows n (prevWallSup rows H₀) Y ↔
    IsoReflectsBelow rows n (prevWallSup rows H₀) ((subStep (prevWallSup rows H₀))^[k] Y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (isoReflectsBelow_step_sub_sup hR hn hmin (subStep_iter_le_bound hY k))

private lemma subStep_iter_exact {δ : O} (hδ0 : 0 < δ) :
    ∀ (k : ℕ) (Y : Finset O),
      (∀ y ∈ Y, y < δ * ω → y < δ * (k : O)) →
      (subStep δ)^[k] Y = Y.filter (δ * ω ≤ ·) := by
  intro k
  induction k with
  | zero =>
    intro Y hY
    simp only [Function.iterate_zero, id_eq]
    ext y
    simp only [Finset.mem_filter, iff_self_and]
    intro hy
    by_contra hlt
    push Not at hlt
    have h0 := hY y hy hlt
    rw [Nat.cast_zero, mul_zero] at h0
    exact (zero_le : (0 : O) ≤ y).not_gt h0
  | succ k ih =>
    intro Y hY
    rw [Function.iterate_succ_apply]
    have hstep_bound : ∀ u ∈ subStep δ Y, u < δ * ω → u < δ * (k : O) := by
      intro u hu huω
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
      have hδy : δ ≤ y := (Finset.mem_filter.mp hy).2.le
      have hyω : y < δ * ω := by
        by_contra hge
        push Not at hge
        have habs := (mul_omega_absorb_left hge).2
        rw [habs] at huω
        exact huω.not_ge hge
      exact sub_lt_mul_nat_of_lt_succ hδy (hY y hyY hyω)
    rw [ih (subStep δ Y) hstep_bound]
    ext u
    simp only [Finset.mem_filter, subStep, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, ⟨hyY, _⟩, rfl⟩, huω⟩
      have hy_ge : δ * ω ≤ y := huω.trans (Ordinal.sub_le_self y δ)
      have habs := (mul_omega_absorb_left hy_ge).2
      rw [habs]
      exact ⟨hyY, hy_ge⟩
    · rintro ⟨huY, huω⟩
      have hδu : δ < u :=
        lt_of_lt_of_le (by simpa [mul_one] using mul_lt_mul_of_pos_left Ordinal.one_lt_omega0 hδ0) huω
      have habs := (mul_omega_absorb_left huω).2
      exact ⟨⟨u, ⟨huY, hδu⟩, habs⟩, huω⟩

private lemma exists_nat_mul_bound_lt_mul_omega {δ : O} (hδ0 : 0 < δ) (Y : Finset O) :
    ∃ k : ℕ, ∀ y ∈ Y, y < δ * ω → y < δ * (k : O) := by
  have hsingle : ∀ y : O, y < δ * ω → ∃ k : ℕ, y < δ * (k : O) := by
    intro y hy
    have hdiv : y / δ < ω := (Ordinal.lt_mul_iff_div_lt hδ0.ne').mp hy
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiv
    refine ⟨m + 1, ?_⟩
    calc
      y = δ * (y / δ) + y % δ := (Ordinal.div_add_mod y δ).symm
      _ < δ * (y / δ) + δ := (add_lt_add_iff_left _).2 (Ordinal.mod_lt y hδ0.ne')
      _ = δ * ((y / δ) + 1) := by rw [mul_add, mul_one]
      _ = δ * ((m + 1 : ℕ) : O) := by rw [hm, Nat.cast_add, Nat.cast_one]
  induction Y using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    obtain ⟨k₁, hk₁⟩ := ih
    by_cases haω : a < δ * ω
    · obtain ⟨k₂, hk₂⟩ := hsingle a haω
      refine ⟨max k₁ k₂, fun y hy hyω => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact hk₂.trans_le ((Ordinal.isNormal_mul_right hδ0).monotone (Nat.cast_le.mpr (le_max_right k₁ k₂)))
      · exact (hk₁ y hys hyω).trans_le ((Ordinal.isNormal_mul_right hδ0).monotone (Nat.cast_le.mpr (le_max_left k₁ k₂)))
    · refine ⟨k₁, fun y hy hyω => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact absurd hyω haω
      · exact hk₁ y hys hyω

/-- **Universal `δ * ω`-Absorption Elimination (`1 ≤ n`).**
At any `IsLeastNonPosWall rows n H₀` (`δ := prevWallSup rows H₀`), for **every** finite
`Y ⊆ [0, H₀]`, `Y` admits an `R_n`-isomorphism into `Set.Iio δ` if and only if
`Y.filter (δ * ω ≤ ·)` does. -/
theorem isoReflectsBelow_iff_filter_ge_sup_mul_omega
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : ∀ y ∈ Y, y ≤ H₀) :
    IsoReflectsBelow rows n (prevWallSup rows H₀) Y ↔
    IsoReflectsBelow rows n (prevWallSup rows H₀) (Y.filter (prevWallSup rows H₀ * ω ≤ ·)) := by
  set δ := prevWallSup rows H₀
  have hδ0 : 0 < δ := (leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin).1
  obtain ⟨k, hk⟩ := exists_nat_mul_bound_lt_mul_omega hδ0 Y
  rw [isoReflectsBelow_iter_subStep hR hn hmin hY k, subStep_iter_exact hδ0 k Y hk]

/-- **Exact `< δ` vs `< H₀` Reflection Equivalence (`1 ≤ n`).**
At any `IsLeastNonPosWall rows n H₀` (`δ := prevWallSup rows H₀`), for **every** finite
`Y ⊆ [0, H₀]`, `Y` admits an `R_n`-isomorphism into `Set.Iio δ` if and only if `Y` admits an
`R_n`-isomorphism into `Set.Iio H₀`. -/
theorem isoReflectsBelow_sup_iff_lt_top
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (_hY : ∀ y ∈ Y, y ≤ H₀) :
    IsoReflectsBelow rows n (prevWallSup rows H₀) Y ↔
    IsoReflectsBelow rows n H₀ Y := by
  set δ := prevWallSup rows H₀
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hn hmin
  constructor
  · intro ⟨f, hf, hlt⟩
    exact ⟨f, hf, fun y hy => (hlt y hy).trans hδ_lt⟩
  · intro ⟨f, hf, hlt⟩
    have hrow : rows 1 δ H₀ := leastNonPosWall_rowOne_from_sup hR hn hmin
    have himg_lt : ∀ u ∈ Y.image f, u < H₀ := by
      intro u hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      exact hlt y hy
    have himg_refl : IsoReflectsBelow rows n δ (Y.image f) :=
      isoReflectsBelow_of_rowOne hR hn hrow himg_lt
    exact isoReflectsBelow_of_iso hf himg_refl

/-- **Three-Way Reflection Equivalence (`1 ≤ n`).**
For every finite `Y ⊆ [0, H₀]`, reflecting below `H₀`, reflecting below `δ`, and reflecting
`Y ∩ [δ * ω, H₀]` below `δ` are all equivalent. -/
theorem isoReflectsBelow_three_way_iff
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : ∀ y ∈ Y, y ≤ H₀) :
    (IsoReflectsBelow rows n H₀ Y ↔ IsoReflectsBelow rows n (prevWallSup rows H₀) Y) ∧
    (IsoReflectsBelow rows n (prevWallSup rows H₀) Y ↔
      IsoReflectsBelow rows n (prevWallSup rows H₀) (Y.filter (prevWallSup rows H₀ * ω ≤ ·))) :=
  ⟨(isoReflectsBelow_sup_iff_lt_top hR hn hmin hY).symm,
   isoReflectsBelow_iff_filter_ge_sup_mul_omega hR hn hmin hY⟩

end AbsorptionElimination

/-! ### 3. Unconditional `SignedTopMinimal` Truncation & Inclusion-Minimal Anatomy (`1 ≤ n`) -/

section SignedTopTruncation

variable {rows : Rows} {n : ℕ}

/-- **Unconditional `SignedTopMinimal` Truncation to `[δ * ω, H₀]` (`1 ≤ n`).**
At any `IsLeastNonPosWall rows n H₀`, **every** `SignedTopMinimal` witness `Y` of `H₀`
(of arbitrary cardinality, with no `IsMinCardSignedMinOf` or `2 ≤ n` assumption) truncates to
a `SignedTopMinimal` witness `Y.filter (δ * ω ≤ ·)` of `H₀`. -/
theorem signedTopMinimal_filter_ge_sup_mul_omega
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : SignedTopMinimal rows n Y H₀) :
    SignedTopMinimal rows n (Y.filter (prevWallSup rows H₀ * ω ≤ ·)) H₀ := by
  set δ := prevWallSup rows H₀
  have habs := leastNonPosWall_absorb_sup hR hn hmin
  have hH₀_mem : H₀ ∈ Y.filter (δ * ω ≤ ·) := Finset.mem_filter.mpr ⟨hY.1, habs.2.2⟩
  have hle : ∀ y ∈ Y.filter (δ * ω ≤ ·), y ≤ H₀ := fun y hy => hY.2.1 y (Finset.mem_filter.mp hy).1
  rw [signedTopMinimal_iff_not_isoReflectsBelow hH₀_mem hle]
  intro hrefl
  have h1 : IsoReflectsBelow rows n δ (Y.filter (δ * ω ≤ ·)) :=
    (isoReflectsBelow_sup_iff_lt_top hR hn hmin hle).2 hrefl
  have h2 : IsoReflectsBelow rows n δ Y :=
    (isoReflectsBelow_iff_filter_ge_sup_mul_omega hR hn hmin hY.2.1).2 h1
  have h3 : IsoReflectsBelow rows n H₀ Y :=
    (isoReflectsBelow_sup_iff_lt_top hR hn hmin hY.2.1).1 h2
  exact ((signedTopMinimal_iff_not_isoReflectsBelow hY.1 hY.2.1).1 hY) h3

/-- Every `SignedTopMinimal` witness `Y` of `IsLeastNonPosWall rows n H₀` has at least two
elements in `[δ * ω, H₀]` (hence `∃ y ∈ Y, δ * ω ≤ y ∧ y < H₀`). -/
theorem signedTopMinimal_absorbed_exists_lt_top
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : SignedTopMinimal rows n Y H₀) :
    ∃ y ∈ Y, prevWallSup rows H₀ * ω ≤ y ∧ y < H₀ := by
  set δ := prevWallSup rows H₀
  have htrunc := signedTopMinimal_filter_ge_sup_mul_omega hR hn hmin hY
  set Y' : Finset O := Y.filter (δ * ω ≤ ·)
  by_contra hnone
  push Not at hnone
  have hsub : Y' = {H₀} := by
    ext y
    simp only [Finset.mem_singleton, Y', Finset.mem_filter]
    constructor
    · rintro ⟨hyY, hyω⟩
      exact le_antisymm (hY.2.1 y hyY) (hnone y hyY hyω)
    · rintro rfl
      exact ⟨hY.1, (leastNonPosWall_absorb_sup hR hn hmin).2.2⟩
  have hδ0 : 0 < δ := (leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin).1
  have hH₀0 : 0 < H₀ := hδ0.trans (leastNonPosWall_sup_lt hR hn hmin)
  have hsing : IsoReflectsBelow rows n H₀ Y' := by
    rw [hsub]
    exact isoReflectsBelow_singleton hR hH₀0
  exact ((signedTopMinimal_iff_not_isoReflectsBelow htrunc.1 htrunc.2.1).1 htrunc) hsing

theorem signedTopMinimal_absorbed_card_ge_two
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : SignedTopMinimal rows n Y H₀) :
    2 ≤ (Y.filter (prevWallSup rows H₀ * ω ≤ ·)).card := by
  set δ := prevWallSup rows H₀
  obtain ⟨y, hyY, hyω, hyH₀⟩ := signedTopMinimal_absorbed_exists_lt_top hR hn hmin hY
  have htrunc := signedTopMinimal_filter_ge_sup_mul_omega hR hn hmin hY
  have hsub : ({y, H₀} : Finset O) ⊆ Y.filter (δ * ω ≤ ·) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_filter.mpr ⟨hyY, hyω⟩
    · rw [Finset.mem_singleton.mp hz']
      exact htrunc.1
  have hcard : ({y, H₀} : Finset O).card = 2 := Finset.card_pair hyH₀.ne
  exact hcard ▸ Finset.card_le_card hsub

/-- Every `IsSignedMinOf rows n m T H₀` yields a `SignedTopMinimal` witness `Finset.univ.image w`. -/
theorem signedTopMinimal_of_isSignedMinOf
    {m : ℕ} {T : TblN n (m + 1)} {w : Fin (m + 1) → O} {H₀ : O}
    (hT : IsSignedMinOf rows n m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows n m T w)
    (hw_last : w (Fin.last m) = H₀) :
    SignedTopMinimal rows n (Finset.univ.image w) H₀ := by
  have hmem : ∀ i : Fin (m + 1), w i ∈ Finset.univ.image w := fun i =>
    Finset.mem_image_of_mem w (Finset.mem_univ i)
  refine ⟨hw_last ▸ hmem (Fin.last m), ?_, ?_⟩
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    rw [← hw_last]
    exact hw_mono.monotone (Fin.le_last i)
  · intro f hf
    have hcomp_mono : StrictMono (f ∘ w) := fun i j hij =>
      hf.1 (hmem i) (hmem j) (hw_mono hij)
    have hcomp_real : RealizesTbl rows n m T (f ∘ w) := by
      rw [← hw_real]
      refine (tblN_eq_iff_of_strictMono hw_mono hcomp_mono).2 fun i j q => ?_
      exact hf.2 (w i) (hmem i) (w j) (hmem j) (q.val + 1) (by omega) q.isLt
    have h := hT.2 (f ∘ w) hcomp_real
    simpa [Function.comp, hw_last] using h

/-- **Strict absorption `δ * ω < H₀` unconditionally for all `1 ≤ n`.**
Follows directly from `SignedTopMinimal` truncation (without `Case B` or `2 ≤ n`). -/
theorem leastNonPosWall_sup_mul_omega_lt_of_absorption
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀) :
    prevWallSup rows H₀ * ω < H₀ := by
  have hS : H₀ ∈ SignedMinSet rows n := hardWall_subset_signedMinSet hR hn hmin.1
  obtain ⟨m, T, hT⟩ := hS
  obtain ⟨w, hw_mono, hw_real, hw_last⟩ := hT.1
  have hSTM := signedTopMinimal_of_isSignedMinOf hT hw_mono hw_real hw_last
  obtain ⟨y, _, hyω, hyH₀⟩ := signedTopMinimal_absorbed_exists_lt_top hR hn hmin hSTM
  exact hyω.trans_lt hyH₀

/-- **Inclusion-Minimal `SignedTopMinimal` Anatomy (`1 ≤ n`).**
Every inclusion-minimal `SignedTopMinimal` witness `Y` of `IsLeastNonPosWall rows n H₀` lies
entirely in `[δ * ω, H₀]`, has `2 ≤ Y.card`, and every proper subset `Y' ⊂ Y` iso-reflects
below `δ`. -/
theorem inclusionMinimal_signedTopMinimal_anatomy
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hInc : InclusionMinimalSignedTop rows n Y H₀) :
    (∀ y ∈ Y, prevWallSup rows H₀ * ω ≤ y ∧ y ≤ H₀) ∧
    2 ≤ Y.card ∧
    (∀ Y' : Finset O, Y' ⊂ Y → IsoReflectsBelow rows n (prevWallSup rows H₀) Y') := by
  set δ := prevWallSup rows H₀
  have htrunc := signedTopMinimal_filter_ge_sup_mul_omega hR hn hmin hInc.1
  have heq : Y.filter (δ * ω ≤ ·) = Y := by
    by_contra hne
    have hss : Y.filter (δ * ω ≤ ·) ⊂ Y :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ Y, hne⟩
    exact hInc.2 _ hss htrunc
  have hmem : ∀ y ∈ Y, δ * ω ≤ y ∧ y ≤ H₀ := fun y hy => by
    have hy' : y ∈ Y.filter (δ * ω ≤ ·) := by rwa [heq]
    exact ⟨(Finset.mem_filter.mp hy').2, hInc.1.2.1 y hy⟩
  have hcard : 2 ≤ Y.card := by
    rw [← heq]
    exact signedTopMinimal_absorbed_card_ge_two hR hn hmin hInc.1
  refine ⟨hmem, hcard, fun Y' hY' => ?_⟩
  have hY'le : ∀ y ∈ Y', y ≤ H₀ := fun y hy => hInc.1.2.1 y (hY'.1 hy)
  by_cases hH₀' : H₀ ∈ Y'
  · have hnot : ¬ SignedTopMinimal rows n Y' H₀ := hInc.2 Y' hY'
    rw [signedTopMinimal_iff_not_isoReflectsBelow hH₀' hY'le, not_not] at hnot
    exact (isoReflectsBelow_sup_iff_lt_top hR hn hmin hY'le).2 hnot
  · have hY'lt : ∀ y ∈ Y', y < H₀ := fun y hy =>
      lt_of_le_of_ne (hY'le y hy) fun hEq => hH₀' (hEq ▸ hy)
    exact isoReflectsBelow_of_rowOne hR hn (leastNonPosWall_rowOne_from_sup hR hn hmin) hY'lt

/-- **Unconditional `δ * ω ≤ w 0` for every `IsMinCardSignedMinOf` witness at ALL `1 ≤ n`.**
Generalizes `Walls3CaseAMinCardAbsorption.minCardSignedMin_sup_mul_omega_le_bottom` from
`2 ≤ level` to all `1 ≤ n`. -/
theorem isMinCardSignedMinOf_sup_mul_omega_le_bottom
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {m : ℕ} {T : TblN n (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows n m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows n m T w)
    (hw_last : w (Fin.last m) = H₀) :
    prevWallSup rows H₀ * ω ≤ w ⟨0, Nat.zero_lt_succ m⟩ := by
  set δ := prevWallSup rows H₀
  have hSTM := signedTopMinimal_of_isSignedMinOf hMC.1 hw_mono hw_real hw_last
  have htrunc := signedTopMinimal_filter_ge_sup_mul_omega hR hn hmin hSTM
  set Y' : Finset O := (Finset.univ.image w).filter (δ * ω ≤ ·)
  by_contra hlt
  push Not at hlt
  have hnotmem : w ⟨0, Nat.zero_lt_succ m⟩ ∉ Y' := by
    simp only [Y', Finset.mem_filter]
    exact fun h => hlt.not_ge h.2
  have hss : Y' ⊂ Finset.univ.image w := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq => ?_⟩
    exact hnotmem (hEq ▸ Finset.mem_image_of_mem w (Finset.mem_univ _))
  have hcard_lt : Y'.card < (Finset.univ.image w).card := Finset.card_lt_card hss
  have himg_card : (Finset.univ.image w).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hw_mono.injective, Finset.card_univ, Fintype.card_fin]
  rw [himg_card] at hcard_lt
  have hY'ne : Y'.Nonempty := ⟨H₀, htrunc.1⟩
  have hY'pos : 0 < Y'.card := Finset.card_pos.mpr hY'ne
  let k : ℕ := Y'.card - 1
  have hk_succ : k + 1 = Y'.card := Nat.sub_add_cancel hY'pos
  have hk_lt : k < m := by omega
  let e : Fin (k + 1) ≃o Y' := Y'.orderIsoOfFin hk_succ.symm
  let u : Fin (k + 1) → O := fun i => (e i).1
  have hu_mono : StrictMono u := fun i j hij => e.strictMono hij
  have hu_last : u (Fin.last k) = H₀ := by
    apply le_antisymm (htrunc.2.1 (u (Fin.last k)) (e (Fin.last k)).2)
    let hidx := e.symm ⟨H₀, htrunc.1⟩
    have hle : u hidx ≤ u (Fin.last k) := hu_mono.monotone (Fin.le_last hidx)
    simpa [u, hidx] using hle
  let T' : TblN n (k + 1) := tblN rows n (k + 1) (ext0 u)
  have hT'_signed : IsSignedMinOf rows n k T' H₀ := by
    refine ⟨⟨u, hu_mono, rfl, hu_last⟩, fun v hv => ?_⟩
    have hv_mono : StrictMono v := by
      intro i j hij
      have hcell1 := congr_arg Prod.fst (congr_fun (congr_fun hv i) j)
      have hcell2 := congr_arg Prod.fst (congr_fun (congr_fun hv j) i)
      simp only [T', tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
        Fin.eta] at hcell1 hcell2
      have h1 : v i ≤ v j := decide_eq_true_iff.mp (hcell1.trans (decide_eq_true (hu_mono hij).le))
      have h2 : ¬ (v j ≤ v i) := by
        intro hji
        have hfalse : decide (u j ≤ u i) = false := decide_eq_false (hu_mono hij).not_ge
        have htrue : decide (v j ≤ v i) = true := decide_eq_true hji
        rw [htrue, hfalse] at hcell2
        exact Bool.noConfusion hcell2
      exact lt_of_le_of_ne h1 fun hEq => h2 (by rw [hEq])
    let f : O → O := fun x => if hx : x ∈ Y' then v (e.symm ⟨x, hx⟩) else 0
    have hf_iso : IsIsoOnN rows n Y' f := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [f, dif_pos (Finset.mem_coe.mp hx), dif_pos (Finset.mem_coe.mp hy)]
        exact hv_mono (e.symm.strictMono (show (⟨x, Finset.mem_coe.mp hx⟩ : Y') < ⟨y, Finset.mem_coe.mp hy⟩ from hxy))
      · intro x hx y hy r hr1 hrn
        simp only [f, dif_pos hx, dif_pos hy]
        have hq : r - 1 < n := by omega
        have hiff := (tblN_eq_iff_of_strictMono hu_mono hv_mono).1 hv
          (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩) ⟨r - 1, hq⟩
        have hreq : r - 1 + 1 = r := by omega
        rw [hreq] at hiff
        simpa [u] using hiff
    have hle := htrunc.2.2 f hf_iso
    have hfH₀ : f H₀ = v (Fin.last k) := by
      simp only [f, dif_pos htrunc.1]
      congr 1
      apply e.injective
      ext
      simpa [u] using hu_last.symm
    rwa [hfH₀] at hle
  exact hMC.2 k hk_lt T' hT'_signed

end SignedTopTruncation

/-! ### 4. Exact `AbsorbedIsoReflectsAtLimitsN` Characterization of `HardWallConverseN n` (`1 ≤ n`) -/

section AbsorbedCharacterization

variable {n : ℕ}

/-- **`HardWallConverseN n ↔ AbsorbedIsoReflectsAtLimitsN n` (`1 ≤ n`).**
At additively principal positive limits `δ` of canonical order-`n` values below `coreBoundN n`,
`CoverReflects δ b → AbsorbedIsoReflects δ b` (isomorphism reflection of finite subsets of
`[δ * ω, b)` alone, with no parameters `< δ` and no points in `[δ, δ * ω)`) is equivalent to
`HardWallConverseN n`. -/
theorem hardWallConverseN_iff_absorbedIsoReflectsAtLimitsN (hn : 1 ≤ n) :
    HardWallConverseN n ↔ AbsorbedIsoReflectsAtLimitsN n := by
  have hR := presents_canon (· ≤ n) false
  have hP := posMinSet_eq_canonicalRange hn hR
  constructor
  · intro hconv δ b hδ0 _ hδb hb hcof hcr Y hY
    have hrow : canon (· ≤ n) false 1 δ b :=
      (hardWallConverseN_iff_coverRowOneN hn).1 hconv δ b hδ0 hδb hb hcof hcr
    exact isoReflectsBelow_of_rowOne hR hn hrow (fun y hy => (hY y hy).2)
  · intro habs
    by_contra hnot
    -- Take the least non-positive hard wall `H₀ < coreBoundN n`.
    let S : Set O := { H : O | H < coreBoundN n ∧ HardWall (canon (· ≤ n) false) H ∧
      H ∉ PosMinSet (canon (· ≤ n) false) n }
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hnot
      intro H hH hHW
      rw [← hP]
      by_contra hHnot
      have hmem : H ∈ S := ⟨hH, hHW, hHnot⟩
      rw [hempty] at hmem
      exact hmem
    let H₀ : O := sInf S
    have hH₀_mem : H₀ ∈ S := csInf_mem hSne
    have hmin : IsLeastNonPosWall (canon (· ≤ n) false) n H₀ := by
      refine ⟨hH₀_mem.2.1, hH₀_mem.2.2, fun H hHH₀ hHW => ?_⟩
      by_contra hHnot
      have hH_mem : H ∈ S := ⟨hHH₀.trans hH₀_mem.1, hHW, hHnot⟩
      exact hHH₀.not_ge (csInf_le (OrderBot.bddBelow S) hH_mem)
    set δ := prevWallSup (canon (· ≤ n) false) H₀
    have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin
    have hprinc := leastNonPosWall_sup_isPrincipal hR hn hmin
    have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hn hmin
    have hcof_pos : ∀ β < δ, ∃ W ∈ PosMinSet (canon (· ≤ n) false) n, β < W ∧ W < δ := by
      intro β hβ
      obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
      exact ⟨W, hmin.2.2 W (hWδ.trans hδ_lt) hWW, hβW, hWδ⟩
    have hcof_can : ∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ := by
      rw [← hP]; exact hcof_pos
    have hno_pos : ∀ W ∈ PosMinSet (canon (· ≤ n) false) n, W < H₀ + 1 → W < δ := by
      intro W hWP hWlt
      have hWle : W ≤ H₀ := Order.lt_add_one_iff.mp hWlt
      have hWltH : W < H₀ := lt_of_le_of_ne hWle fun hEq => hmin.2.1 (hEq ▸ hWP)
      by_contra hge
      push Not at hge
      exact leastNonPosWall_no_hardWall_between hR hn hmin hge hWltH (posMin_hardWall hR hn hWP)
    have hcr : CoverReflects (canon (· ≤ n) false) n δ (H₀ + 1) :=
      coverReflects_of_cofinal_posMin hR hn hlim.1 hcof_pos hno_pos
    have habs_H₀ : AbsorbedIsoReflects (canon (· ≤ n) false) n δ (H₀ + 1) :=
      habs δ (H₀ + 1) hlim.1 hprinc (hδ_lt.le.trans le_self_add)
        (Order.add_one_le_of_lt hH₀_mem.1) hcof_can hcr
    -- Take any `SignedTopMinimal` witness `Y` of `H₀`.
    obtain ⟨m, T, hT⟩ := hardWall_subset_signedMinSet hR hn hmin.1
    obtain ⟨w, hw_mono, hw_real, hw_last⟩ := hT.1
    have hSTM := signedTopMinimal_of_isSignedMinOf hT hw_mono hw_real hw_last
    have htrunc := signedTopMinimal_filter_ge_sup_mul_omega hR hn hmin hSTM
    set Y' : Finset O := (Finset.univ.image w).filter (δ * ω ≤ ·)
    have hY'_in : ∀ y ∈ Y', δ * ω ≤ y ∧ y < H₀ + 1 := fun y hy =>
      ⟨(Finset.mem_filter.mp hy).2, Order.lt_add_one_iff.mpr (htrunc.2.1 y hy)⟩
    have hrefl_δ : IsoReflectsBelow (canon (· ≤ n) false) n δ Y' := habs_H₀ Y' hY'_in
    have hrefl_H₀ : IsoReflectsBelow (canon (· ≤ n) false) n H₀ Y' :=
      (isoReflectsBelow_sup_iff_lt_top hR hn hmin htrunc.2.1).1 hrefl_δ
    exact ((signedTopMinimal_iff_not_isoReflectsBelow htrunc.1 htrunc.2.1).1 htrunc) hrefl_H₀

/-- **WALLS3 restated in absorbed form:**
`HardWallConverseN 3 ↔ AbsorbedIsoReflectsAtLimitsN 3`. -/
theorem walls3_iff_absorbedIsoReflectsAtLimits_three :
    HardWallConverseN 3 ↔ AbsorbedIsoReflectsAtLimitsN 3 :=
  hardWallConverseN_iff_absorbedIsoReflectsAtLimitsN (by decide)

end AbsorbedCharacterization

end LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection

#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isoReflectsBelow_of_rowOne
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isoReflectsBelow_filter_ge_iff_of_principal_limit
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isoReflectsBelow_filter_ge_iff
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isoReflectsBelow_insert_sup_iff
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isIsoOnN_sub_min1
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isoReflectsBelow_sub_sup_iff
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isoReflectsBelow_step_sub_sup
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isoReflectsBelow_iter_subStep
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isoReflectsBelow_iff_filter_ge_sup_mul_omega
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isoReflectsBelow_sup_iff_lt_top
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isoReflectsBelow_three_way_iff
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.signedTopMinimal_filter_ge_sup_mul_omega
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.signedTopMinimal_absorbed_exists_lt_top
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.signedTopMinimal_absorbed_card_ge_two
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.signedTopMinimal_of_isSignedMinOf
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.leastNonPosWall_sup_mul_omega_lt_of_absorption
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.inclusionMinimal_signedTopMinimal_anatomy
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.isMinCardSignedMinOf_sup_mul_omega_le_bottom
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.hardWallConverseN_iff_absorbedIsoReflectsAtLimitsN
#print axioms LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection.walls3_iff_absorbedIsoReflectsAtLimits_three
