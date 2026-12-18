import LogicUnity.CrossRepo.Walls3IsominimalCore
import LogicUnity.CrossRepo.Walls3PureBlockReduction
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import R1Calculator.Correctness

/-!
# Structural Closure, Least-Gap Dichotomy, and Cofinality Criteria for `IsoCoreN`

Target: `ROADMAP.md` Queue target `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

This module advances the structural theory of the level-`n` isominimal core `IsoCoreN rows n`
introduced in `Walls3IsominimalCore`, focusing on closure laws, the exact dichotomy at the least
ordinal outside `IsoCoreN`, the equivalence between pointwise-least positive realizations and
cofinality of `IsoCoreN`, and concrete `R_3` instantiations (explicitly beyond threshold-raising):

1. **Exact Closure Laws of `IsoCoreN rows n` (all `n ≥ 1`, unconditional):**
   - `zero_mem_isoCoreN`, `succ_mem_isoCoreN`, `add_nat_mem_isoCoreN`.
   - `min1_reaches_mem_isoCoreN` and `root_mem_isoCoreN`: if `β ∈ IsoCoreN rows n`,
     `Min1 (rows 1) κ`, and `rows 1 κ β`, then `κ ∈ IsoCoreN rows n`; in particular `IsoCoreN` is
     closed under `root (rows 1)`.
   - `isominimalN_shift_union_of_min1` and `min1_add_mem_isoCoreN`: upgrades hard-wall shift
     closure to *any* `Min1 (rows 1) κ` via `Walls3MulOmegaPowOmega.min1_shift_iff_N`.
   - `hardWall_sub_mem_isoCoreN` and `hardWall_add_mem_isoCoreN_iff`: for *any* hard wall `H`
     (even `H ∉ IsoCoreN`), `H + α ∈ IsoCoreN rows n → α ∈ IsoCoreN rows n`; when
     `H ∈ IsoCoreN rows n`, `H + α ∈ IsoCoreN rows n ↔ α ∈ IsoCoreN rows n`.
2. **General Limit-Jump Isominimality (`isominimalN_mul_omega_succ_jump`):**
   If `U` is a nonempty positive `n`-isominimal set with `B := U.max' hUne` and
   `rows 1 (B * ω) (B * ω + B + 1)` holds, then
   `insert (B * ω) (insert (B * ω + B + 1) (U.image (B * ω + ·)))` is `n`-isominimal.
   Hence `B * ω ∈ IsoCoreN rows n`, `B * ω + B + 1 ∈ IsoCoreN rows n`, and
   `∀ α ∈ IsoCoreN rows n, B * ω + α ∈ IsoCoreN rows n`.
3. **Least-Gap Dichotomy (`leastOutsideIsoCore_dichotomy`):**
   For `α₀ := leastOutsideIsoCore rows n = sInf { α | α ∉ IsoCoreN rows n }` and
   `δ := sSup { H | H < α₀ ∧ HardWall rows H }`, `α₀` is a nonzero limit ordinal `≤ coreBoundN n`,
   `IsLimitOfHardWalls rows δ` always holds, and either:
   - `δ = α₀`: `IsLimitOfHardWalls rows α₀`, `Min1 (rows 1) α₀`, `Ordinal.IsPrincipal (· + ·) α₀`,
     `rows 1 α₀ (α₀ + 1)`, and `∀ β ∈ IsoCoreN rows n, ¬ rows 1 α₀ β`; or
   - `δ < α₀`: `∀ y, δ ≤ y → y ≤ α₀ → rows 1 δ y`, and every `n`-isominimal witness containing
     any `y ∈ [δ, α₀)` has `α₀ < max U` (so `IsoCoreN` fails downward closure).
4. **Pointwise-Least Realizations ↔ Cofinality (`isoCoreN_cofinal_of_pointwiseLeast`):**
   If every satisfiable positive `R_n`-demand has a pointwise-least realization, then
   `PosMinSet rows n ⊆ IsoCoreN rows n`, `IsoCoreN (canon (· ≤ n) false) n` is cofinal in
   `coreBoundN n`, and every hard wall satisfies `H ∈ IsoCoreN rows n ↔ H ∈ PosMinSet rows n`.
5. **Concrete `R_3` Instantiations:**
   For any pure `presents (· ≤ 3) false R` with first proper row-3 pair `(a₀, T)`:
   `coreBound ∈ IsoCoreN R 3`, `Set.Iio (coreBound * 2) ⊆ IsoCoreN R 3`,
   `coreBound * 2 ≤ leastOutsideIsoCore R 3`, and
   `IsominimalN R 3 {T * ω, T * ω + a₀, T * (ω + 1), T * (ω + 1) + 1}`.
6. **`R1Calculator` `< ε₀` Verification (`by decide`)**.
-/

namespace LogicUnity.CrossRepo.Walls3IsoCoreStructure

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnKappaIndex RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode Walls3GlobalBoundBarrier
open Walls3IsominimalCore Walls3PureBlockReduction Walls3MulOmegaPowOmega
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open R3FirstReduct (RowTargetsAbove)
open Alexander313.Carlson (coreBound)
open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma zero_le_O (x : O) : (0 : O) ≤ x := zero_le

private lemma rows_le_of_presents {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_local {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (x : O) : rows k x x :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl x

private lemma hardWall_not_rows_local {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    {u y : O} (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := by
  intro h
  exact hH u hu y hy (Proofs.N61.presented_row_down hR hl hkl hk1 h)

/-! ### 1. Exact Closure Laws of `IsoCoreN` -/

section ClosureLaws

variable {rows : Rows} {n : ℕ}

theorem zero_mem_isoCoreN : (0 : O) ∈ IsoCoreN rows n := by
  refine ⟨{0}, Finset.mem_singleton_self 0, ?_⟩
  intro f _ x hx
  rw [Finset.mem_singleton.mp hx]
  exact zero_le_O (f 0)

theorem isominimalN_insert_succ {U : Finset O} (hU : IsominimalN rows n U)
    {α : O} (hα : α ∈ U) : IsominimalN rows n (insert (α + 1) U) := by
  intro f hf x hx
  have hfU : ∀ u ∈ U, u ≤ f u := hU f (hf.mono (Finset.subset_insert _ _))
  rcases Finset.mem_insert.mp hx with rfl | hxU
  · have hlt : f α < f (α + 1) :=
      hf.1 α (Finset.mem_insert_of_mem hα) (α + 1) (Finset.mem_insert_self _ _)
        (Order.lt_succ α)
    exact Order.succ_le_of_lt ((hfU α hα).trans_lt hlt)
  · exact hfU x hxU

theorem succ_mem_isoCoreN {α : O} (hα : α ∈ IsoCoreN rows n) :
    α + 1 ∈ IsoCoreN rows n := by
  obtain ⟨U, hαU, hU⟩ := hα
  exact ⟨insert (α + 1) U, Finset.mem_insert_self _ _, isominimalN_insert_succ hU hαU⟩

theorem add_nat_mem_isoCoreN {α : O} (hα : α ∈ IsoCoreN rows n) (k : ℕ) :
    α + (k : O) ∈ IsoCoreN rows n := by
  induction k with
  | zero => simpa using hα
  | succ k ih =>
    simpa [Nat.cast_succ, add_assoc] using succ_mem_isoCoreN ih

/-- If `U` is `n`-isominimal with `β ∈ U`, `Min1 (rows 1) κ`, and `rows 1 κ β`,
then `insert κ U` is `n`-isominimal. -/
theorem isominimalN_insert_min1_of_reach
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {U : Finset O} (hU : IsominimalN rows n U)
    {κ β : O} (hβU : β ∈ U) (hκ : Min1 (rows 1) κ) (hreach : rows 1 κ β) :
    IsominimalN rows n (insert κ U) := by
  have L := rowOneLaws_N hR hn
  intro f hf x hx
  have hfU : ∀ u ∈ U, u ≤ f u := hU f (hf.mono (Finset.subset_insert _ _))
  rcases Finset.mem_insert.mp hx with hxκ | hxU
  · rw [hxκ]
    by_contra hlt
    push Not at hlt
    have hκ_mem : κ ∈ insert κ U := Finset.mem_insert_self _ _
    have hβ_mem : β ∈ insert κ U := Finset.mem_insert_of_mem hβU
    have hf_reach : rows 1 (f κ) (f β) := hf.2 κ hκ_mem β hβ_mem 1 le_rfl hn hreach
    have hκ_le_β : κ ≤ β := rows_le_of_presents hR hn hreach
    have hκ_le_fβ : κ ≤ f β := hκ_le_β.trans (hfU β hβU)
    have hback : rows 1 (f κ) κ := L.between hf_reach hlt.le hκ_le_fβ
    exact hκ (f κ) hlt hback
  · exact hfU x hxU

/-- `IsoCoreN` is downward closed along `rows 1`-reachability from any `Min1 (rows 1)` ordinal. -/
theorem min1_reaches_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {κ β : O} (hβ : β ∈ IsoCoreN rows n) (hκ : Min1 (rows 1) κ) (hreach : rows 1 κ β) :
    κ ∈ IsoCoreN rows n := by
  obtain ⟨U, hβU, hU⟩ := hβ
  exact ⟨insert κ U, Finset.mem_insert_self _ _,
    isominimalN_insert_min1_of_reach hR hn hU hβU hκ hreach⟩

/-- `IsoCoreN` is closed under `root (rows 1)`. -/
theorem root_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {β : O} (hβ : β ∈ IsoCoreN rows n) :
    root (rows 1) β ∈ IsoCoreN rows n := by
  have L := rowOneLaws_N hR hn
  exact min1_reaches_mem_isoCoreN hR hn hβ (min1_root_N hR hn β) (root_mem L β)

/-- **`Min1` shift closure of `IsominimalN`:**
Upgrades `isominimalN_shift_union_of_hardWall` to *any* `Min1 (rows 1) κ` using
`Walls3MulOmegaPowOmega.min1_shift_iff_N`. -/
theorem isominimalN_shift_union_of_min1
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {κ : O} (hκ : Min1 (rows 1) κ)
    {V U : Finset O} (hV : IsominimalN rows n V) (hκV : κ ∈ V)
    (hU : IsominimalN rows n U) (hUpos : ∀ u ∈ U, 0 < u) :
    IsominimalN rows n (V ∪ U.image (κ + ·)) := by
  let W : Finset O := V ∪ U.image (κ + ·)
  intro f hf
  have hfV : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
  have hκ_le : κ ≤ f κ := hfV κ hκV
  have hκ_lt_fκu : ∀ u ∈ U, κ < f (κ + u) := by
    intro u hu
    have hlt : κ < κ + u := lt_add_of_pos_right κ (hUpos u hu)
    have hmem : κ + u ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem (κ + ·) hu)
    exact hκ_le.trans_lt (hf.1 κ (Finset.mem_union_left _ hκV) (κ + u) hmem hlt)
  let g : O → O := fun u => f (κ + u) - κ
  have hg_eq : ∀ u ∈ U, κ + g u = f (κ + u) :=
    fun u hu => Ordinal.add_sub_cancel_of_le (hκ_lt_fκu u hu).le
  have hg_pos : ∀ u ∈ U, 0 < g u := by
    intro u hu
    have hlt : κ + 0 < κ + g u := by simpa [hg_eq u hu] using hκ_lt_fκu u hu
    exact (add_lt_add_iff_left κ).mp hlt
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hκx : κ + x ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hx)
      have hκy : κ + y ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hy)
      have hflt : f (κ + x) < f (κ + y) :=
        hf.1 (κ + x) hκx (κ + y) hκy ((add_lt_add_iff_left κ).mpr hxy)
      rw [← hg_eq x hx, ← hg_eq y hy] at hflt
      exact (add_lt_add_iff_left κ).mp hflt
    · intro x hx y hy k hk1 hkn hr
      have hxy : x ≤ y := rows_le_of_presents hR hkn hr
      have hκx : κ + x ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hx)
      have hκy : κ + y ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hy)
      have hκr : rows k (κ + x) (κ + y) :=
        (min1_shift_iff_N hR hn hκ y x (hUpos x hx) hxy k hk1 hkn).mpr hr
      have hfr : rows k (f (κ + x)) (f (κ + y)) := hf.2 (κ + x) hκx (κ + y) hκy k hk1 hkn hκr
      rw [← hg_eq x hx, ← hg_eq y hy] at hfr
      have hg_le : g x ≤ g y :=
        (add_le_add_iff_left κ).mp (rows_le_of_presents hR hkn hfr)
      exact (min1_shift_iff_N hR hn hκ (g y) (g x) (hg_pos x hx) hg_le k hk1 hkn).mp hfr
  have hg_ge : ∀ u ∈ U, u ≤ g u := hU g hg_cov
  intro x hx
  rcases Finset.mem_union.mp hx with hxV | hxImg
  · exact hfV x hxV
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxImg
    rw [← hg_eq u hu]
    exact (add_le_add_iff_left κ).mpr (hg_ge u hu)

/-- Variant of `isominimalN_shift_union_of_min1` that requires no positivity hypothesis on `U`,
dropping `0` before shifting (valid because `HardWall rows 0` forbids `rows k 0 y` for `0 < y`). -/
theorem isominimalN_shift_union_of_min1_any
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {κ : O} (hκ : Min1 (rows 1) κ)
    {V U : Finset O} (hV : IsominimalN rows n V) (hκV : κ ∈ V)
    (hU : IsominimalN rows n U) :
    IsominimalN rows n (V ∪ (U.filter (0 < ·)).image (κ + ·)) := by
  let Upos : Finset O := U.filter (0 < ·)
  let W : Finset O := V ∪ Upos.image (κ + ·)
  have h0W : HardWall rows 0 := hardWall_zero hR hn
  intro f hf
  have hfV : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
  have hκ_le : κ ≤ f κ := hfV κ hκV
  have hκ_lt_fκu : ∀ u ∈ U, 0 < u → κ < f (κ + u) := by
    intro u hu hu0
    have hlt : κ < κ + u := lt_add_of_pos_right κ hu0
    have hmem : κ + u ∈ W :=
      Finset.mem_union_right V (Finset.mem_image_of_mem (κ + ·) (Finset.mem_filter.mpr ⟨hu, hu0⟩))
    exact hκ_le.trans_lt (hf.1 κ (Finset.mem_union_left _ hκV) (κ + u) hmem hlt)
  let g : O → O := fun u => if 0 < u then f (κ + u) - κ else 0
  have hg_eq : ∀ u ∈ U, 0 < u → κ + g u = f (κ + u) := by
    intro u hu hu0
    simp only [g, if_pos hu0]
    exact Ordinal.add_sub_cancel_of_le (hκ_lt_fκu u hu hu0).le
  have hg_pos : ∀ u ∈ U, 0 < u → 0 < g u := by
    intro u hu hu0
    have hlt : κ + 0 < κ + g u := by simpa [hg_eq u hu hu0] using hκ_lt_fκu u hu hu0
    exact (add_lt_add_iff_left κ).mp hlt
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hy0 : 0 < y := (zero_le_O x).trans_lt hxy
      by_cases hx0 : 0 < x
      · have hκx : κ + x ∈ W :=
          Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx0⟩))
        have hκy : κ + y ∈ W :=
          Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, hy0⟩))
        have hflt : f (κ + x) < f (κ + y) :=
          hf.1 (κ + x) hκx (κ + y) hκy ((add_lt_add_iff_left κ).mpr hxy)
        rw [← hg_eq x hx hx0, ← hg_eq y hy hy0] at hflt
        exact (add_lt_add_iff_left κ).mp hflt
      · simp only [g, if_neg hx0]
        simpa [g, if_pos hy0] using hg_pos y hy hy0
    · intro x hx y hy k hk1 hkn hr
      have hxy : x ≤ y := rows_le_of_presents hR hkn hr
      rcases hxy.lt_or_eq with hlt | rfl
      · have hy0 : 0 < y := (zero_le_O x).trans_lt hlt
        have hx0 : 0 < x := by
          by_contra hx0
          have hx_eq : x = 0 := le_antisymm (le_of_not_gt hx0) (zero_le_O x)
          subst hx_eq
          exact hardWall_not_rows_local hR hn h0W hk1 hkn le_rfl hy0 hr
        have hκx : κ + x ∈ W :=
          Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx0⟩))
        have hκy : κ + y ∈ W :=
          Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, hy0⟩))
        have hκr : rows k (κ + x) (κ + y) :=
          (min1_shift_iff_N hR hn hκ y x hx0 hlt.le k hk1 hkn).mpr hr
        have hfr : rows k (f (κ + x)) (f (κ + y)) := hf.2 (κ + x) hκx (κ + y) hκy k hk1 hkn hκr
        rw [← hg_eq x hx hx0, ← hg_eq y hy hy0] at hfr
        have hg_le : g x ≤ g y :=
          (add_le_add_iff_left κ).mp (rows_le_of_presents hR hkn hfr)
        exact (min1_shift_iff_N hR hn hκ (g y) (g x) (hg_pos x hx hx0) hg_le k hk1 hkn).mp hfr
      · exact rows_refl_local hR hk1 hkn (g x)
  have hg_ge : ∀ u ∈ U, u ≤ g u := hU g hg_cov
  intro x hx
  rcases Finset.mem_union.mp hx with hxV | hxImg
  · exact hfV x hxV
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxImg
    obtain ⟨huU, hu0⟩ := Finset.mem_filter.mp hu
    rw [← hg_eq u huU hu0]
    exact (add_le_add_iff_left κ).mpr (hg_ge u huU)

/-- Additive closure of `IsoCoreN` on the left by any `Min1 (rows 1)` element in `IsoCoreN`. -/
theorem min1_add_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {κ α : O} (hκ : Min1 (rows 1) κ) (hκ_mem : κ ∈ IsoCoreN rows n)
    (hα_mem : α ∈ IsoCoreN rows n) :
    κ + α ∈ IsoCoreN rows n := by
  rcases eq_or_lt_of_le (zero_le_O α) with h0 | hαpos
  · simpa [← h0] using hκ_mem
  · obtain ⟨V, hκV, hV⟩ := hκ_mem
    obtain ⟨U, hαU, hU⟩ := hα_mem
    exact ⟨V ∪ (U.filter (0 < ·)).image (κ + ·),
      Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hαU, hαpos⟩)),
      isominimalN_shift_union_of_min1_any hR hn hκ hV hκV hU⟩

theorem root_add_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {β α : O} (hβ_mem : β ∈ IsoCoreN rows n) (hα_mem : α ∈ IsoCoreN rows n) :
    root (rows 1) β + α ∈ IsoCoreN rows n :=
  min1_add_mem_isoCoreN hR hn (min1_root_N hR hn β) (root_mem_isoCoreN hR hn hβ_mem) hα_mem

/-- Additive closure of `IsoCoreN` on the left by any hard wall in `IsoCoreN` (no positivity
assumption on the witness of `α`). -/
theorem hardWall_add_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H α : O} (hHW : HardWall rows H) (hH_mem : H ∈ IsoCoreN rows n)
    (hα_mem : α ∈ IsoCoreN rows n) :
    H + α ∈ IsoCoreN rows n := by
  rcases eq_or_lt_of_le (zero_le_O α) with h0 | hαpos
  · simpa [← h0] using hH_mem
  · obtain ⟨V, hHV, hV⟩ := hH_mem
    obtain ⟨U, hαU, hU⟩ := hα_mem
    let Upos : Finset O := U.filter (0 < ·)
    let W : Finset O := V ∪ Upos.image (H + ·)
    have h0W : HardWall rows 0 := hardWall_zero hR hn
    refine ⟨W, Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hαU, hαpos⟩)), ?_⟩
    intro f hf
    have hfV : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
    have hH_le : H ≤ f H := hfV H hHV
    have hH_lt_fHu : ∀ u ∈ U, 0 < u → H < f (H + u) := by
      intro u hu hu0
      have hlt : H < H + u := lt_add_of_pos_right H hu0
      have hmem : H + u ∈ W :=
        Finset.mem_union_right V (Finset.mem_image_of_mem (H + ·) (Finset.mem_filter.mpr ⟨hu, hu0⟩))
      exact hH_le.trans_lt (hf.1 H (Finset.mem_union_left _ hHV) (H + u) hmem hlt)
    let g : O → O := fun u => if 0 < u then f (H + u) - H else 0
    have hg_eq : ∀ u ∈ U, 0 < u → H + g u = f (H + u) := by
      intro u hu hu0
      simp only [g, if_pos hu0]
      exact Ordinal.add_sub_cancel_of_le (hH_lt_fHu u hu hu0).le
    have hg_pos : ∀ u ∈ U, 0 < u → 0 < g u := by
      intro u hu hu0
      have hlt : H + 0 < H + g u := by simpa [hg_eq u hu hu0] using hH_lt_fHu u hu hu0
      exact (add_lt_add_iff_left H).mp hlt
    have hg_cov : IsCoveringN rows n U g := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        have hy0 : 0 < y := (zero_le_O x).trans_lt hxy
        by_cases hx0 : 0 < x
        · have hHx : H + x ∈ W :=
            Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx0⟩))
          have hHy : H + y ∈ W :=
            Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, hy0⟩))
          have hflt : f (H + x) < f (H + y) :=
            hf.1 (H + x) hHx (H + y) hHy ((add_lt_add_iff_left H).mpr hxy)
          rw [← hg_eq x hx hx0, ← hg_eq y hy hy0] at hflt
          exact (add_lt_add_iff_left H).mp hflt
        · simp only [g, if_neg hx0]
          simpa [g, if_pos hy0] using hg_pos y hy hy0
      · intro x hx y hy k hk1 hkn hr
        have hxy : x ≤ y := rows_le_of_presents hR hkn hr
        rcases hxy.lt_or_eq with hlt | rfl
        · have hy0 : 0 < y := (zero_le_O x).trans_lt hlt
          have hx0 : 0 < x := by
            by_contra hx0
            have hx_eq : x = 0 := le_antisymm (le_of_not_gt hx0) (zero_le_O x)
            subst hx_eq
            exact hardWall_not_rows_local hR hn h0W hk1 hkn le_rfl hy0 hr
          have hHx : H + x ∈ W :=
            Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx0⟩))
          have hHy : H + y ∈ W :=
            Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, hy0⟩))
          have hHr : rows k (H + x) (H + y) :=
            (shift_iff_N hR hn hHW y x hlt.le k hk1 hkn).mpr hr
          have hfr : rows k (f (H + x)) (f (H + y)) := hf.2 (H + x) hHx (H + y) hHy k hk1 hkn hHr
          rw [← hg_eq x hx hx0, ← hg_eq y hy hy0] at hfr
          have hg_le : g x ≤ g y :=
            (add_le_add_iff_left H).mp (rows_le_of_presents hR hkn hfr)
          exact (shift_iff_N hR hn hHW (g y) (g x) hg_le k hk1 hkn).mp hfr
        · exact rows_refl_local hR hk1 hkn (g x)
    have hg_ge : ∀ u ∈ U, u ≤ g u := hU g hg_cov
    intro x hx
    rcases Finset.mem_union.mp hx with hxV | hxImg
    · exact hfV x hxV
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxImg
      obtain ⟨huU, hu0⟩ := Finset.mem_filter.mp hu
      rw [← hg_eq u huU hu0]
      exact (add_le_add_iff_left H).mpr (hg_ge u huU)

/-- **Unconditional hard-wall subtraction (`hardWall_sub_mem_isoCoreN`):**
For *any* hard wall `H` (not assumed to lie in `IsoCoreN`) and any `α : O`,
if `H + α ∈ IsoCoreN rows n`, then `α ∈ IsoCoreN rows n`. -/
theorem hardWall_sub_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H α : O} (hHW : HardWall rows H) (hmem : H + α ∈ IsoCoreN rows n) :
    α ∈ IsoCoreN rows n := by
  rcases eq_or_lt_of_le (zero_le_O α) with h0 | hαpos
  · rw [← h0]; exact zero_mem_isoCoreN
  · obtain ⟨W, hHαW, hW⟩ := hmem
    let Wgt : Finset O := W.filter (H < ·)
    let U : Finset O := insert 0 (Wgt.image (· - H))
    have hα_mem_U : α ∈ U := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨H + α, Finset.mem_filter.mpr ⟨hHαW, lt_add_of_pos_right H hαpos⟩, ?_⟩
      exact Ordinal.add_sub_cancel H α
    refine ⟨U, hα_mem_U, ?_⟩
    intro g hg
    have h0U : (0 : O) ∈ U := Finset.mem_insert_self 0 _
    have hg_pos : ∀ w ∈ W, H < w → 0 < g (w - H) := by
      intro w hw hHw
      have hw_sub_pos : 0 < w - H := by
        have hlt : H + 0 < H + (w - H) := by simpa [Ordinal.add_sub_cancel_of_le hHw.le] using hHw
        exact (add_lt_add_iff_left H).mp hlt
      have hw_mem_U : w - H ∈ U :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw, hHw⟩))
      exact (zero_le_O (g 0)).trans_lt (hg.1 0 h0U (w - H) hw_mem_U hw_sub_pos)
    let f : O → O := fun w => if H < w then H + g (w - H) else w
    have hf_cov : IsCoveringN rows n W f := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        by_cases hxH : H < x
        · have hyH : H < y := hxH.trans hxy
          simp only [f, if_pos hxH, if_pos hyH]
          have hsub_lt : x - H < y - H := by
            have : H + (x - H) < H + (y - H) := by
              rwa [Ordinal.add_sub_cancel_of_le hxH.le, Ordinal.add_sub_cancel_of_le hyH.le]
            exact (add_lt_add_iff_left H).mp this
          have hxU : x - H ∈ U :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hxH⟩))
          have hyU : y - H ∈ U :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, hyH⟩))
          exact (add_lt_add_iff_left H).mpr (hg.1 (x - H) hxU (y - H) hyU hsub_lt)
        · by_cases hyH : H < y
          · simp only [f, if_neg hxH, if_pos hyH]
            exact (le_of_not_gt hxH).trans_lt (lt_add_of_pos_right H (hg_pos y hy hyH))
          · simp only [f, if_neg hxH, if_neg hyH]
            exact hxy
      · intro x hx y hy k hk1 hkn hr
        by_cases hxH : H < x
        · have hxy : x ≤ y := rows_le_of_presents hR hkn hr
          have hyH : H < y := hxH.trans_le hxy
          simp only [f, if_pos hxH, if_pos hyH]
          have hsub_le : x - H ≤ y - H := by
            have : H + (x - H) ≤ H + (y - H) := by
              rwa [Ordinal.add_sub_cancel_of_le hxH.le, Ordinal.add_sub_cancel_of_le hyH.le]
            exact (add_le_add_iff_left H).mp this
          have hr_sub : rows k (x - H) (y - H) := by
            have hr' : rows k (H + (x - H)) (H + (y - H)) := by
              rwa [Ordinal.add_sub_cancel_of_le hxH.le, Ordinal.add_sub_cancel_of_le hyH.le]
            exact (shift_iff_N hR hn hHW (y - H) (x - H) hsub_le k hk1 hkn).mp hr'
          have hxU : x - H ∈ U :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hxH⟩))
          have hyU : y - H ∈ U :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, hyH⟩))
          have hgr : rows k (g (x - H)) (g (y - H)) := hg.2 (x - H) hxU (y - H) hyU k hk1 hkn hr_sub
          have hg_le : g (x - H) ≤ g (y - H) := rows_le_of_presents hR hkn hgr
          exact (shift_iff_N hR hn hHW (g (y - H)) (g (x - H)) hg_le k hk1 hkn).mpr hgr
        · by_cases hyH : H < y
          · exact absurd hr (hardWall_not_rows_local hR hn hHW hk1 hkn (le_of_not_gt hxH) hyH)
          · simp only [f, if_neg hxH, if_neg hyH]
            exact hr
    have hf_ge : ∀ w ∈ W, w ≤ f w := hW f hf_cov
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huImg
    · exact zero_le_O (g 0)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp huImg
      obtain ⟨hwW, hHw⟩ := Finset.mem_filter.mp hw
      have hle := hf_ge w hwW
      simp only [f, if_pos hHw] at hle
      have hle' : H + (w - H) ≤ H + g (w - H) := by
        rwa [Ordinal.add_sub_cancel_of_le hHw.le]
      exact (add_le_add_iff_left H).mp hle'

/-- **Exact hard-wall shift invariance of `IsoCoreN`:**
If `HardWall rows H` and `H ∈ IsoCoreN rows n`, then `H + α ∈ IsoCoreN rows n ↔ α ∈ IsoCoreN rows n`. -/
theorem hardWall_add_mem_isoCoreN_iff
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H α : O} (hHW : HardWall rows H) (hH_mem : H ∈ IsoCoreN rows n) :
    H + α ∈ IsoCoreN rows n ↔ α ∈ IsoCoreN rows n :=
  ⟨hardWall_sub_mem_isoCoreN hR hn hHW, hardWall_add_mem_isoCoreN hR hn hHW hH_mem⟩

end ClosureLaws

/-! ### 2. General Limit-Jump Isominimality -/

section LimitJump

variable {rows : Rows} {n : ℕ}

/-- **General Limit-Jump Isominimality (`isominimalN_mul_omega_succ_jump`):**
If `U` is a nonempty positive `n`-isominimal finite set with `B := U.max' hUne` and
`rows 1 (B * ω) (B * ω + B + 1)` holds, then
`W := insert (B * ω) (insert (B * ω + B + 1) (U.image (B * ω + ·)))` is `n`-isominimal. -/
theorem isominimalN_mul_omega_succ_jump
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {U : Finset O} (hUne : U.Nonempty) (hU : IsominimalN rows n U)
    (hUpos : ∀ u ∈ U, 0 < u)
    (hreach : rows 1 (U.max' hUne * ω) (U.max' hUne * ω + U.max' hUne + 1)) :
    IsominimalN rows n
      (insert (U.max' hUne * ω)
        (insert (U.max' hUne * ω + U.max' hUne + 1) (U.image (U.max' hUne * ω + ·)))) := by
  set B : O := U.max' hUne
  have hBU : B ∈ U := Finset.max'_mem U hUne
  have hBpos : 0 < B := hUpos B hBU
  have hBP : B ∈ PosMinSet rows n := isominimalN_max_mem_posMinSet hUne hU
  have hBW : HardWall rows B :=
    signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hBP)
  set W : Finset O := insert (B * ω) (insert (B * ω + B + 1) (U.image (B * ω + ·)))
  have hBω_mem : B * ω ∈ W := Finset.mem_insert_self _ _
  have hTop_mem : B * ω + B + 1 ∈ W :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hImg_mem : ∀ u ∈ U, B * ω + u ∈ W := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))
  intro f hf
  -- Step 1: `B * k ≤ f (B * ω)` for every `k : ℕ`, hence `B * ω ≤ f (B * ω)`.
  have hstep : ∀ k : ℕ, B * (k : O) ≤ f (B * ω) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      by_contra hlt
      push Not at hlt
      have hBkW : HardWall rows (B * (k : O)) := hardWall_mul_nat hR hn hBW k
      have hBk1W : HardWall rows (B * ((k + 1 : ℕ) : O)) := hardWall_mul_nat hR hn hBW (k + 1)
      have hf_reach : rows 1 (f (B * ω)) (f (B * ω + B + 1)) :=
        hf.2 (B * ω) hBω_mem (B * ω + B + 1) hTop_mem 1 le_rfl hn hreach
      have hfTop_le : f (B * ω + B + 1) ≤ B * ((k + 1 : ℕ) : O) := by
        by_contra hgt
        push Not at hgt
        exact hardWall_not_rows_local hR hn hBk1W le_rfl hn hlt.le hgt hf_reach
      have hBk_lt_fu : ∀ u ∈ U, B * (k : O) < f (B * ω + u) := fun u hu =>
        ih.trans_lt (hf.1 (B * ω) hBω_mem (B * ω + u) (hImg_mem u hu)
          (lt_add_of_pos_right (B * ω) (hUpos u hu)))
      let g : O → O := fun u => f (B * ω + u) - B * (k : O)
      have hg_eq : ∀ u ∈ U, B * (k : O) + g u = f (B * ω + u) := fun u hu =>
        Ordinal.add_sub_cancel_of_le (hBk_lt_fu u hu).le
      have hg_cov : IsCoveringN rows n U g := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          have hflt : f (B * ω + x) < f (B * ω + y) :=
            hf.1 (B * ω + x) (hImg_mem x hx) (B * ω + y) (hImg_mem y hy)
              ((add_lt_add_iff_left (B * ω)).mpr hxy)
          rw [← hg_eq x hx, ← hg_eq y hy] at hflt
          exact (add_lt_add_iff_left (B * (k : O))).mp hflt
        · intro x hx y hy r hr1 hrn hrx
          have hxy : x ≤ y := rows_le_of_presents hR hrn hrx
          have hBω_min1 : Min1 (rows 1) (B * ω) := min1_mul_omega_N hR hn hBW hBpos
          have hshift : rows r (B * ω + x) (B * ω + y) :=
            (min1_shift_iff_N hR hn hBω_min1 y x (hUpos x hx) hxy r hr1 hrn).mpr hrx
          have hfr : rows r (f (B * ω + x)) (f (B * ω + y)) :=
            hf.2 (B * ω + x) (hImg_mem x hx) (B * ω + y) (hImg_mem y hy) r hr1 hrn hshift
          rw [← hg_eq x hx, ← hg_eq y hy] at hfr
          have hg_le : g x ≤ g y :=
            (add_le_add_iff_left (B * (k : O))).mp (rows_le_of_presents hR hrn hfr)
          exact (shift_iff_N hR hn hBkW (g y) (g x) hg_le r hr1 hrn).mp hfr
      have hB_le_gB : B ≤ g B := hU g hg_cov B hBU
      have h1 : B * ((k + 1 : ℕ) : O) ≤ f (B * ω + B) := by
        calc B * ((k + 1 : ℕ) : O) = B * (k : O) + B := by
              rw [Nat.cast_succ, mul_add, mul_one]
          _ ≤ B * (k : O) + g B := (add_le_add_iff_left _).mpr hB_le_gB
          _ = f (B * ω + B) := hg_eq B hBU
      have h2 : f (B * ω + B) < f (B * ω + B + 1) :=
        hf.1 (B * ω + B) (hImg_mem B hBU) (B * ω + B + 1) hTop_mem (Order.lt_succ _)
      exact (h1.trans_lt h2).not_ge hfTop_le
  have hBω_le : B * ω ≤ f (B * ω) := by
    have hmul : B * ω = ⨆ k : ℕ, B * (k : O) := by
      have hnorm := Ordinal.isNormal_mul_right hBpos
      rw [← Ordinal.iSup_natCast]
      exact hnorm.map_iSup ⟨ω, by rintro _ ⟨k, rfl⟩; exact (Ordinal.natCast_lt_omega0 k).le⟩
    rw [hmul]
    exact ciSup_le fun k => by rw [← hmul]; exact hstep k
  -- Step 2: `B * ω + u ≤ f (B * ω + u)` for every `u ∈ U` via `min1_shift_iff_N` at `B * ω`.
  have hBω_min1 : Min1 (rows 1) (B * ω) := min1_mul_omega_N hR hn hBW hBpos
  have hBω_lt_fu : ∀ u ∈ U, B * ω < f (B * ω + u) := fun u hu =>
    hBω_le.trans_lt (hf.1 (B * ω) hBω_mem (B * ω + u) (hImg_mem u hu)
      (lt_add_of_pos_right (B * ω) (hUpos u hu)))
  let g : O → O := fun u => f (B * ω + u) - B * ω
  have hg_eq : ∀ u ∈ U, B * ω + g u = f (B * ω + u) := fun u hu =>
    Ordinal.add_sub_cancel_of_le (hBω_lt_fu u hu).le
  have hg_pos : ∀ u ∈ U, 0 < g u := by
    intro u hu
    have hlt : B * ω + 0 < B * ω + g u := by simpa [hg_eq u hu] using hBω_lt_fu u hu
    exact (add_lt_add_iff_left (B * ω)).mp hlt
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hflt : f (B * ω + x) < f (B * ω + y) :=
        hf.1 (B * ω + x) (hImg_mem x hx) (B * ω + y) (hImg_mem y hy)
          ((add_lt_add_iff_left (B * ω)).mpr hxy)
      rw [← hg_eq x hx, ← hg_eq y hy] at hflt
      exact (add_lt_add_iff_left (B * ω)).mp hflt
    · intro x hx y hy r hr1 hrn hrx
      have hxy : x ≤ y := rows_le_of_presents hR hrn hrx
      have hshift : rows r (B * ω + x) (B * ω + y) :=
        (min1_shift_iff_N hR hn hBω_min1 y x (hUpos x hx) hxy r hr1 hrn).mpr hrx
      have hfr : rows r (f (B * ω + x)) (f (B * ω + y)) :=
        hf.2 (B * ω + x) (hImg_mem x hx) (B * ω + y) (hImg_mem y hy) r hr1 hrn hshift
      rw [← hg_eq x hx, ← hg_eq y hy] at hfr
      have hg_le : g x ≤ g y :=
        (add_le_add_iff_left (B * ω)).mp (rows_le_of_presents hR hrn hfr)
      exact (min1_shift_iff_N hR hn hBω_min1 (g y) (g x) (hg_pos x hx) hg_le r hr1 hrn).mp hfr
  have hg_ge : ∀ u ∈ U, u ≤ g u := hU g hg_cov
  have hImg_le : ∀ u ∈ U, B * ω + u ≤ f (B * ω + u) := fun u hu => by
    rw [← hg_eq u hu]
    exact (add_le_add_iff_left (B * ω)).mpr (hg_ge u hu)
  -- Step 3: `B * ω + B + 1 ≤ f (B * ω + B + 1)` immediately from `B * ω + B < f (B * ω + B + 1)`.
  have hTop_le : B * ω + B + 1 ≤ f (B * ω + B + 1) := by
    have hlt : B * ω + B < f (B * ω + B + 1) :=
      (hImg_le B hBU).trans_lt
        (hf.1 (B * ω + B) (hImg_mem B hBU) (B * ω + B + 1) hTop_mem (Order.lt_succ _))
    exact Order.succ_le_of_lt hlt
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx1
  · exact hBω_le
  · rcases Finset.mem_insert.mp hx1 with rfl | hxImg
    · exact hTop_le
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxImg
      exact hImg_le u hu

/-- Corollaries of `isominimalN_mul_omega_succ_jump`: `B * ω`, `B * ω + B + 1`, and all
`B * ω + α` (`α ∈ IsoCoreN rows n`) lie in `IsoCoreN rows n`. -/
theorem mul_omega_mem_isoCoreN_of_jump
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {U : Finset O} (hUne : U.Nonempty) (hU : IsominimalN rows n U)
    (hUpos : ∀ u ∈ U, 0 < u)
    (hreach : rows 1 (U.max' hUne * ω) (U.max' hUne * ω + U.max' hUne + 1)) :
    U.max' hUne * ω ∈ IsoCoreN rows n ∧
    U.max' hUne * ω + U.max' hUne + 1 ∈ IsoCoreN rows n ∧
    ∀ α ∈ IsoCoreN rows n, U.max' hUne * ω + α ∈ IsoCoreN rows n := by
  have hW := isominimalN_mul_omega_succ_jump hR hn hUne hU hUpos hreach
  have hBω_mem : U.max' hUne * ω ∈ IsoCoreN rows n :=
    ⟨_, Finset.mem_insert_self _ _, hW⟩
  have hTop_mem : U.max' hUne * ω + U.max' hUne + 1 ∈ IsoCoreN rows n :=
    ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hW⟩
  have hBpos : 0 < U.max' hUne := hUpos _ (Finset.max'_mem U hUne)
  have hBW : HardWall rows (U.max' hUne) :=
    signedMinSet_subset_hardWall hR hn
      (posMinSet_subset_signedMinSet rows n (isominimalN_max_mem_posMinSet hUne hU))
  have hBω_min1 : Min1 (rows 1) (U.max' hUne * ω) := min1_mul_omega_N hR hn hBW hBpos
  exact ⟨hBω_mem, hTop_mem, fun α hα => min1_add_mem_isoCoreN hR hn hBω_min1 hBω_mem hα⟩

end LimitJump

/-! ### 3. Least-Gap Characterization and Structural Dichotomy -/

section LeastGap

variable (rows : Rows) (n : ℕ)

/-- The least ordinal outside `IsoCoreN rows n`. -/
noncomputable def leastOutsideIsoCore : O :=
  sInf { α : O | α ∉ IsoCoreN rows n }

/-- The supremum of all hard walls strictly below `leastOutsideIsoCore rows n`. -/
noncomputable def leastOutsideWallSup : O :=
  sSup { H : O | H < leastOutsideIsoCore rows n ∧ HardWall rows H }

variable {rows n}

private lemma outsideIsoCore_nonempty (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    { α : O | α ∉ IsoCoreN rows n }.Nonempty := by
  refine ⟨coreBoundN n, fun hmem => ?_⟩
  exact (lt_irrefl (coreBoundN n)) (isoCoreN_subset_Iio_coreBoundN hR hn hmem)

theorem leastOutsideIsoCore_not_mem (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    leastOutsideIsoCore rows n ∉ IsoCoreN rows n :=
  csInf_mem (outsideIsoCore_nonempty hR hn)

theorem leastOutsideIsoCore_le_coreBoundN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    leastOutsideIsoCore rows n ≤ coreBoundN n :=
  csInf_le (OrderBot.bddBelow _) (fun hmem =>
    (lt_irrefl (coreBoundN n)) (isoCoreN_subset_Iio_coreBoundN hR hn hmem))

theorem Iio_leastOutsideIsoCore_subset :
    Set.Iio (leastOutsideIsoCore rows n) ⊆ IsoCoreN rows n := by
  intro α hα
  by_contra hnot
  have hmem : α ∈ { x : O | x ∉ IsoCoreN rows n } := hnot
  exact (not_le_of_gt hα) (csInf_le (OrderBot.bddBelow _) hmem)

theorem leastOutsideIsoCore_pos (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    0 < leastOutsideIsoCore rows n := by
  by_contra hle
  have h0 : leastOutsideIsoCore rows n = 0 := le_antisymm (le_of_not_gt hle) (zero_le_O _)
  exact leastOutsideIsoCore_not_mem hR hn (h0 ▸ zero_mem_isoCoreN)

theorem leastOutsideIsoCore_isSuccLimit (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    Order.IsSuccLimit (leastOutsideIsoCore rows n) := by
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_iff.mpr ⟨0, leastOutsideIsoCore_pos hR hn⟩, fun β hβ => ?_⟩
  have hβ_mem : β ∈ IsoCoreN rows n := Iio_leastOutsideIsoCore_subset hβ.lt
  have hsucc_mem : β + 1 ∈ IsoCoreN rows n := succ_mem_isoCoreN hβ_mem
  have hle : β + 1 ≤ leastOutsideIsoCore rows n := Order.succ_le_of_lt hβ.lt
  rcases hle.lt_or_eq with hlt | heq
  · exact hβ.2 (Order.lt_succ β) hlt
  · exact leastOutsideIsoCore_not_mem hR hn (heq ▸ hsucc_mem)

theorem min1_add_lt_leastOutsideIsoCore
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {κ γ : O} (hκ : Min1 (rows 1) κ)
    (hκ_lt : κ < leastOutsideIsoCore rows n)
    (hγ_lt : γ < leastOutsideIsoCore rows n) :
    κ + γ < leastOutsideIsoCore rows n := by
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
    have hκ_mem : κ ∈ IsoCoreN rows n := Iio_leastOutsideIsoCore_subset hκ_lt
    have hγ_mem : γ ∈ IsoCoreN rows n := Iio_leastOutsideIsoCore_subset hγ_lt
    have hsum_mem : κ + γ ∈ IsoCoreN rows n := min1_add_mem_isoCoreN hR hn hκ hκ_mem hγ_mem
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with heq | hlt
    · exact leastOutsideIsoCore_not_mem hR hn (heq ▸ hsum_mem)
    · -- Since `κ < α₀ < κ + γ`, write `α₀ = κ + δ` with `δ < γ < α₀`, contradicting `ih`.
      have hδ_lt : leastOutsideIsoCore rows n - κ < γ := by
        have : κ + (leastOutsideIsoCore rows n - κ) < κ + γ := by
          rwa [Ordinal.add_sub_cancel_of_le hκ_lt.le]
        exact (add_lt_add_iff_left κ).mp this
      have hih := ih (leastOutsideIsoCore rows n - κ) hδ_lt (hδ_lt.trans hγ_lt)
      rw [Ordinal.add_sub_cancel_of_le hκ_lt.le] at hih
      exact lt_irrefl _ hih

theorem hardWall_add_lt_leastOutsideIsoCore
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H γ : O} (hHW : HardWall rows H)
    (hH_lt : H < leastOutsideIsoCore rows n)
    (hγ_lt : γ < leastOutsideIsoCore rows n) :
    H + γ < leastOutsideIsoCore rows n := by
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
    have hH_mem : H ∈ IsoCoreN rows n := Iio_leastOutsideIsoCore_subset hH_lt
    have hγ_mem : γ ∈ IsoCoreN rows n := Iio_leastOutsideIsoCore_subset hγ_lt
    have hsum_mem : H + γ ∈ IsoCoreN rows n := hardWall_add_mem_isoCoreN hR hn hHW hH_mem hγ_mem
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with heq | hlt
    · exact leastOutsideIsoCore_not_mem hR hn (heq ▸ hsum_mem)
    · have hδ_lt : leastOutsideIsoCore rows n - H < γ := by
        have : H + (leastOutsideIsoCore rows n - H) < H + γ := by
          rwa [Ordinal.add_sub_cancel_of_le hH_lt.le]
        exact (add_lt_add_iff_left H).mp this
      have hih := ih (leastOutsideIsoCore rows n - H) hδ_lt (hδ_lt.trans hγ_lt)
      rw [Ordinal.add_sub_cancel_of_le hH_lt.le] at hih
      exact lt_irrefl _ hih

theorem hardWall_lt_leastOutsideIsoCore_mem_posMinSet
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hH_lt : H < leastOutsideIsoCore rows n) (hHW : HardWall rows H) :
    H ∈ PosMinSet rows n :=
  hardWall_mem_posMinSet_of_mem_isoCoreN hR hn hHW (Iio_leastOutsideIsoCore_subset hH_lt)

theorem leastOutsideIsoCore_eq_coreBoundN_iff
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    leastOutsideIsoCore rows n = coreBoundN n ↔
      IsoCoreN rows n = Set.Iio (coreBoundN n) := by
  constructor
  · intro heq
    apply Set.Subset.antisymm (isoCoreN_subset_Iio_coreBoundN hR hn)
    rw [← heq]
    exact Iio_leastOutsideIsoCore_subset
  · intro heq
    apply le_antisymm (leastOutsideIsoCore_le_coreBoundN hR hn)
    by_contra hlt
    push Not at hlt
    have hmem : leastOutsideIsoCore rows n ∈ IsoCoreN rows n := by
      rw [heq]; exact hlt
    exact leastOutsideIsoCore_not_mem hR hn hmem

/-- `leastOutsideWallSup rows n` is always a strict limit of hard walls and `≤ leastOutsideIsoCore`. -/
theorem leastOutsideWallSup_isLimitOfHardWalls
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    leastOutsideWallSup rows n ≤ leastOutsideIsoCore rows n ∧
    IsLimitOfHardWalls rows (leastOutsideWallSup rows n) := by
  set α₀ := leastOutsideIsoCore rows n
  set S : Set O := { H : O | H < α₀ ∧ HardWall rows H }
  set δ := leastOutsideWallSup rows n
  have hα₀_lim := leastOutsideIsoCore_isSuccLimit hR hn
  have h0W : HardWall rows 0 := hardWall_zero hR hn
  have h1W : HardWall rows 1 := hardWall_one hR hn
  have h0S : (0 : O) ∈ S := ⟨leastOutsideIsoCore_pos hR hn, h0W⟩
  have h1_lt : (1 : O) < α₀ := by
    have := hα₀_lim.succ_lt (leastOutsideIsoCore_pos hR hn)
    simpa [Order.succ_eq_add_one] using this
  have h1S : (1 : O) ∈ S := ⟨h1_lt, h1W⟩
  have hS_bdd : BddAbove S := ⟨α₀, fun _ h => h.1.le⟩
  have hδ_le : δ ≤ α₀ := csSup_le ⟨0, h0S⟩ (fun _ h => h.1.le)
  have hδ_pos : 0 < δ := (zero_lt_one : (0 : O) < 1).trans_le (le_csSup hS_bdd h1S)
  have hδ_not_HW : ¬ HardWall rows δ := by
    intro hδW
    rcases hδ_le.lt_or_eq with hδ_lt | hδ_eq
    · have hsucc_lt : δ + 1 < α₀ := by
        simpa [Order.succ_eq_add_one] using hα₀_lim.succ_lt hδ_lt
      have hsucc_W : HardWall rows (δ + 1) := hardWall_add hR hn hδW h1W
      have hle : δ + 1 ≤ δ := le_csSup hS_bdd ⟨hsucc_lt, hsucc_W⟩
      exact (Order.lt_succ δ).not_ge hle
    · have hlim : IsLimitOfHardWalls rows α₀ := by
        refine ⟨leastOutsideIsoCore_pos hR hn, fun β hβ => ?_⟩
        rw [← hδ_eq] at hβ
        obtain ⟨H, hHS, hβH⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hβ
        exact ⟨H, hβH, hHS.1, hHS.2⟩
      exact not_hardWall_of_isLimitOfHardWalls hR hn hlim (hδ_eq ▸ hδW)
  refine ⟨hδ_le, hδ_pos, fun β hβ => ?_⟩
  obtain ⟨H, hHS, hβH⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hβ
  have hH_le : H ≤ δ := le_csSup hS_bdd hHS
  have hH_lt : H < δ := lt_of_le_of_ne hH_le (fun heq => hδ_not_HW (heq ▸ hHS.2))
  exact ⟨H, hβH, hH_lt, hHS.2⟩

/-- **Exact Structural Dichotomy at `α₀ := leastOutsideIsoCore rows n` (`leastOutsideIsoCore_dichotomy`):**
Let `δ := leastOutsideWallSup rows n`. Then either:
- **Case 1 (`δ = α₀`):** `α₀` is a limit of hard walls, `Min1 (rows 1) α₀`,
  `Ordinal.IsPrincipal (· + ·) α₀`, `rows 1 α₀ (α₀ + 1)`, and no `β ∈ IsoCoreN rows n` satisfies
  `rows 1 α₀ β`; OR
- **Case 2 (`δ < α₀`):** `IsLimitOfHardWalls rows δ`, `rows 1 δ y` holds for all `y ∈ [δ, α₀]`,
  every `n`-isominimal witness `U` containing any `y ∈ [δ, α₀)` satisfies `α₀ < U.max' hUne`,
  and `IsoCoreN rows n` is NOT downward closed. -/
theorem leastOutsideIsoCore_dichotomy
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    (leastOutsideWallSup rows n = leastOutsideIsoCore rows n ∧
      IsLimitOfHardWalls rows (leastOutsideIsoCore rows n) ∧
      Min1 (rows 1) (leastOutsideIsoCore rows n) ∧
      Ordinal.IsPrincipal (· + ·) (leastOutsideIsoCore rows n) ∧
      rows 1 (leastOutsideIsoCore rows n) (leastOutsideIsoCore rows n + 1) ∧
      ∀ β ∈ IsoCoreN rows n, ¬ rows 1 (leastOutsideIsoCore rows n) β) ∨
    (leastOutsideWallSup rows n < leastOutsideIsoCore rows n ∧
      IsLimitOfHardWalls rows (leastOutsideWallSup rows n) ∧
      (∀ y, leastOutsideWallSup rows n ≤ y → y ≤ leastOutsideIsoCore rows n →
        rows 1 (leastOutsideWallSup rows n) y) ∧
      (∀ U : Finset O, (hUne : U.Nonempty) → IsominimalN rows n U →
        (∃ y ∈ U, leastOutsideWallSup rows n ≤ y ∧ y < leastOutsideIsoCore rows n) →
        leastOutsideIsoCore rows n < U.max' hUne) ∧
      ∃ β ∈ IsoCoreN rows n, leastOutsideIsoCore rows n < β) := by
  set α₀ := leastOutsideIsoCore rows n
  set δ := leastOutsideWallSup rows n
  have ⟨hδ_le, hδ_lim⟩ := leastOutsideWallSup_isLimitOfHardWalls hR hn
  rcases hδ_le.eq_or_lt with hEq | hLt
  · left
    have hα₀_lim : IsLimitOfHardWalls rows α₀ := by rwa [hEq] at hδ_lim
    have hα₀_min1 : Min1 (rows 1) α₀ := by
      intro u hu hr
      obtain ⟨W, huW, hWlt, hWW⟩ := hα₀_lim.2 u hu
      exact hardWall_not_rows_local hR hn hWW le_rfl hn huW.le hWlt hr
    have hα₀_princ : Ordinal.IsPrincipal (· + ·) α₀ := by
      intro β γ hβ hγ
      obtain ⟨H, hβH, hHlt, hHW⟩ := hα₀_lim.2 β hβ
      have hHγ : H + γ < α₀ := hardWall_add_lt_leastOutsideIsoCore hR hn hHW hHlt hγ
      exact (add_le_add hβH.le le_rfl).trans_lt hHγ
    have hα₀_succ : rows 1 α₀ (α₀ + 1) := rowOne_isLimitOfHardWalls_succ hR hn hα₀_lim
    have hno_reach : ∀ β ∈ IsoCoreN rows n, ¬ rows 1 α₀ β := fun β hβ hr =>
      leastOutsideIsoCore_not_mem hR hn (min1_reaches_mem_isoCoreN hR hn hβ hα₀_min1 hr)
    exact ⟨hEq, hα₀_lim, hα₀_min1, hα₀_princ, hα₀_succ, hno_reach⟩
  · right
    have hS_bdd : BddAbove { H : O | H < α₀ ∧ HardWall rows H } := ⟨α₀, fun _ h => h.1.le⟩
    have hno_HW : ∀ H, δ ≤ H → H < α₀ → ¬ HardWall rows H := by
      intro H hδH hHα hHW
      have hH_le : H ≤ δ := le_csSup hS_bdd ⟨hHα, hHW⟩
      have hEq : H = δ := le_antisymm hH_le hδH
      rw [hEq] at hHW
      exact not_hardWall_of_isLimitOfHardWalls hR hn hδ_lim hHW
    have hreach_all : ∀ y, δ ≤ y → y ≤ α₀ → rows 1 δ y := by
      intro y hδy hyα
      have hcof : ∀ β < δ, ∃ W ∈ SignedMinSet rows n, β < W ∧ W < δ := by
        intro β hβ
        obtain ⟨W, hβW, hWlt, hWW⟩ := hδ_lim.2 β hβ
        exact ⟨W, hardWall_subset_signedMinSet hR hn hWW, hβW, hWlt⟩
      have hno : ∀ W ∈ SignedMinSet rows n, W < y → W < δ := by
        intro W hWS hWy
        by_contra hge
        push Not at hge
        have hWW : HardWall rows W := signedMinSet_subset_hardWall hR hn hWS
        exact hno_HW W hge (hWy.trans_le hyα) hWW
      exact reflect_of_cofinal_signedMin hR hn hδ_lim.1 hδy hcof hno
    have hmax_gt : ∀ U : Finset O, (hUne : U.Nonempty) → IsominimalN rows n U →
        (∃ y ∈ U, δ ≤ y ∧ y < α₀) → α₀ < U.max' hUne := by
      intro U hUne hU ⟨y, hyU, hδy, _⟩
      have hmax_P : U.max' hUne ∈ PosMinSet rows n := isominimalN_max_mem_posMinSet hUne hU
      have hmax_W : HardWall rows (U.max' hUne) :=
        signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hmax_P)
      have hδ_le_max : δ ≤ U.max' hUne := hδy.trans (Finset.le_max' U y hyU)
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with hlt | heq
      · exact hno_HW (U.max' hUne) hδ_le_max hlt hmax_W
      · have hα_mem_U : α₀ ∈ U := by rw [← heq]; exact Finset.max'_mem U hUne
        exact leastOutsideIsoCore_not_mem hR hn ⟨U, hα_mem_U, hU⟩
    have hδ_mem : δ ∈ IsoCoreN rows n := Iio_leastOutsideIsoCore_subset hLt
    obtain ⟨U, hδU, hU⟩ := hδ_mem
    have hUne : U.Nonempty := ⟨δ, hδU⟩
    have hex_above : ∃ β ∈ IsoCoreN rows n, α₀ < β :=
      ⟨U.max' hUne, ⟨U, Finset.max'_mem U hUne, hU⟩,
        hmax_gt U hUne hU ⟨δ, hδU, le_rfl, hLt⟩⟩
    exact ⟨hLt, hδ_lim, hreach_all, hmax_gt, hex_above⟩

/-- If `IsoCoreN rows n` is downward closed, then `IsoCoreN rows n = Set.Iio α₀` and Case 1 of
`leastOutsideIsoCore_dichotomy` holds. -/
theorem downwardClosed_leastOutsideIsoCore_limit
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    (hdown : ∀ α β, α < β → β ∈ IsoCoreN rows n → α ∈ IsoCoreN rows n) :
    IsoCoreN rows n = Set.Iio (leastOutsideIsoCore rows n) ∧
    IsLimitOfHardWalls rows (leastOutsideIsoCore rows n) ∧
    Ordinal.IsPrincipal (· + ·) (leastOutsideIsoCore rows n) ∧
    rows 1 (leastOutsideIsoCore rows n) (leastOutsideIsoCore rows n + 1) := by
  have heq : IsoCoreN rows n = Set.Iio (leastOutsideIsoCore rows n) := by
    apply Set.Subset.antisymm _ Iio_leastOutsideIsoCore_subset
    intro β hβ
    show β < leastOutsideIsoCore rows n
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with rfl | hlt
    · exact leastOutsideIsoCore_not_mem hR hn hβ
    · exact leastOutsideIsoCore_not_mem hR hn (hdown _ _ hlt hβ)
  rcases leastOutsideIsoCore_dichotomy hR hn with
    ⟨_, hlim, _, hprinc, hsucc, _⟩ | ⟨_, _, _, _, ⟨β, hβ, hgt⟩⟩
  · exact ⟨heq, hlim, hprinc, hsucc⟩
  · have hβ_lt : β < leastOutsideIsoCore rows n := by
      have : β ∈ Set.Iio (leastOutsideIsoCore rows n) := heq ▸ hβ
      exact this
    exact absurd hβ_lt hgt.not_gt

end LeastGap

/-! ### 4. Pointwise-Least Realizations ↔ Cofinality of `IsoCoreN` -/

section PointwiseLeast

variable (rows : Rows) (n : ℕ)

/-- A tuple `u : Fin (m + 1) → O` is a pointwise-least realization of a positive `R_n`-demand `D`
if it satisfies `D` and lies pointwise `≤` every tuple satisfying `D`. -/
def IsPointwiseLeastPos {m : ℕ} (D : PosDemand n m) (u : Fin (m + 1) → O) : Prop :=
  SatPos rows n m D u ∧ ∀ v : Fin (m + 1) → O, SatPos rows n m D v → ∀ i, u i ≤ v i

/-- Every satisfiable positive `R_n`-demand has a pointwise-least realization. -/
def EveryPosDemandHasPointwiseLeast : Prop :=
  ∀ (m : ℕ) (D : PosDemand n m),
    (∃ w : Fin (m + 1) → O, SatPos rows n m D w) →
    ∃ u : Fin (m + 1) → O, IsPointwiseLeastPos rows n D u

variable {rows n}

/-- The range of any pointwise-least realization of a positive `R_n`-demand is `n`-isominimal,
with maximum equal to `u (Fin.last m)`. -/
theorem pointwiseLeast_range_isominimalN
    {m : ℕ} {D : PosDemand n m} {u : Fin (m + 1) → O}
    (hu : IsPointwiseLeastPos rows n D u) :
    IsominimalN rows n (Finset.univ.image u) ∧
    u (Fin.last m) ∈ Finset.univ.image u := by
  refine ⟨?_, Finset.mem_image_of_mem u (Finset.mem_univ _)⟩
  intro f hf x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  let v : Fin (m + 1) → O := fun j => f (u j)
  have hv : SatPos rows n m D v := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      exact hf.1 (u a) (Finset.mem_image_of_mem u (Finset.mem_univ a))
        (u b) (Finset.mem_image_of_mem u (Finset.mem_univ b)) (hu.1.1 hab)
    · intro a b r hD
      exact hf.2 (u a) (Finset.mem_image_of_mem u (Finset.mem_univ a))
        (u b) (Finset.mem_image_of_mem u (Finset.mem_univ b))
        (r.val + 1) (Nat.succ_pos r.val) r.isLt (hu.1.2 a b r hD)
  exact hu.2 v hv i

/-- If every satisfiable positive `R_n`-demand has a pointwise-least realization, then
`PosMinSet rows n ⊆ IsoCoreN rows n`. -/
theorem posMinSet_subset_isoCoreN_of_pointwiseLeast
    (hPL : EveryPosDemandHasPointwiseLeast rows n) :
    PosMinSet rows n ⊆ IsoCoreN rows n := by
  intro α hα
  obtain ⟨m, D, hD⟩ := hα
  obtain ⟨w, hw, hwtop⟩ := hD.1
  obtain ⟨u, hu⟩ := hPL m D ⟨w, hw⟩
  have htop_le : u (Fin.last m) ≤ α := hwtop ▸ hu.2 w hw (Fin.last m)
  have hα_le : α ≤ u (Fin.last m) := hD.2 u hu.1
  have htop_eq : u (Fin.last m) = α := le_antisymm htop_le hα_le
  obtain ⟨hU, hmem⟩ := pointwiseLeast_range_isominimalN hu
  exact ⟨Finset.univ.image u, htop_eq ▸ hmem, hU⟩

/-- Under `EveryPosDemandHasPointwiseLeast (canon (· ≤ n) false) n`, `IsoCoreN` is cofinal in
`coreBoundN n`. -/
theorem isoCoreN_cofinal_of_pointwiseLeast {n : ℕ} (hn : 1 ≤ n)
    (hPL : EveryPosDemandHasPointwiseLeast (canon (· ≤ n) false) n) :
    ∀ α < coreBoundN n, ∃ β ∈ IsoCoreN (canon (· ≤ n) false) n, α < β := by
  have hR := presents_canon (· ≤ n) false
  have h0can : (0 : O) ∈ canonicalRange n := by
    rw [← posMinSet_eq_canonicalRange hn hR]
    exact Walls3PureBlockReduction.zero_mem_posMinSet _ _
  obtain ⟨c0, hc0, _⟩ := h0can
  haveI : Nonempty {c : ℕ // pattern n c} := ⟨⟨c0, hc0⟩⟩
  intro α hα
  obtain ⟨⟨c, hc⟩, hlt⟩ := exists_lt_of_lt_ciSup hα
  have hmem_can : canonicalValue n c ∈ canonicalRange n := ⟨c, hc, rfl⟩
  have hmem_pos : canonicalValue n c ∈ PosMinSet (canon (· ≤ n) false) n := by
    rwa [posMinSet_eq_canonicalRange hn hR]
  exact ⟨canonicalValue n c, posMinSet_subset_isoCoreN_of_pointwiseLeast hPL hmem_pos, hlt⟩

/-- Under `EveryPosDemandHasPointwiseLeast`, a hard wall lies in `IsoCoreN` if and only if
it lies in `PosMinSet`. -/
theorem hardWall_mem_isoCoreN_iff_posMinSet_of_pointwiseLeast
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    (hPL : EveryPosDemandHasPointwiseLeast rows n)
    {H : O} (hHW : HardWall rows H) :
    H ∈ IsoCoreN rows n ↔ H ∈ PosMinSet rows n :=
  ⟨hardWall_mem_posMinSet_of_mem_isoCoreN hR hn hHW,
   fun hP => posMinSet_subset_isoCoreN_of_pointwiseLeast hPL hP⟩

end PointwiseLeast

/-! ### 5. Concrete `R_3` (`WALLS3`) Instantiations -/

section ConcreteR3

/-- In any pure `R_3` presentation with a proper row-3 target `T`, `coreBound` lies in
`IsoCoreN R 3` (via `root (R 1) T = coreBound` and `root_mem_isoCoreN`). -/
theorem coreBound_mem_isoCoreN_three {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    (hmin_a : ∀ a < a₀, ¬ R 3 a T) :
    coreBound ∈ IsoCoreN R 3 := by
  have hpair := first_proper_rowN_pair_isominimal (by decide : 1 ≤ 3) hR hT ha hr hmin_a
  have hT_mem : T ∈ IsoCoreN R 3 :=
    ⟨{a₀, T}, Finset.mem_insert_of_mem (Finset.mem_singleton_self T), hpair.2.2⟩
  have hroot := (first_third_root_eq_coreBound hR hT ha hr).1
  rw [← hroot]
  exact root_mem_isoCoreN hR (by decide : 1 ≤ 3) hT_mem

/-- In any pure `R_3` presentation with a proper row-3 target `T`, every ordinal strictly below
`coreBound * 2` lies in `IsoCoreN R 3`. -/
theorem Iio_coreBound_mul_two_subset_isoCoreN_three {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    (hmin_a : ∀ a < a₀, ¬ R 3 a T) :
    Set.Iio (coreBound * 2) ⊆ IsoCoreN R 3 := by
  have hcb_mem : coreBound ∈ IsoCoreN R 3 := coreBound_mem_isoCoreN_three hR hT ha hr hmin_a
  have hcb_min1 : Min1 (R 1) coreBound := by
    rw [← (first_third_root_eq_coreBound hR hT ha hr).1]
    exact min1_root_N hR (by decide : 1 ≤ 3) T
  have hIio : Set.Iio coreBound ⊆ IsoCoreN R 3 :=
    Iio_coreBound_subset_isoCoreN (by decide : 2 ≤ 3) hR
  intro α hα
  by_cases hlt : α < coreBound
  · exact hIio hlt
  · have hle : coreBound ≤ α := not_lt.mp hlt
    have hsub_lt : α - coreBound < coreBound := by
      have h1 : coreBound + (α - coreBound) < coreBound + coreBound := by
        rw [Ordinal.add_sub_cancel_of_le hle]
        have h2 : coreBound * 2 = coreBound + coreBound := by
          rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
        rwa [← h2]
      exact (add_lt_add_iff_left coreBound).mp h1
    have hsum := min1_add_mem_isoCoreN hR (by decide : 1 ≤ 3) hcb_min1 hcb_mem (hIio hsub_lt)
    rwa [Ordinal.add_sub_cancel_of_le hle] at hsum

/-- Consequently, `coreBound * 2 ≤ leastOutsideIsoCore R 3`. -/
theorem leastOutsideIsoCore_three_ge_coreBound_mul_two {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    (hmin_a : ∀ a < a₀, ¬ R 3 a T) :
    coreBound * 2 ≤ leastOutsideIsoCore R 3 := by
  by_contra hlt
  push Not at hlt
  exact leastOutsideIsoCore_not_mem hR (by decide : 1 ≤ 3)
    (Iio_coreBound_mul_two_subset_isoCoreN_three hR hT ha hr hmin_a hlt)

/-- **First `R_3` Limit-Jump Isominimal Witness (`first_proper_row3_mul_omega_isominimal`):**
In any pure `R_3` presentation with first proper row-3 pair `(a₀, T)`, the 4-element set
`{T * ω, T * ω + a₀, T * (ω + 1), T * (ω + 1) + 1}` is `3`-isominimal; hence `T * ω`,
`T * (ω + 1) + 1`, and every `T * ω + α` (`α ∈ IsoCoreN R 3`) lie in `IsoCoreN R 3`. -/
theorem first_proper_row3_mul_omega_isominimal {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    (hmin_a : ∀ a < a₀, ¬ R 3 a T) :
    IsominimalN R 3 ({T * ω, T * (ω + 1) + 1, T * ω + a₀, T * (ω + 1)} : Finset O) ∧
    T * ω ∈ IsoCoreN R 3 ∧
    T * (ω + 1) + 1 ∈ IsoCoreN R 3 ∧
    ∀ α ∈ IsoCoreN R 3, T * ω + α ∈ IsoCoreN R 3 := by
  have hn : 1 ≤ 3 := by decide
  have hpair := first_proper_rowN_pair_isominimal hn hR hT ha hr hmin_a
  have hU : IsominimalN R 3 ({a₀, T} : Finset O) := hpair.2.2
  have hUne : ({a₀, T} : Finset O).Nonempty := Finset.insert_nonempty _ _
  have hmax : ({a₀, T} : Finset O).max' hUne = T := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact ha.le
      · rw [Finset.mem_singleton.mp hxT]
    · exact Finset.le_max' _ T (Finset.mem_insert_of_mem (Finset.mem_singleton_self T))
  have hUpos : ∀ u ∈ ({a₀, T} : Finset O), 0 < u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huT
    · exact hpair.1
    · rw [Finset.mem_singleton.mp huT]
      exact hpair.1.trans ha
  have hpos3 := walls3_mul_omega_add_one_succ_pos hR hT ha hr
  have hL := rowOneLaws_N hR hn
  have hreach_mul : R 1 (T * ω) (T * (ω + 1) + 1) := by
    rw [← hpos3.2.2.1]
    exact root_mem hL (T * (ω + 1) + 1)
  have hmul1 : T * (ω + 1) = T * ω + T := by rw [mul_add, mul_one]
  have hreach : R 1 (({a₀, T} : Finset O).max' hUne * ω)
      (({a₀, T} : Finset O).max' hUne * ω + ({a₀, T} : Finset O).max' hUne + 1) := by
    rw [hmax, ← hmul1]
    exact hreach_mul
  have hjump := isominimalN_mul_omega_succ_jump hR hn hUne hU hUpos hreach
  have hcor := mul_omega_mem_isoCoreN_of_jump hR hn hUne hU hUpos hreach
  rw [hmax, ← hmul1] at hjump hcor
  have hset_eq :
      insert (T * ω) (insert (T * (ω + 1) + 1) (({a₀, T} : Finset O).image (T * ω + ·))) =
      ({T * ω, T * (ω + 1) + 1, T * ω + a₀, T * (ω + 1)} : Finset O) := by
    ext x
    simp [hmul1]
  rw [hset_eq] at hjump
  exact ⟨hjump, hcor.1, hcor.2.1, hcor.2.2⟩

end ConcreteR3

/-! ### 6. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def cZero : NONote := ⟨ONote.zero, by decide⟩
private def cOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def cTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def cOmega : NONote := ⟨ONote.oadd cOne.val 1 ONote.zero, by decide⟩
private def cOmegaPlus1 : NONote := ⟨ONote.oadd cOne.val 1 cOne.val, by decide⟩
private def cOmegaSq : NONote := ⟨ONote.oadd cTwo.val 1 ONote.zero, by decide⟩
private def cOmegaSqPlus2 : NONote := ⟨ONote.oadd cTwo.val 1 cTwo.val, by decide⟩
private def cOmegaPowOmega : NONote := ⟨ONote.oadd cOmega.val 1 ONote.zero, by decide⟩
private def cOmegaPowOmegaPlusOmegaPlus1 : NONote :=
  ⟨ONote.oadd cOmega.val 1 cOmegaPlus1.val, by decide⟩

theorem r1calc_zero_wall : endpoint cZero.val = cZero.val := by decide
theorem r1calc_one_wall : endpoint cOne.val = cOne.val := by decide
theorem r1calc_omega_endpoint : endpoint cOmega.val = cOmegaPlus1.val := by decide
theorem r1calc_omega_interval : intervalCheck cOmega cOmegaPlus1 = true := by decide
theorem r1calc_omegaPlus1_wall : endpoint cOmegaPlus1.val = cOmegaPlus1.val := by decide
theorem r1calc_omegaSq_endpoint : endpoint cOmegaSq.val = cOmegaSqPlus2.val := by decide
theorem r1calc_omegaSq_interval : intervalCheck cOmegaSq cOmegaSqPlus2 = true := by decide
theorem r1calc_omegaSqPlus2_wall : endpoint cOmegaSqPlus2.val = cOmegaSqPlus2.val := by decide
theorem r1calc_omegaPowOmega_endpoint :
    endpoint cOmegaPowOmega.val = cOmegaPowOmegaPlusOmegaPlus1.val := by decide
theorem r1calc_omegaPowOmega_interval :
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlusOmegaPlus1 = true := by decide
theorem r1calc_omegaPowOmegaPlus_wall :
    endpoint cOmegaPowOmegaPlusOmegaPlus1.val = cOmegaPowOmegaPlusOmegaPlus1.val := by decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3IsoCoreStructure

#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.zero_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.succ_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.min1_reaches_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.root_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.isominimalN_shift_union_of_min1
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.isominimalN_shift_union_of_min1_any
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.min1_add_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.hardWall_add_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.hardWall_sub_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.hardWall_add_mem_isoCoreN_iff
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.isominimalN_mul_omega_succ_jump
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.mul_omega_mem_isoCoreN_of_jump
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.leastOutsideIsoCore_isSuccLimit
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.min1_add_lt_leastOutsideIsoCore
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.hardWall_add_lt_leastOutsideIsoCore
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.leastOutsideWallSup_isLimitOfHardWalls
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.leastOutsideIsoCore_dichotomy
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.downwardClosed_leastOutsideIsoCore_limit
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.pointwiseLeast_range_isominimalN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.posMinSet_subset_isoCoreN_of_pointwiseLeast
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.isoCoreN_cofinal_of_pointwiseLeast
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.hardWall_mem_isoCoreN_iff_posMinSet_of_pointwiseLeast
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.coreBound_mem_isoCoreN_three
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.Iio_coreBound_mul_two_subset_isoCoreN_three
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.leastOutsideIsoCore_three_ge_coreBound_mul_two
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.first_proper_row3_mul_omega_isominimal
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.r1calc_zero_wall
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.r1calc_omega_interval
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.r1calc_omegaSq_interval
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreStructure.r1calc_omegaPowOmega_interval
