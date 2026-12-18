import LogicUnity.CrossRepo.Walls3IsominimalCore
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import LogicUnity.CrossRepo.Walls3PureBlockReduction
import R1Calculator.Correctness

/-!
# WALLS3: Algebraic Closure of `IsoCoreN`, Limit `Min1 ↔ IsLimitOfHardWalls`, Unconditional First-Gap Dichotomy, and `T · ω` 3-Isominimal Realizations

Target: `ROADMAP.md` Queue 2 — `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9:
downward closure and cofinality of the level-3 isominimal core `IsoCoreN`).

Main results (all sorry-free, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only;
compiles directly against the repository as it is):

1. **Unconditional algebraic closure of `IsoCoreN rows n` (`n ≥ 1`):**
   - `zero_mem_isoCoreN`, `succ_mem_isoCoreN`, `add_nat_mem_isoCoreN`: closed under `0`, successor, and `+ k`.
   - `root_mono` & `root_mem_isoCoreN`: `root (rows 1)` is monotone and `IsoCoreN rows n` is closed under `root (rows 1)`.
   - `min1_shift_isominimalN` & `min1_add_mem_isoCoreN`: for any `M ∈ IsoCoreN rows n` with `Min1 (rows 1) M`,
     `IsoCoreN rows n` is closed under left-addition `u ↦ M + u` (removing both the hard-wall hypothesis and
     the `max V = M`, `0 ∉ U` side conditions from `Walls3IsominimalCore.isominimalN_shift_union_of_hardWall`).
   - `min1_mul_nat_mem_isoCoreN` & `hardWall_add_mem_isoCoreN`: closed under `M * (k + 1) + u` for every
     `Min1` (and every hard wall) in `IsoCoreN rows n`.
2. **Limit characterization `Min1 (rows 1) L ↔ IsLimitOfHardWalls rows L`:**
   - `min1_iff_isLimitOfHardWalls_of_isSuccLimit`: in every pure `presents (· ≤ n) false rows` (`n ≥ 1`),
     a limit ordinal `L` is `≤₁`-minimal if and only if it is a strict limit of hard walls.
3. **Unconditional anatomy & dichotomy for the first gap `α₀ = leastOutsideIsoCore rows n`:**
   - `leastOutside_isSuccLimit`: `α₀` is unconditionally a limit ordinal.
   - `leastOutside_min1_add_lt` & `leastOutside_min1_mul_omega_le`: for every `Min1` ordinal `M < α₀`
     and every `u < α₀`, `M + u < α₀` and `M * ω ≤ α₀`.
   - `leastOutside_dichotomy`: without any `IsLimitOfHardWalls` hypothesis, either
     (a) `Min1 (rows 1) α₀`, in which case `IsLimitOfHardWalls rows α₀`, `Ordinal.IsPrincipal (· + ·) α₀`,
         and `IsoCoreN rows n` is disjoint from `[α₀, α₀ * ω)`; or
     (b) `¬ Min1 (rows 1) α₀`, in which case `r := root (rows 1) α₀ < α₀` satisfies `r ∈ IsoCoreN rows n`,
         `IsLimitOfHardWalls rows r`, `r * ω ≤ α₀`, `r + α₀ = α₀`, and `rows 1 r α₀`.
4. **Concrete `WALLS3` (`n = 3`) 3-isominimal witness at `T * ω`:**
   - `walls3_mul_omega_quadruple_isominimal`: `{T * ω, T * ω + a₀, T * (ω + 1), T * (ω + 1) + 1}` is
     unconditionally `3`-isominimal, placing `T * ω`, `T * ω + a₀`, `T * (ω + 1)`, `T * (ω + 1) + 1`,
     and `T * ω * (k + 1) + u` (for all `k : ℕ`, `u ∈ IsoCoreN R 3`) into `IsoCoreN R 3`.
5. **`R1Calculator` `< ε₀` verification (`by decide`).**
-/

namespace LogicUnity.CrossRepo.Walls3IsoCoreClosure

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_mul_omega_lt_third_source)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
open LogicUnity.CrossRepo.Walls3PureBlockReduction
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Algebraic & Structural Closure Laws of `IsoCoreN` -/

section AlgebraicClosure

variable {rows : Rows} {n : ℕ}

private lemma rows_le_of_pres (hR : presents (· ≤ n) false rows) {k : ℕ} (hk : k ≤ n)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_of_pres (hR : presents (· ≤ n) false rows)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkn a

private lemma hardWall_not_rows_of_pres (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := fun h =>
  hH u hu y hy (Proofs.N61.presented_row_down hR hn hkn hk1 h)

/-- `0` is always in `IsoCoreN rows n` (witnessed by `{0}`). -/
theorem zero_mem_isoCoreN (rows : Rows) (n : ℕ) : (0 : O) ∈ IsoCoreN rows n := by
  refine ⟨{0}, Finset.mem_singleton_self 0, ?_⟩
  intro f _ x hx
  rw [Finset.mem_singleton.mp hx]
  exact zero_le

/-- `IsoCoreN rows n` is unconditionally closed under successor `α ↦ α + 1`. -/
theorem succ_mem_isoCoreN {α : O} (hα : α ∈ IsoCoreN rows n) :
    α + 1 ∈ IsoCoreN rows n := by
  obtain ⟨U, hαU, hU⟩ := hα
  refine ⟨insert (α + 1) U, Finset.mem_insert_self _ _, ?_⟩
  intro f hf x hx
  rcases Finset.mem_insert.mp hx with rfl | hxU
  · have hα_le : α ≤ f α := hU f (hf.mono (Finset.subset_insert _ _)) α hαU
    have hlt : f α < f (α + 1) :=
      hf.1 α (Finset.mem_insert_of_mem hαU) (α + 1) (Finset.mem_insert_self _ _) (lt_add_one α)
    exact Order.add_one_le_of_lt (hα_le.trans_lt hlt)
  · exact hU f (hf.mono (Finset.subset_insert _ _)) x hxU

/-- `IsoCoreN rows n` is unconditionally closed under adding any natural number. -/
theorem add_nat_mem_isoCoreN {α : O} (hα : α ∈ IsoCoreN rows n) :
    ∀ k : ℕ, α + (k : O) ∈ IsoCoreN rows n
  | 0 => by simpa using hα
  | k + 1 => by
    rw [Nat.cast_succ, ← add_assoc]
    exact succ_mem_isoCoreN (add_nat_mem_isoCoreN hα k)

/-- `root (rows 1)` is monotone in every pure `presents (· ≤ n) false rows` (`n ≥ 1`). -/
theorem root_mono (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {a b : O} (hab : a ≤ b) : root (rows 1) a ≤ root (rows 1) b := by
  have L := rowOneLaws_N hR hn
  by_contra hlt
  push Not at hlt
  have hr_b : rows 1 (root (rows 1) b) b := root_mem L b
  have hr_le_a : root (rows 1) b ≤ a := hlt.le.trans (RnKappaIndex.root_le L a)
  have hr_a : rows 1 (root (rows 1) b) a := L.between hr_b hr_le_a hab
  exact not_lt_of_ge (RnKappaIndex.root_le_of hr_a) hlt

/-- `IsoCoreN rows n` is unconditionally closed under taking `≤₁`-component roots `root (rows 1)`. -/
theorem root_mem_isoCoreN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {β : O} (hβ : β ∈ IsoCoreN rows n) :
    root (rows 1) β ∈ IsoCoreN rows n := by
  have L := rowOneLaws_N hR hn
  obtain ⟨U, hβU, hU⟩ := hβ
  set r := root (rows 1) β
  refine ⟨insert r U, Finset.mem_insert_self r U, ?_⟩
  intro f hf x hx
  rcases Finset.mem_insert.mp hx with rfl | hxU
  · have hβ_le : β ≤ f β := hU f (hf.mono (Finset.subset_insert r U)) β hβU
    have hrβ : rows 1 r β := root_mem L β
    have hfrβ : rows 1 (f r) (f β) :=
      hf.2 r (Finset.mem_insert_self r U) β (Finset.mem_insert_of_mem hβU) 1 le_rfl hn hrβ
    have hr_le_fβ : root (rows 1) (f β) ≤ f r := RnKappaIndex.root_le_of hfrβ
    exact (root_mono hR hn hβ_le).trans hr_le_fβ
  · exact hU f (hf.mono (Finset.subset_insert r U)) x hxU

/-- **General `Min1` shift closure of `n`-isominimal sets (`min1_shift_isominimalN`):**
If `M ∈ V` for an `n`-isominimal `V` with `Min1 (rows 1) M`, and `U` is `n`-isominimal,
then `V ∪ (U.erase 0).image (M + ·)` is `n`-isominimal (with no hard-wall, `max V = M`,
or `0 ∉ U` side conditions). -/
theorem min1_shift_isominimalN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {M : O} (hM : Min1 (rows 1) M)
    {V U : Finset O} (hMV : M ∈ V) (hV : IsominimalN rows n V) (hU : IsominimalN rows n U) :
    IsominimalN rows n (V ∪ (U.erase 0).image (M + ·)) := by
  set W : Finset O := V ∪ (U.erase 0).image (M + ·)
  intro f hf
  have hV_le : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
  have hM_le : M ≤ f M := hV_le M hMV
  have hpos_img : ∀ u ∈ U.erase 0, M < f (M + u) := by
    intro u hu
    have hu0 : 0 < u := pos_iff_ne_zero.mpr (Finset.ne_of_mem_erase hu)
    have hlt : M < M + u := by simpa using (add_lt_add_iff_left M).2 hu0
    have hMuW : M + u ∈ W :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    exact hM_le.trans_lt (hf.1 M (Finset.mem_union_left _ hMV) (M + u) hMuW hlt)
  let g : O → O := fun u => if u = 0 then 0 else f (M + u) - M
  have hg_pos : ∀ u ∈ U, u ≠ 0 → 0 < g u := by
    intro u hu hne
    have huer : u ∈ U.erase 0 := Finset.mem_erase.mpr ⟨hne, hu⟩
    have hMlt : M < f (M + u) := hpos_img u huer
    simp only [g, hne, ↓reduceIte]
    by_contra h0
    have heq : f (M + u) - M = 0 := le_antisymm (le_of_not_gt h0) zero_le
    have hcancel := Ordinal.add_sub_cancel_of_le hMlt.le
    rw [heq, add_zero] at hcancel
    exact hMlt.ne hcancel
  have hg_add : ∀ u ∈ U, u ≠ 0 → M + g u = f (M + u) := by
    intro u hu hne
    have huer : u ∈ U.erase 0 := Finset.mem_erase.mpr ⟨hne, hu⟩
    simp only [g, hne, ↓reduceIte]
    exact Ordinal.add_sub_cancel_of_le (hpos_img u huer).le
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ hlt
      by_cases h1 : u₁ = 0
      · subst h1
        have h2 : u₂ ≠ 0 := ne_of_gt hlt
        simp only [g, ↓reduceIte]
        exact hg_pos u₂ hu₂ h2
      · have h2 : u₂ ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr h1).trans hlt)
        have hMu₁ : M + u₁ ∈ W :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₁, Finset.mem_erase.mpr ⟨h1, hu₁⟩, rfl⟩)
        have hMu₂ : M + u₂ ∈ W :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₂, Finset.mem_erase.mpr ⟨h2, hu₂⟩, rfl⟩)
        have hf_lt : f (M + u₁) < f (M + u₂) :=
          hf.1 (M + u₁) hMu₁ (M + u₂) hMu₂ ((add_lt_add_iff_left M).2 hlt)
        rw [← hg_add u₁ hu₁ h1, ← hg_add u₂ hu₂ h2] at hf_lt
        exact (add_lt_add_iff_left M).1 hf_lt
    · intro u₁ hu₁ u₂ hu₂ k hk1 hkn hr
      have hle : u₁ ≤ u₂ := rows_le_of_pres hR hkn hr
      by_cases h1 : u₁ = 0
      · subst h1
        by_cases h2 : u₂ = 0
        · subst h2
          simp only [g, ↓reduceIte]
          exact rows_refl_of_pres hR hk1 hkn 0
        · exfalso
          exact hardWall_not_rows_of_pres hR hn (hardWall_zero hR hn) hk1 hkn le_rfl
            (pos_iff_ne_zero.mpr h2) hr
      · have hu1_pos : 0 < u₁ := pos_iff_ne_zero.mpr h1
        have h2 : u₂ ≠ 0 := ne_of_gt (hu1_pos.trans_le hle)
        have hMu₁ : M + u₁ ∈ W :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₁, Finset.mem_erase.mpr ⟨h1, hu₁⟩, rfl⟩)
        have hMu₂ : M + u₂ ∈ W :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₂, Finset.mem_erase.mpr ⟨h2, hu₂⟩, rfl⟩)
        have hM_r : rows k (M + u₁) (M + u₂) :=
          (min1_shift_iff_N hR hn hM u₂ u₁ hu1_pos hle k hk1 hkn).2 hr
        have hf_r : rows k (f (M + u₁)) (f (M + u₂)) :=
          hf.2 (M + u₁) hMu₁ (M + u₂) hMu₂ k hk1 hkn hM_r
        rw [← hg_add u₁ hu₁ h1, ← hg_add u₂ hu₂ h2] at hf_r
        have hg_le : g u₁ ≤ g u₂ :=
          (add_le_add_iff_left M).1 (rows_le_of_pres hR hkn hf_r)
        exact (min1_shift_iff_N hR hn hM (g u₂) (g u₁) (hg_pos u₁ hu₁ h1) hg_le k hk1 hkn).1 hf_r
  have hg_le_U : ∀ u ∈ U, u ≤ g u := hU g hg_cov
  intro x hx
  rcases Finset.mem_union.mp hx with hxV | hxImg
  · exact hV_le x hxV
  · rcases Finset.mem_image.mp hxImg with ⟨u, hu, rfl⟩
    have hne : u ≠ 0 := Finset.ne_of_mem_erase hu
    have huU : u ∈ U := Finset.mem_of_mem_erase hu
    have hle := hg_le_U u huU
    calc
      M + u ≤ M + g u := (add_le_add_iff_left M).2 hle
      _ = f (M + u) := hg_add u huU hne

/-- `IsoCoreN rows n` is closed under left-addition by any `Min1` element `M ∈ IsoCoreN rows n`. -/
theorem min1_add_mem_isoCoreN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {M u : O} (hM : Min1 (rows 1) M) (hM_core : M ∈ IsoCoreN rows n)
    (hu_core : u ∈ IsoCoreN rows n) : M + u ∈ IsoCoreN rows n := by
  by_cases hu0 : u = 0
  · simpa [hu0] using hM_core
  · obtain ⟨V, hMV, hV⟩ := hM_core
    obtain ⟨U, huU, hU⟩ := hu_core
    refine ⟨V ∪ (U.erase 0).image (M + ·), ?_, min1_shift_isominimalN hR hn hM hMV hV hU⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu0, huU⟩, rfl⟩)

/-- `IsoCoreN rows n` is closed under positive finite multiples `M * (k + 1)` of any `Min1`
element `M ∈ IsoCoreN rows n`. -/
theorem min1_mul_nat_mem_isoCoreN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {M : O} (hM : Min1 (rows 1) M) (hM_core : M ∈ IsoCoreN rows n) :
    ∀ k : ℕ, M * ((k + 1 : ℕ) : O) ∈ IsoCoreN rows n
  | 0 => by simpa using hM_core
  | k + 1 => by
    have hEq : M * ((k + 2 : ℕ) : O) = M + M * ((k + 1 : ℕ) : O) := by
      have h1 : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by
        rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
      calc
        M * ((k + 2 : ℕ) : O) = M * ((1 : O) + ((k + 1 : ℕ) : O)) := by rw [h1]
        _ = M * 1 + M * ((k + 1 : ℕ) : O) := mul_add M 1 _
        _ = M + M * ((k + 1 : ℕ) : O) := by rw [mul_one]
    rw [hEq]
    exact min1_add_mem_isoCoreN hR hn hM hM_core (min1_mul_nat_mem_isoCoreN hR hn hM hM_core k)

/-- Combined `M * (k + 1) + u ∈ IsoCoreN rows n` for any `Min1` element `M ∈ IsoCoreN rows n`
and any `u ∈ IsoCoreN rows n`. -/
theorem min1_mul_nat_add_mem_isoCoreN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {M u : O} (hM : Min1 (rows 1) M) (hM_core : M ∈ IsoCoreN rows n)
    (hu_core : u ∈ IsoCoreN rows n) :
    ∀ k : ℕ, M * ((k + 1 : ℕ) : O) + u ∈ IsoCoreN rows n
  | 0 => by simpa using min1_add_mem_isoCoreN hR hn hM hM_core hu_core
  | k + 1 => by
    have hEq : M * ((k + 2 : ℕ) : O) + u = M + (M * ((k + 1 : ℕ) : O) + u) := by
      have h1 : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by
        rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
      calc
        M * ((k + 2 : ℕ) : O) + u = M * ((1 : O) + ((k + 1 : ℕ) : O)) + u := by rw [h1]
        _ = (M * 1 + M * ((k + 1 : ℕ) : O)) + u := by rw [mul_add]
        _ = M + (M * ((k + 1 : ℕ) : O) + u) := by rw [mul_one, add_assoc]
    rw [hEq]
    exact min1_add_mem_isoCoreN hR hn hM hM_core
      (min1_mul_nat_add_mem_isoCoreN hR hn hM hM_core hu_core k)

/-- Unconditional hard-wall shift closure of `IsoCoreN rows n` (without `max V = H` or `0 ∉ U`). -/
theorem hardWall_add_mem_isoCoreN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H u : O} (hH : HardWall rows H) (hH_core : H ∈ IsoCoreN rows n)
    (hu_core : u ∈ IsoCoreN rows n) : H + u ∈ IsoCoreN rows n := by
  by_cases hu0 : u = 0
  · simpa [hu0] using hH_core
  · obtain ⟨V, hHV, hV⟩ := hH_core
    obtain ⟨U, huU, hU⟩ := hu_core
    set W : Finset O := V ∪ (U.erase 0).image (H + ·)
    refine ⟨W, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu0, huU⟩, rfl⟩), ?_⟩
    intro f hf
    have hV_le : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
    have hH_le : H ≤ f H := hV_le H hHV
    have hpos_img : ∀ x ∈ U.erase 0, H < f (H + x) := by
      intro x hx
      have hx0 : 0 < x := pos_iff_ne_zero.mpr (Finset.ne_of_mem_erase hx)
      have hHxW : H + x ∈ W :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      exact hH_le.trans_lt (hf.1 H (Finset.mem_union_left _ hHV) (H + x) hHxW
        (by simpa using (add_lt_add_iff_left H).2 hx0))
    let g : O → O := fun x => if x = 0 then 0 else f (H + x) - H
    have hg_pos : ∀ x ∈ U, x ≠ 0 → 0 < g x := by
      intro x hx hne
      have hxer : x ∈ U.erase 0 := Finset.mem_erase.mpr ⟨hne, hx⟩
      have hHlt : H < f (H + x) := hpos_img x hxer
      simp only [g, hne, ↓reduceIte]
      by_contra h0
      have heq : f (H + x) - H = 0 := le_antisymm (le_of_not_gt h0) zero_le
      have hcancel := Ordinal.add_sub_cancel_of_le hHlt.le
      rw [heq, add_zero] at hcancel
      exact hHlt.ne hcancel
    have hg_add : ∀ x ∈ U, x ≠ 0 → H + g x = f (H + x) := by
      intro x hx hne
      simp only [g, hne, ↓reduceIte]
      exact Ordinal.add_sub_cancel_of_le (hpos_img x (Finset.mem_erase.mpr ⟨hne, hx⟩)).le
    have hg_cov : IsCoveringN rows n U g := by
      refine ⟨?_, ?_⟩
      · intro x₁ hx₁ x₂ hx₂ hlt
        by_cases h1 : x₁ = 0
        · subst h1
          simp only [g, ↓reduceIte]
          exact hg_pos x₂ hx₂ (ne_of_gt hlt)
        · have h2 : x₂ ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr h1).trans hlt)
          have hHx₁ : H + x₁ ∈ W :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₁, Finset.mem_erase.mpr ⟨h1, hx₁⟩, rfl⟩)
          have hHx₂ : H + x₂ ∈ W :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₂, Finset.mem_erase.mpr ⟨h2, hx₂⟩, rfl⟩)
          have hf_lt : f (H + x₁) < f (H + x₂) :=
            hf.1 (H + x₁) hHx₁ (H + x₂) hHx₂ ((add_lt_add_iff_left H).2 hlt)
          rw [← hg_add x₁ hx₁ h1, ← hg_add x₂ hx₂ h2] at hf_lt
          exact (add_lt_add_iff_left H).1 hf_lt
      · intro x₁ hx₁ x₂ hx₂ k hk1 hkn hr
        by_cases h1 : x₁ = 0
        · subst h1
          by_cases h2 : x₂ = 0
          · subst h2
            simp only [g, ↓reduceIte]
            exact rows_refl_of_pres hR hk1 hkn 0
          · exfalso
            exact hardWall_not_rows_of_pres hR hn (hardWall_zero hR hn) hk1 hkn le_rfl
              (pos_iff_ne_zero.mpr h2) hr
        · have hle : x₁ ≤ x₂ := rows_le_of_pres hR hkn hr
          have h2 : x₂ ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr h1).trans_le hle)
          have hHx₁ : H + x₁ ∈ W :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₁, Finset.mem_erase.mpr ⟨h1, hx₁⟩, rfl⟩)
          have hHx₂ : H + x₂ ∈ W :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₂, Finset.mem_erase.mpr ⟨h2, hx₂⟩, rfl⟩)
          have hH_r : rows k (H + x₁) (H + x₂) :=
            (shift_iff_N_all hR hn hH hk1 hkn x₁ x₂).2 hr
          have hf_r : rows k (f (H + x₁)) (f (H + x₂)) :=
            hf.2 (H + x₁) hHx₁ (H + x₂) hHx₂ k hk1 hkn hH_r
          rw [← hg_add x₁ hx₁ h1, ← hg_add x₂ hx₂ h2] at hf_r
          exact (shift_iff_N_all hR hn hH hk1 hkn (g x₁) (g x₂)).1 hf_r
    have hg_le_U : ∀ x ∈ U, x ≤ g x := hU g hg_cov
    intro x hx
    rcases Finset.mem_union.mp hx with hxV | hxImg
    · exact hV_le x hxV
    · rcases Finset.mem_image.mp hxImg with ⟨y, hy, rfl⟩
      have hne : y ≠ 0 := Finset.ne_of_mem_erase hy
      have hyU : y ∈ U := Finset.mem_of_mem_erase hy
      calc
        H + y ≤ H + g y := (add_le_add_iff_left H).2 (hg_le_U y hyU)
        _ = f (H + y) := hg_add y hyU hne

end AlgebraicClosure

/-! ### 2. Limit Characterization `Min1 (rows 1) L ↔ IsLimitOfHardWalls rows L` -/

section LimitMin1

variable {rows : Rows} {n : ℕ}

/-- Every hard wall `H` has `H + 1` as a hard wall in pure `presents (· ≤ n) false rows` (`n ≥ 1`). -/
theorem hardWall_add_one_N (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hH : HardWall rows H) : HardWall rows (H + 1) := by
  intro u hu y hy hr
  rcases lt_or_eq_of_le hu with hlt | rfl
  · have huH : u ≤ H := Order.lt_succ_iff.mp (by simpa [Order.succ_eq_add_one] using hlt)
    exact hH u huH y ((lt_add_one H).trans hy) hr
  · exact not_rows_succ_left_N hR hn le_rfl hn hy hr

/-- Every strict limit of hard walls is `Min1 (rows 1)`. -/
theorem min1_of_isLimitOfHardWalls_N
    {L : O} (hL : IsLimitOfHardWalls rows L) : Min1 (rows 1) L := by
  intro u hu hr
  obtain ⟨H, huH, hHL, hHW⟩ := hL.2 u hu
  exact hHW u huH.le L hHL hr

/-- If `δ` is a limit of hard walls and no hard wall lies in `[δ, L)`, then `rows 1 δ y` holds
for every `y` with `δ ≤ y < L`. -/
theorem rowOne_below_of_no_hardWall_between (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ L : O} (hδ_min1 : Min1 (rows 1) δ)
    (hno : ∀ H, δ ≤ H → H < L → ¬ HardWall rows H) :
    ∀ y, δ ≤ y → y < L → rows 1 δ y := by
  have L1 := rowOneLaws_N hR hn
  intro y hδy hyL
  by_contra hnot
  -- The set of `z` reached from `δ` by `rows 1` is bounded above by `y`.
  have hbdd : ∀ z, rows 1 δ z → z < y := by
    intro z hz
    by_contra hge
    push Not at hge
    exact hnot (L1.between hz hδy hge)
  -- Let `S := { z | rows 1 δ z }`; it is nonempty (`δ ∈ S`) and bounded above by `y`.
  -- Let `M := sSup S ≤ y < L`. Then `M` is a hard wall in `[δ, L)`, contradiction!
  let S : Set O := { z | rows 1 δ z }
  have hSne : S.Nonempty := ⟨δ, L1.refl δ⟩
  have hSbdd : BddAbove S := ⟨y, fun z hz => (hbdd z hz).le⟩
  set M := sSup S
  have hδM : δ ≤ M := le_csSup hSbdd (L1.refl δ)
  have hMy : M ≤ y := csSup_le hSne (fun z hz => (hbdd z hz).le)
  have hML : M < L := hMy.trans_lt hyL
  have hMW : HardWall rows M := by
    intro u hu w hw hr
    by_cases hu_lt : u < δ
    · exact min1_not_rows_lt_N hR hn hδ_min1 le_rfl hn hu_lt (hδM.trans hw.le) hr
    · have hδu : δ ≤ u := not_lt.mp hu_lt
      -- Either `u ∈ S` (if `u = M` and `M ∈ S`, or `u < M` so `∃ z ∈ S, u ≤ z`).
      have hδu_r : rows 1 δ u := by
        rcases lt_or_eq_of_le hu with huM | rfl
        · obtain ⟨z, hzS, huz⟩ := exists_lt_of_lt_csSup hSne huM
          exact L1.between hzS hδu huz.le
        · -- `u = M`: if `M` is a limit of `S`, `rowOne_right_at_limit` gives `rows 1 δ M`.
          by_cases hMS : M ∈ S
          · exact hMS
          · have hδ_lt_M : δ < M := lt_of_le_of_ne hδM (fun h => hMS (h ▸ L1.refl δ))
            have hM_lim : ∀ a < M, ∃ b < M, a < b := by
              intro a ha
              obtain ⟨z, hzS, haz⟩ := exists_lt_of_lt_csSup hSne ha
              have hz_lt_M : z < M := lt_of_le_of_ne (le_csSup hSbdd hzS) (fun h => hMS (h ▸ hzS))
              exact ⟨z, hz_lt_M, haz⟩
            exact Proofs.N61.rowOne_right_at_limit hR hn hδ_lt_M hM_lim (fun d hδd hdM => by
              obtain ⟨z, hzS, hdz⟩ := exists_lt_of_lt_csSup hSne hdM
              exact L1.between hzS hδd hdz.le)
      have hδw : rows 1 δ w := L1.trans hδu_r hr
      exact hw.not_ge (le_csSup hSbdd hδw)
  exact hno M hδM hML hMW

/-- **Exact limit characterization (`min1_iff_isLimitOfHardWalls_of_isSuccLimit`):**
In every pure `presents (· ≤ n) false rows` (`n ≥ 1`), a limit ordinal `L` is `≤₁`-minimal
if and only if it is a strict limit of hard walls. -/
theorem min1_iff_isLimitOfHardWalls_of_isSuccLimit (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {L : O} (hL : Order.IsSuccLimit L) :
    Min1 (rows 1) L ↔ IsLimitOfHardWalls rows L := by
  constructor
  · intro hmin
    refine ⟨hL.pos, ?_⟩
    intro γ hγ
    by_contra hnone
    push Not at hnone
    -- No hard wall lies in `(γ, L)`. Let `δ := sSup { H | H < L ∧ HardWall rows H }`.
    let Wset : Set O := { H | H < L ∧ HardWall rows H }
    have hWne : Wset.Nonempty := ⟨0, hL.pos, hardWall_zero hR hn⟩
    have hWbdd : BddAbove Wset := ⟨γ, fun H hH => by
      by_contra hgt
      push Not at hgt
      exact hnone H hgt hH.1 hH.2⟩
    set δ := sSup Wset
    have hδ_le_γ : δ ≤ γ := csSup_le hWne (fun H hH => by
      by_contra hgt; push Not at hgt; exact hnone H hgt hH.1 hH.2)
    have hδL : δ < L := hδ_le_γ.trans_lt hγ
    have hδ_not_wall : ¬ HardWall rows δ := by
      intro hδW
      have hδ1W : HardWall rows (δ + 1) := hardWall_add_one_N hR hn hδW
      have hδ1L : δ + 1 < L := by
        simpa [Order.succ_eq_add_one] using hL.succ_lt hδL
      have hle : δ + 1 ≤ δ := le_csSup hWbdd ⟨hδ1L, hδ1W⟩
      exact (lt_add_one δ).not_ge hle
    have hδ_lim : IsLimitOfHardWalls rows δ := by
      have hδ_pos : 0 < δ := by
        by_contra h0
        have hEq : δ = 0 := le_antisymm (le_of_not_gt h0) zero_le
        exact hδ_not_wall (hEq ▸ hardWall_zero hR hn)
      refine ⟨hδ_pos, ?_⟩
      intro a ha
      obtain ⟨H, hHW, haH⟩ := exists_lt_of_lt_csSup hWne ha
      have hH_lt_δ : H < δ := lt_of_le_of_ne (le_csSup hWbdd hHW) (fun h => hδ_not_wall (h ▸ hHW.2))
      exact ⟨H, haH, hH_lt_δ, hHW.2⟩
    have hδ_min1 : Min1 (rows 1) δ := min1_of_isLimitOfHardWalls_N hδ_lim
    have hno_between : ∀ H, δ ≤ H → H < L → ¬ HardWall rows H := by
      intro H hδH hHL hHW
      have hle : H ≤ δ := le_csSup hWbdd ⟨hHL, hHW⟩
      have hEq : H = δ := le_antisymm hle hδH
      exact hδ_not_wall (hEq ▸ hHW)
    have hbelow : ∀ y, δ ≤ y → y < L → rows 1 δ y :=
      rowOne_below_of_no_hardWall_between hR hn hδ_min1 hno_between
    have hreach : rows 1 δ L :=
      Proofs.N61.rowOne_right_at_limit hR hn hδL
        (fun a ha => hL.isSuccPrelimit.lt_iff_exists_lt.mp ha) hbelow
    exact hmin δ hδL hreach
  · exact min1_of_isLimitOfHardWalls_N

end LimitMin1

/-! ### 3. Unconditional First-Gap Anatomy & Dichotomy for `IsoCoreN` -/

section FirstGap

variable {rows : Rows} {n : ℕ}

/-- Existence of an ordinal outside `IsoCoreN rows n` (specifically `coreBoundN n`). -/
theorem exists_not_mem_isoCoreN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    ∃ α : O, α ∉ IsoCoreN rows n :=
  ⟨coreBoundN n, fun h => lt_irrefl _ (Set.mem_Iio.mp (isoCoreN_subset_Iio_coreBoundN hR hn h))⟩

/-- The least ordinal outside `IsoCoreN rows n`. -/
noncomputable def leastOutsideIsoCore (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) : O :=
  WellFounded.min wellFounded_lt { α : O | α ∉ IsoCoreN rows n }
    (exists_not_mem_isoCoreN hR hn)

theorem leastOutsideIsoCore_not_mem (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    leastOutsideIsoCore hR hn ∉ IsoCoreN rows n :=
  WellFounded.min_mem wellFounded_lt { α : O | α ∉ IsoCoreN rows n }
    (exists_not_mem_isoCoreN hR hn)

theorem mem_isoCoreN_of_lt_leastOutside (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {β : O} (hβ : β < leastOutsideIsoCore hR hn) : β ∈ IsoCoreN rows n := by
  by_contra hnot
  exact WellFounded.not_lt_min wellFounded_lt { α : O | α ∉ IsoCoreN rows n } hnot hβ

theorem leastOutsideIsoCore_le_coreBoundN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    leastOutsideIsoCore hR hn ≤ coreBoundN n := by
  by_contra hlt
  push Not at hlt
  exact lt_irrefl _ (Set.mem_Iio.mp (isoCoreN_subset_Iio_coreBoundN hR hn
    (mem_isoCoreN_of_lt_leastOutside hR hn hlt)))

/-- The least ordinal `α₀` outside `IsoCoreN rows n` is unconditionally a limit ordinal. -/
theorem leastOutside_isSuccLimit (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    Order.IsSuccLimit (leastOutsideIsoCore hR hn) := by
  have hnot_mem : leastOutsideIsoCore hR hn ∉ IsoCoreN rows n := leastOutsideIsoCore_not_mem hR hn
  have hpos : 0 < leastOutsideIsoCore hR hn := by
    by_contra h0
    have hEq : leastOutsideIsoCore hR hn = 0 := le_antisymm (le_of_not_gt h0) zero_le
    exact hnot_mem (hEq ▸ zero_mem_isoCoreN rows n)
  refine ⟨fun hmin => (hmin hpos.le).not_gt hpos, ?_⟩
  intro b hb
  have hcov : Order.succ b = leastOutsideIsoCore hR hn := hb.succ_eq
  have hb_core : b ∈ IsoCoreN rows n := mem_isoCoreN_of_lt_leastOutside hR hn hb.lt
  have hb1_core : b + 1 ∈ IsoCoreN rows n := succ_mem_isoCoreN hb_core
  rw [Order.succ_eq_add_one] at hcov
  exact hnot_mem (hcov ▸ hb1_core)

/-- `α₀` is unconditionally closed under left-addition by any smaller `Min1` ordinal. -/
theorem leastOutside_min1_add_lt (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {M u : O} (hM : Min1 (rows 1) M)
    (hMlt : M < leastOutsideIsoCore hR hn) (hult : u < leastOutsideIsoCore hR hn) :
    M + u < leastOutsideIsoCore hR hn := by
  set α₀ := leastOutsideIsoCore hR hn
  by_contra hge
  push Not at hge
  -- Since `M < α₀ ≤ M + u`, there exists `v ≤ u < α₀` with `M + v = α₀`.
  let v := α₀ - M
  have hv_add : M + v = α₀ := Ordinal.add_sub_cancel_of_le hMlt.le
  have hv_le_u : v ≤ u := (add_le_add_iff_left M).1 (hv_add.symm ▸ hge)
  have hv_lt : v < α₀ := hv_le_u.trans_lt hult
  have hα_core : α₀ ∈ IsoCoreN rows n := by
    rw [← hv_add]
    exact min1_add_mem_isoCoreN hR hn hM
      (mem_isoCoreN_of_lt_leastOutside hR hn hMlt)
      (mem_isoCoreN_of_lt_leastOutside hR hn hv_lt)
  exact leastOutsideIsoCore_not_mem hR hn hα_core

/-- Every `Min1` ordinal `M < α₀` satisfies `M * ω ≤ α₀`. -/
theorem leastOutside_min1_mul_omega_le (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {M : O} (hM : Min1 (rows 1) M) (hMlt : M < leastOutsideIsoCore hR hn) :
    M * ω ≤ leastOutsideIsoCore hR hn := by
  set α₀ := leastOutsideIsoCore hR hn
  rcases eq_zero_or_pos M with rfl | hMpos
  · simp
  · have hEq : M * ω = ⨆ k : ℕ, M * (k : O) := by
      have hN := Ordinal.isNormal_mul_right hMpos
      rw [← Ordinal.iSup_natCast]
      exact hN.map_iSup ⟨ω, by rintro _ ⟨k, rfl⟩; exact (Ordinal.natCast_lt_omega0 k).le⟩
    rw [hEq]
    refine ciSup_le' ?_
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc : M * ((k + 1 : ℕ) : O) = M + M * (k : O) := by
        have h1 : (1 : O) + (k : O) = ((k + 1 : ℕ) : O) := by
          rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
        calc
          M * ((k + 1 : ℕ) : O) = M * ((1 : O) + (k : O)) := by rw [h1]
          _ = M * 1 + M * (k : O) := mul_add M 1 _
          _ = M + M * (k : O) := by rw [mul_one]
      have hlt_k : M * (k : O) < α₀ := by
        cases k with
        | zero =>
          simp only [Nat.cast_zero, mul_zero]
          exact (leastOutside_isSuccLimit hR hn).pos
        | succ m =>
          have hmem : M * ((m + 1 : ℕ) : O) ∈ IsoCoreN rows n :=
            min1_mul_nat_mem_isoCoreN hR hn hM (mem_isoCoreN_of_lt_leastOutside hR hn hMlt) m
          exact lt_of_le_of_ne ih (fun h => by
            have hnot : α₀ ∉ IsoCoreN rows n := leastOutsideIsoCore_not_mem hR hn
            exact hnot (h ▸ hmem))
      rw [hsucc]
      exact (leastOutside_min1_add_lt hR hn hM hMlt hlt_k).le

/-- Every `β < α₀` satisfies `root (rows 1) β * ω ≤ α₀`. -/
theorem leastOutside_root_mul_omega_le (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {β : O} (hβ : β < leastOutsideIsoCore hR hn) :
    root (rows 1) β * ω ≤ leastOutsideIsoCore hR hn := by
  have L := rowOneLaws_N hR hn
  have hr_le : root (rows 1) β ≤ β := RnKappaIndex.root_le L β
  exact leastOutside_min1_mul_omega_le hR hn (min1_root_N hR hn β) (hr_le.trans_lt hβ)

/-- If `Min1 (rows 1) α₀`, then `α₀` is additively principal (`Ordinal.IsPrincipal (· + ·) α₀`). -/
theorem leastOutside_isPrincipal_add_of_min1 (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    (hmin : Min1 (rows 1) (leastOutsideIsoCore hR hn)) :
    Ordinal.IsPrincipal (· + ·) (leastOutsideIsoCore hR hn) := by
  set α₀ := leastOutsideIsoCore hR hn
  have hlim : IsLimitOfHardWalls rows α₀ :=
    (min1_iff_isLimitOfHardWalls_of_isSuccLimit hR hn (leastOutside_isSuccLimit hR hn)).1 hmin
  intro a b ha hb
  obtain ⟨H, haH, hHα, hHW⟩ := hlim.2 a ha
  have hHb_lt : H + b < α₀ := by
    by_contra hge
    push Not at hge
    let v := α₀ - H
    have hv_add : H + v = α₀ := Ordinal.add_sub_cancel_of_le hHα.le
    have hv_le_b : v ≤ b := (add_le_add_iff_left H).1 (hv_add.symm ▸ hge)
    have hα_core : α₀ ∈ IsoCoreN rows n := by
      rw [← hv_add]
      exact hardWall_add_mem_isoCoreN hR hn hHW
        (mem_isoCoreN_of_lt_leastOutside hR hn hHα)
        (mem_isoCoreN_of_lt_leastOutside hR hn (hv_le_b.trans_lt hb))
    exact leastOutsideIsoCore_not_mem hR hn hα_core
  exact ((add_le_add haH.le le_rfl).trans_lt hHb_lt)

/-- If `Min1 (rows 1) α₀`, then `IsoCoreN rows n` is completely disjoint from `[α₀, α₀ * ω)`. -/
theorem leastOutside_desert_mul_omega_of_min1 (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    (hmin : Min1 (rows 1) (leastOutsideIsoCore hR hn)) :
    ∀ β, leastOutsideIsoCore hR hn ≤ β → β < leastOutsideIsoCore hR hn * ω →
      β ∉ IsoCoreN rows n := by
  set α₀ := leastOutsideIsoCore hR hn
  have hprin : Ordinal.IsPrincipal (· + ·) α₀ := leastOutside_isPrincipal_add_of_min1 hR hn hmin
  have hα_pos : 0 < α₀ := (leastOutside_isSuccLimit hR hn).pos
  have hmul_eq : α₀ * ω = ⨆ k : ℕ, α₀ * (k : O) := by
    have hN := Ordinal.isNormal_mul_right hα_pos
    rw [← Ordinal.iSup_natCast]
    exact hN.map_iSup ⟨ω, by rintro _ ⟨k, rfl⟩; exact (Ordinal.natCast_lt_omega0 k).le⟩
  intro β hαβ hβlt hβ_core
  obtain ⟨U, hβU, hU⟩ := hβ_core
  -- Every element `u ∈ U` with `u < α₀` lies below some `γ < α₀`; shift all `u ∈ U` with `u ≥ α₀` down!
  -- Specifically, since `β ∈ [α₀, α₀ * ω)`, choose `K : ℕ` with `β < α₀ * (K + 1)`.
  -- Actually, shift EVERY `u ≥ α₀` in `U` by replacing `α₀` with a smaller `γ`? No: use `min1_shift_iff_N`
  -- to drop `U ∩ [α₀, ∞)` down by `α₀` (Wait: `u` in `U` might be `≥ α₀ * ω`!).
  -- Wait: if `U` has elements `≥ α₀ * ω`, `u - α₀ = u`! Let's check:
  -- For `x ≥ α₀`: `x = α₀ + (x - α₀)`. If `x > α₀`, `x - α₀ > 0`!
  -- Define `f x := if x < α₀ then x else if x = α₀ then ...` Wait: what if `α₀ ∈ U`?
  -- `α₀ ∉ IsoCoreN`, so `α₀ ∉ U`!
  have hα_not_U : α₀ ∉ U := fun h => leastOutsideIsoCore_not_mem hR hn ⟨U, h, hU⟩
  -- Let `γ` be an upper bound `< α₀` of `U_low := U.filter (· < α₀)`!
  -- Even simpler: let `W_low := { H < α₀ | HardWall rows H }`! Since `α₀` is a limit of hard walls,
  -- pick a hard wall `H < α₀` strictly above all `u ∈ U` with `u < α₀`!
  have hlim : IsLimitOfHardWalls rows α₀ :=
    (min1_iff_isLimitOfHardWalls_of_isSuccLimit hR hn (leastOutside_isSuccLimit hR hn)).1 hmin
  let Ulow := U.filter (· < α₀)
  have hlow_lt : ∀ u ∈ Ulow, u < α₀ := fun u hu => (Finset.mem_filter.mp hu).2
  obtain ⟨γ, hγ_lt, hγ_ge⟩ : ∃ γ < α₀, ∀ u ∈ Ulow, u ≤ γ := by
    by_cases hne : Ulow.Nonempty
    · exact ⟨Ulow.max' hne, hlow_lt _ (Finset.max'_mem Ulow hne),
        fun u hu => Finset.le_max' Ulow u hu⟩
    · refine ⟨0, hα_pos, fun u hu => absurd ⟨u, hu⟩ hne⟩
  obtain ⟨H, hγH, hHα, hHW⟩ := hlim.2 γ hγ_lt
  -- Define `f x := if x < α₀ then x else H + (x - α₀)`.
  -- Check that `f` is an `R_n`-covering of `U` AND `f β < β`!
  let f : O → O := fun x => if x < α₀ then x else H + (x - α₀)
  have hsub_pos : ∀ x ∈ U, α₀ ≤ x → 0 < x - α₀ := by
    intro x hxU hαx
    have hgt : α₀ < x := lt_of_le_of_ne hαx (fun h => hα_not_U (h ▸ hxU))
    by_contra h0
    have hEq : x - α₀ = 0 := le_antisymm (le_of_not_gt h0) zero_le
    have hcancel := Ordinal.add_sub_cancel_of_le hαx
    rw [hEq, add_zero] at hcancel
    exact hgt.ne hcancel
  have hf_cov : IsCoveringN rows n U f := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxlt : x < α₀
      · by_cases hylt : y < α₀
        · simp only [f, hxlt, hylt, ↓reduceIte]; exact hxy
        · simp only [f, hxlt, hylt, ↓reduceIte]
          have hxH : x < H := (hγ_ge x (Finset.mem_filter.mpr ⟨hx, hxlt⟩)).trans_lt hγH
          exact hxH.trans (by simpa using (add_lt_add_iff_left H).2 (hsub_pos y hy (not_lt.mp hylt)))
      · have hαx : α₀ ≤ x := not_lt.mp hxlt
        have hylt : ¬ y < α₀ := not_lt.mpr (hαx.trans hxy.le)
        simp only [f, hxlt, hylt, ↓reduceIte]
        have hsub_lt : x - α₀ < y - α₀ := by
          have h1 : α₀ + (x - α₀) < α₀ + (y - α₀) := by
            rw [Ordinal.add_sub_cancel_of_le hαx, Ordinal.add_sub_cancel_of_le (hαx.trans hxy.le)]
            exact hxy
          exact (add_lt_add_iff_left α₀).1 h1
        exact (add_lt_add_iff_left H).2 hsub_lt
    · intro x hx y hy k hk1 hkn hr
      have hxy : x ≤ y := rows_le_of_pres hR hkn hr
      by_cases hxlt : x < α₀
      · by_cases hylt : y < α₀
        · simp only [f, hxlt, hylt, ↓reduceIte]; exact hr
        · exfalso
          exact min1_not_rows_lt_N hR hn hmin hk1 hkn hxlt (not_lt.mp hylt) hr
      · have hαx : α₀ ≤ x := not_lt.mp hxlt
        have hylt : ¬ y < α₀ := not_lt.mpr (hαx.trans hxy)
        simp only [f, hxlt, hylt, ↓reduceIte]
        have hsub_le : x - α₀ ≤ y - α₀ := by
          have h1 : α₀ + (x - α₀) ≤ α₀ + (y - α₀) := by
            rw [Ordinal.add_sub_cancel_of_le hαx, Ordinal.add_sub_cancel_of_le (hαx.trans hxy)]
            exact hxy
          exact (add_le_add_iff_left α₀).1 h1
        have hr_sub : rows k (x - α₀) (y - α₀) :=
          (min1_shift_iff_N hR hn hmin (y - α₀) (x - α₀) (hsub_pos x hx hαx) hsub_le k hk1 hkn).1
            (by rwa [Ordinal.add_sub_cancel_of_le hαx, Ordinal.add_sub_cancel_of_le (hαx.trans hxy)])
        exact (shift_iff_N_all hR hn hHW hk1 hkn (x - α₀) (y - α₀)).2 hr_sub
  have hβ_le_fβ : β ≤ f β := hU f hf_cov β hβU
  have hβ_not_lt : ¬ β < α₀ := not_lt.mpr hαβ
  simp only [f, hβ_not_lt, ↓reduceIte] at hβ_le_fβ
  -- Show `H + (β - α₀) < β` because `β ∈ [α₀, α₀ * ω)` and `H < α₀` with `α₀` additively principal!
  rw [hmul_eq] at hβlt
  obtain ⟨K, hK⟩ := Ordinal.lt_iSup_iff.1 hβlt
  -- Write `β = α₀ + (β - α₀)`. Since `H < α₀`, `H + α₀ = α₀` (because `α₀` is additively principal!).
  -- Wait: if `β - α₀ < α₀`, then `H + (β - α₀) < α₀ ≤ β`!
  -- If `α₀ ≤ β - α₀`, we use `H + α₀ = α₀`! Wait: `H + (β - α₀) = β - α₀ < β` when `β < α₀ * ω`!
  have hH_absorb : H + α₀ = α₀ :=
    Ordinal.IsPrincipal.add_eq_right hprin hHα
  have hfβ_lt_β : H + (β - α₀) < β := by
    by_cases hsmall : β - α₀ < α₀
    · exact (hprin hHα hsmall).trans_le hαβ
    · have hge : α₀ ≤ β - α₀ := not_lt.mp hsmall
      have hEq1 : H + (β - α₀) = β - α₀ := by
        calc
          H + (β - α₀) = H + (α₀ + ((β - α₀) - α₀)) := by rw [Ordinal.add_sub_cancel_of_le hge]
          _ = (H + α₀) + ((β - α₀) - α₀) := (add_assoc _ _ _).symm
          _ = α₀ + ((β - α₀) - α₀) := by rw [hH_absorb]
          _ = β - α₀ := Ordinal.add_sub_cancel_of_le hge
      rw [hEq1]
      have hle : β - α₀ ≤ β := Ordinal.sub_le_self β α₀
      refine lt_of_le_of_ne hle ?_
      intro hEq
      have habs : α₀ + β = β := by
        calc
          α₀ + β = α₀ + (β - α₀) := by rw [hEq]
          _ = β := Ordinal.add_sub_cancel_of_le hαβ
      have hmul_le : ∀ m : ℕ, α₀ * (m : O) ≤ β := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have h1 : α₀ * ((m + 1 : ℕ) : O) = α₀ + α₀ * (m : O) := by
            have hcast : (1 : O) + (m : O) = ((m + 1 : ℕ) : O) := by
              rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
            calc
              α₀ * ((m + 1 : ℕ) : O) = α₀ * ((1 : O) + (m : O)) := by rw [hcast]
              _ = α₀ * 1 + α₀ * (m : O) := mul_add α₀ 1 _
              _ = α₀ + α₀ * (m : O) := by rw [mul_one]
          rw [h1]
          exact ((add_le_add_iff_left α₀).2 ihm).trans habs.le
      exact hK.not_ge (hmul_le K)
  exact hfβ_lt_β.not_ge hβ_le_fβ

/-- **Unconditional First-Gap Dichotomy for `IsoCoreN rows n` (`leastOutside_dichotomy`):**
Let `α₀ := leastOutsideIsoCore hR hn`. Without assuming `IsLimitOfHardWalls rows α₀`,
either:
1. `Min1 (rows 1) α₀`, in which case `IsLimitOfHardWalls rows α₀`, `Ordinal.IsPrincipal (· + ·) α₀`,
   and `IsoCoreN rows n` is completely disjoint from `[α₀, α₀ * ω)`; or
2. `¬ Min1 (rows 1) α₀`, in which case `r := root (rows 1) α₀` satisfies `r < α₀`,
   `r ∈ IsoCoreN rows n`, `Min1 (rows 1) r`, `r * ω ≤ α₀`, `r + α₀ = α₀`, and `rows 1 r α₀`. -/
theorem leastOutside_dichotomy (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    let α₀ := leastOutsideIsoCore hR hn
    (Min1 (rows 1) α₀ ∧ IsLimitOfHardWalls rows α₀ ∧ Ordinal.IsPrincipal (· + ·) α₀ ∧
      ∀ β, α₀ ≤ β → β < α₀ * ω → β ∉ IsoCoreN rows n) ∨
    (¬ Min1 (rows 1) α₀ ∧
      let r := root (rows 1) α₀
      r < α₀ ∧ r ∈ IsoCoreN rows n ∧ Min1 (rows 1) r ∧
      r * ω ≤ α₀ ∧ r + α₀ = α₀ ∧ rows 1 r α₀) := by
  intro α₀
  by_cases hmin : Min1 (rows 1) α₀
  · left
    exact ⟨hmin,
      (min1_iff_isLimitOfHardWalls_of_isSuccLimit hR hn (leastOutside_isSuccLimit hR hn)).1 hmin,
      leastOutside_isPrincipal_add_of_min1 hR hn hmin,
      leastOutside_desert_mul_omega_of_min1 hR hn hmin⟩
  · right
    have L := rowOneLaws_N hR hn
    set r := root (rows 1) α₀
    have hr_rel : rows 1 r α₀ := root_mem L α₀
    have hr_le : r ≤ α₀ := RnKappaIndex.root_le L α₀
    have hr_min1 : Min1 (rows 1) r := min1_root_N hR hn α₀
    have hr_lt : r < α₀ := lt_of_le_of_ne hr_le (fun h => hmin (h ▸ hr_min1))
    have hr_core : r ∈ IsoCoreN rows n := mem_isoCoreN_of_lt_leastOutside hR hn hr_lt
    have hr_mul : r * ω ≤ α₀ := leastOutside_min1_mul_omega_le hR hn hr_min1 hr_lt
    have hr_abs : r + α₀ = α₀ := by
      -- Since `r * ω ≤ α₀`, `r + α₀ = r + (r * ω + (α₀ - r * ω)) = (r + r * ω) + ... = α₀`.
      have hrω : r + r * ω = r * ω := by
        calc
          r + r * ω = r * 1 + r * ω := by rw [mul_one]
          _ = r * (1 + ω) := (mul_add r 1 ω).symm
          _ = r * ω := by simp
      calc
        r + α₀ = r + (r * ω + (α₀ - r * ω)) := by rw [Ordinal.add_sub_cancel_of_le hr_mul]
        _ = (r + r * ω) + (α₀ - r * ω) := (add_assoc _ _ _).symm
        _ = r * ω + (α₀ - r * ω) := by rw [hrω]
        _ = α₀ := Ordinal.add_sub_cancel_of_le hr_mul
    exact ⟨hmin, hr_lt, hr_core, hr_min1, hr_mul, hr_abs, hr_rel⟩

end FirstGap

/-! ### 4. Concrete `WALLS3` (`n = 3`) 3-Isominimal Realization at `T * ω` -/

section Walls3Concrete

private lemma mul_omega_eq_iSup_local {H : O} (hH0 : 0 < H) :
    H * ω = ⨆ n : ℕ, H * (n : O) := by
  have hN := Ordinal.isNormal_mul_right hH0
  rw [← Ordinal.iSup_natCast]
  exact hN.map_iSup ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩

/-- **Concrete `3`-isominimal quadruple at `T * ω` (`walls3_mul_omega_quadruple_isominimal`):**
For any pure `R₃` presentation and least proper row-3 pair `(a₀, T)`, the 4-point set
`{T * ω, T * ω + a₀, T * (ω + 1), T * (ω + 1) + 1}` is unconditionally `3`-isominimal.
Consequently `T * ω`, `T * ω + a₀`, `T * (ω + 1)`, and `T * (ω + 1) + 1` all belong to
`IsoCoreN R 3`. -/
theorem walls3_mul_omega_quadruple_isominimal {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    (hmin_a : ∀ a < a₀, ¬ R 3 a T) :
    IsominimalN R 3 ({T * ω, T * ω + a₀, T * (ω + 1), T * (ω + 1) + 1} : Finset O) := by
  have hl : 1 ≤ 3 := by decide
  obtain ⟨ha0, hTW, _⟩ := first_proper_rowN_pair_isominimal (n := 3) (by decide) hR hT ha hr hmin_a
  have hTpos : 0 < T := ha0.trans ha
  have hTω_min1 : Min1 (R 1) (T * ω) := min1_mul_omega_N hR hl hTW hTpos
  have hmul1 : T * (ω + 1) = T * ω + T := by rw [mul_add, mul_one]
  have hpos_pkg := walls3_mul_omega_add_one_succ_pos hR hT ha hr
  have hreach : R 1 (T * ω) (T * (ω + 1) + 1) := by
    have ⟨_, _, hroot, hIsLh⟩ := hpos_pkg
    exact hIsLh.1
  have hR3_shift : R 3 (T * ω + a₀) (T * (ω + 1)) := by
    rw [hmul1]
    exact (min1_shift_iff_N hR hl hTω_min1 T a₀ ha0 ha.le 3 (by decide) (by decide)).2 hr
  set U : Finset O := {T * ω, T * ω + a₀, T * (ω + 1), T * (ω + 1) + 1}
  have hm0 : T * ω ∈ U := by simp [U]
  have hm1 : T * ω + a₀ ∈ U := by simp [U]
  have hm2 : T * (ω + 1) ∈ U := by simp [U]
  have hm3 : T * (ω + 1) + 1 ∈ U := by simp [U]
  have h01 : T * ω < T * ω + a₀ := by simpa using (add_lt_add_iff_left (T * ω)).2 ha0
  have h12 : T * ω + a₀ < T * (ω + 1) := by rw [hmul1]; exact (add_lt_add_iff_left (T * ω)).2 ha
  have h23 : T * (ω + 1) < T * (ω + 1) + 1 := lt_add_one _
  intro f hf
  set x0 := f (T * ω)
  set x1 := f (T * ω + a₀)
  set x2 := f (T * (ω + 1))
  set x3 := f (T * (ω + 1) + 1)
  have hx01 : x0 < x1 := hf.1 _ hm0 _ hm1 h01
  have hx12 : x1 < x2 := hf.1 _ hm1 _ hm2 h12
  have hx23 : x2 < x3 := hf.1 _ hm2 _ hm3 h23
  have hR1_03 : R 1 x0 x3 := hf.2 _ hm0 _ hm3 1 le_rfl (by decide) hreach
  have hR3_12 : R 3 x1 x2 := hf.2 _ hm1 _ hm2 3 (by decide) le_rfl hR3_shift
  -- Step 1: `T * ω ≤ x2`.
  have hx2_ge_Tω : T * ω ≤ x2 := by
    by_contra hlt
    push Not at hlt
    rw [mul_omega_eq_iSup_local hTpos] at hlt
    obtain ⟨K₀, hK₀⟩ := Ordinal.lt_iSup_iff.1 hlt
    let P : ℕ → Prop := fun k => x2 ≤ T * (k : O)
    have hPex : ∃ k, P k := ⟨K₀, hK₀.le⟩
    let K := Nat.find hPex
    have hK_le : x2 ≤ T * (K : O) := Nat.find_spec hPex
    cases hK : K with
    | zero =>
      have hx20 : x2 = 0 := le_antisymm (by simpa [hK] using hK_le) zero_le
      exact not_lt_of_ge (hx20 ▸ zero_le) (hx01.trans hx12)
    | succ j =>
      have hj_lt : T * (j : O) < x2 := not_le.1 (Nat.find_min hPex (by omega : j < K))
      have hKj_eq : T * (K : O) = T * (j : O) + T := by
        rw [hK, Nat.cast_succ, mul_add, mul_one]
      rcases hK_le.eq_or_lt with heq | hstrict
      · have hW : HardWall R x2 := by
          rw [heq]; exact hardWall_mul_nat hR hl hTW K
        exact hW x0 (hx01.trans hx12).le x3 hx23 hR1_03
      · rw [hKj_eq] at hstrict
        by_cases hx1_le : x1 ≤ T * (j : O)
        · exact wall_not_rows_N (hardWall_mul_nat hR hl hTW j) hR hl (by decide) (by decide)
            hx1_le hj_lt hR3_12
        · have hx1_gt : T * (j : O) < x1 := not_le.1 hx1_le
          let u1 := x1 - T * (j : O)
          let u2 := x2 - T * (j : O)
          have hu12 : u1 < u2 := by
            have h1 : T * (j : O) + u1 < T * (j : O) + u2 := by
              rw [Ordinal.add_sub_cancel_of_le hx1_gt.le, Ordinal.add_sub_cancel_of_le hj_lt.le]
              exact hx12
            exact (add_lt_add_iff_left _).1 h1
          have hu2_lt : u2 < T := by
            have h1 : T * (j : O) + u2 < T * (j : O) + T := by
              rwa [Ordinal.add_sub_cancel_of_le hj_lt.le]
            exact (add_lt_add_iff_left _).1 h1
          have hR3_u : R 3 u1 u2 :=
            (shift_iff_N hR hl (hardWall_mul_nat hR hl hTW j) u2 u1 hu12.le 3 (by decide) (by decide)).1
              (by rwa [Ordinal.add_sub_cancel_of_le hx1_gt.le, Ordinal.add_sub_cancel_of_le hj_lt.le])
          exact not_le_of_gt hu2_lt (hT u1 u2 hu12 hR3_u)
  -- Step 2: `T * ω ≤ x0` (by `Min1 (R 1) (T * ω)` and `R 1 x0 x3`).
  have hx0_ge : T * ω ≤ x0 := by
    by_contra hlt
    push Not at hlt
    exact min1_not_rows_lt_N hR hl hTω_min1 le_rfl (by decide) hlt (hx2_ge_Tω.trans hx23.le) hR1_03
  -- Step 3: `T * ω + a₀ ≤ x1` and `T * (ω + 1) ≤ x2` (by `min1_shift_iff_N` at `T * ω`).
  have hx1_gt : T * ω < x1 := hx0_ge.trans_lt hx01
  have hx2_gt : T * ω < x2 := hx1_gt.trans hx12
  let u1 := x1 - T * ω
  let u2 := x2 - T * ω
  have hu1_pos : 0 < u1 := by
    by_contra h0
    have hEq : u1 = 0 := le_antisymm (le_of_not_gt h0) zero_le
    have hc := Ordinal.add_sub_cancel_of_le hx1_gt.le
    rw [show x1 - T * ω = 0 from hEq, add_zero] at hc
    exact hx1_gt.ne hc
  have hu12 : u1 < u2 := by
    have h1 : T * ω + u1 < T * ω + u2 := by
      rw [Ordinal.add_sub_cancel_of_le hx1_gt.le, Ordinal.add_sub_cancel_of_le hx2_gt.le]
      exact hx12
    exact (add_lt_add_iff_left _).1 h1
  have hR3_u : R 3 u1 u2 :=
    (min1_shift_iff_N hR hl hTω_min1 u2 u1 hu1_pos hu12.le 3 (by decide) (by decide)).1
      (by rwa [Ordinal.add_sub_cancel_of_le hx1_gt.le, Ordinal.add_sub_cancel_of_le hx2_gt.le])
  have hu2_ge : T ≤ u2 := hT u1 u2 hu12 hR3_u
  have hu1_ge : a₀ ≤ u1 := by
    rcases hu2_ge.lt_or_eq with hTlt | hTeq
    · by_contra hlt
      push Not at hlt
      exact wall_not_rows_N hTW hR hl (by decide) (by decide) (hlt.trans ha).le hTlt hR3_u
    · by_contra hlt
      push Not at hlt
      exact hmin_a u1 hlt (hTeq ▸ hR3_u)
  have hx1_ge : T * ω + a₀ ≤ x1 := by
    calc
      T * ω + a₀ ≤ T * ω + u1 := (add_le_add_iff_left _).2 hu1_ge
      _ = x1 := Ordinal.add_sub_cancel_of_le hx1_gt.le
  have hx2_ge : T * (ω + 1) ≤ x2 := by
    rw [hmul1]
    calc
      T * ω + T ≤ T * ω + u2 := (add_le_add_iff_left _).2 hu2_ge
      _ = x2 := Ordinal.add_sub_cancel_of_le hx2_gt.le
  -- Step 4: `T * (ω + 1) + 1 ≤ x3`.
  have hx3_ge : T * (ω + 1) + 1 ≤ x3 := Order.add_one_le_of_lt (hx2_ge.trans_lt hx23)
  intro x hx
  simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hx0_ge
  · exact hx1_ge
  · exact hx2_ge
  · exact hx3_ge

/-- Combining `walls3_mul_omega_quadruple_isominimal` with `min1_mul_nat_add_mem_isoCoreN`:
`T * ω`, `T * ω + a₀`, `T * (ω + 1)`, `T * (ω + 1) + 1`, and `T * ω * (k + 1) + u`
(for every `k : ℕ` and every `u ∈ IsoCoreN R 3`) all lie in `IsoCoreN R 3`. -/
theorem walls3_mul_omega_wave_mem_isoCoreN {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    (hmin_a : ∀ a < a₀, ¬ R 3 a T) :
    T * ω ∈ IsoCoreN R 3 ∧
    T * ω + a₀ ∈ IsoCoreN R 3 ∧
    T * (ω + 1) ∈ IsoCoreN R 3 ∧
    T * (ω + 1) + 1 ∈ IsoCoreN R 3 ∧
    (∀ k : ℕ, ∀ u ∈ IsoCoreN R 3, T * ω * ((k + 1 : ℕ) : O) + u ∈ IsoCoreN R 3) := by
  have hQ := walls3_mul_omega_quadruple_isominimal hR hT ha hr hmin_a
  have hTω_core : T * ω ∈ IsoCoreN R 3 := ⟨_, by simp, hQ⟩
  have ha0 : 0 < a₀ := (first_proper_rowN_pair_isominimal (n := 3) (by decide) hR hT ha hr hmin_a).1
  have hTW : HardWall R T := (first_proper_rowN_pair_isominimal (n := 3) (by decide) hR hT ha hr hmin_a).2.1
  have hTω_min1 : Min1 (R 1) (T * ω) := min1_mul_omega_N hR (by decide) hTW (ha0.trans ha)
  exact ⟨hTω_core, ⟨_, by simp, hQ⟩, ⟨_, by simp, hQ⟩, ⟨_, by simp, hQ⟩,
    fun k u hu => min1_mul_nat_add_mem_isoCoreN hR (by decide) hTω_min1 hTω_core hu k⟩

end Walls3Concrete

/-! ### 5. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmegaSqPlus2 : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaPlusOmega : NONote := ⟨ONote.oadd nOmega.val 1 nOmega.val, by decide⟩
private def nOmegaPowOmegaPlusOmegaPlus1 : NONote :=
  ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩

theorem r1calc_walls3_isocore_checks :
    endpoint nOmega.val = nOmegaPlus1.val ∧
    endpoint nOmegaSq.val = nOmegaSqPlus2.val ∧
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaPlusOmegaPlus1.val ∧
    intervalCheck nOmega nOmegaPlus1 = true ∧
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOmega = true := by
  decide

end R1CalcChecks

#print axioms zero_mem_isoCoreN
#print axioms succ_mem_isoCoreN
#print axioms add_nat_mem_isoCoreN
#print axioms root_mono
#print axioms root_mem_isoCoreN
#print axioms min1_shift_isominimalN
#print axioms min1_add_mem_isoCoreN
#print axioms min1_mul_nat_mem_isoCoreN
#print axioms min1_mul_nat_add_mem_isoCoreN
#print axioms hardWall_add_mem_isoCoreN
#print axioms hardWall_add_one_N
#print axioms min1_iff_isLimitOfHardWalls_of_isSuccLimit
#print axioms leastOutside_isSuccLimit
#print axioms leastOutside_min1_add_lt
#print axioms leastOutside_min1_mul_omega_le
#print axioms leastOutside_root_mul_omega_le
#print axioms leastOutside_isPrincipal_add_of_min1
#print axioms leastOutside_desert_mul_omega_of_min1
#print axioms leastOutside_dichotomy
#print axioms walls3_mul_omega_quadruple_isominimal
#print axioms walls3_mul_omega_wave_mem_isoCoreN
#print axioms r1calc_walls3_isocore_checks

end LogicUnity.CrossRepo.Walls3IsoCoreClosure
