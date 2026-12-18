import LogicUnity.CrossRepo.Walls3CaseBElimination
import LogicUnity.CrossRepo.Walls3IsoCoreClosure
import LogicUnity.CrossRepo.Walls3MaxIsoCoreLift
import LogicUnity.CrossRepo.Walls3IsoCoreTruncation
import R1Calculator.Correctness

/-!
# Walls3LeastMin1Reach: Universal `IsLeastMin1Reach` Operator Theory, Exact `IsLh` & Strict Monotonicity on `PosMinSet`/`MaxIsoCoreN`, and Full `Min1`-Reach Reflection & Jump-Iteration Closure

Advances `ROADMAP.md` Queue 2 (`WALLS3`, `HardWallConverseN 3`, components 1, 3, 6, 9)
unconditionally in every pure `R_level` presentation (`presents (· ≤ level) false rows`,
`1 ≤ level`), with zero `sorry`, zero `native_decide`, and standard axioms
`[propext, Classical.choice, Quot.sound]` only.

## Main results

1. **`IsLeastMin1Reach` Existence, Uniqueness, Hard-Wall Absorption & Additive Principality (Section 1):**
   Define `IsLeastMin1Reach rows r M` to mean `M` is the least `Min1 (rows 1)` ordinal satisfying
   `rows 1 M (M + r)`. For every `1 ≤ level` and every `0 < r`:
   - `isLeastMin1Reach_unique` & `exists_isLeastMin1Reach_of_witness`: uniqueness and existence
     from any `Min1`-reach witness.
   - `isLeastMin1Reach_pos`, `isLeastMin1Reach_isSuccLimit`, `isLeastMin1Reach_isLimitOfHardWalls`:
     `M` is a positive limit of hard walls.
   - `isLeastMin1Reach_hardWall_absorb`: for **every** hard wall `H < M`, **`H + M = M`**.
   - `isLeastMin1Reach_isPrincipal_add`: **`Ordinal.IsPrincipal (· + ·) M`** unconditionally.
   - `isLeastMin1Reach_hardWall_mul_omega_le`: for every hard wall `H < r` (in particular
     `r = H + 1`), **`H < M`** and **`H * ω ≤ M`**.

2. **Exact `IsLh`, `PosMinSet`/`MaxIsoCoreN` Lifting, Reach-Spectrum Dichotomy & Strict Monotonicity (Section 2):**
   For every `1 ≤ level` and every `0 < r` with `r ∈ PosMinSet rows level`:
   - `isLeastMin1Reach_posMinSet`: `IsLeastMin1Reach rows r M` implies `M + r ∈ PosMinSet rows level`,
     `HardWall rows (M + r)`, **`IsLh (rows 1) M (M + r)`**, and **`root (rows 1) (M + r) = M`**.
   - `isLeastMin1Reach_maxIsoCoreN`: if moreover `r ∈ MaxIsoCoreN rows level`, then
     `M ∈ IsoCoreN rows level`, `M + r ∈ MaxIsoCoreN rows level`, and
     `∀ u ∈ IsoCoreN rows level, M + u ∈ IsoCoreN rows level`.
   - `min1_reach_spectrum_dichotomy`: for any `Min1 (rows 1) M` with `rows 1 M (M + r)`, either
     `IsLh (rows 1) M (M + r) ∧ M + r ∈ PosMinSet rows level`, or there exists `M₀ < M` with
     `IsLeastMin1Reach rows r M₀`, `IsLh (rows 1) M₀ (M₀ + r)`, `M₀ + r ∈ PosMinSet rows level`,
     and `M₀ + r < M`.
   - `isLeastMin1Reach_strictMono_posMinSet`: for `0 < r₁ < r₂` with `r₁ ∈ PosMinSet rows level`,
     `IsLeastMin1Reach rows r₁ M₁` and `IsLeastMin1Reach rows r₂ M₂` force **`M₁ + r₁ < M₂`**
     (strict component-disjoint monotonicity `M₁ < M₁ + r₁ < M₂ < M₂ + r₂`).

3. **Universal `Min1`-Reach Reflection & Jump-Iteration Closure at `δ := prevWallSup rows H₀` (Section 3):**
   At any `IsLeastNonPosWall rows level H₀` (`1 ≤ level`) with `δ := prevWallSup rows H₀`:
   - `leastNonPosWall_sup_leastMin1Reach_lt`: for **every** positive hard wall `r < δ`, the unique
     `M` with `IsLeastMin1Reach rows r M` exists and satisfies `M < δ`, `M + r < δ`,
     `M + r ∈ PosMinSet rows level`, `HardWall rows (M + r)`, `IsLh (rows 1) M (M + r)`, and
     `Ordinal.IsPrincipal (· + ·) M`.
   - `leastNonPosWall_sup_reach_reflection`: for **every** ordinal `r < δ`,
     `∃ M < δ, Min1 (rows 1) M ∧ rows 1 M (M + r)`.
   - `leastNonPosWall_sup_closed_hardWall_jump` & `leastNonPosWall_sup_closed_iterJump`: defining
     `nextReachWall rows H` as the `M + (H + 1)` jump at `IsLeastMin1Reach rows (H + 1) M`, every
     hard wall `H < δ` has all finite iterates `nextReachWall rows^[k] H < δ` in `PosMinSet rows level`
     with `(nextReachWall rows^[k] H) * ω < nextReachWall rows^[k + 1] H`.
   - `walls3_leastNonPosWall_iterJump_from_T`: concrete pure-`R_3` instantiation starting at the
     first proper `R 3`-target `T`.

4. **Universal `MaxIsoCoreN` Closure at Branch-1 `IsLeastOutsideIsoCore rows level α₀` (Section 4):**
   - `leastOutside_branch1_leastMin1Reach_lt`: for any Branch-1 `IsLeastOutsideIsoCore rows level α₀`
     (`Min1 (rows 1) α₀`) and any `r ∈ MaxIsoCoreN rows level` with `0 < r` and `rows 1 α₀ (α₀ + r)`,
     there exists `M < α₀` with `IsLeastMin1Reach rows r M`, `M ∈ IsoCoreN rows level`,
     `M + r ∈ MaxIsoCoreN rows level`, `M + r < α₀`, and `IsLh (rows 1) M (M + r)`.
   - `leastOutside_branch1_absorbing_closed_iterJump`: if `∀ r < α₀, rows 1 α₀ (α₀ + r)`, then
     every `H ∈ MaxIsoCoreN rows level` with `H < α₀` has all finite iterates
     `nextReachWall rows^[k] H ∈ MaxIsoCoreN rows level` strictly below `α₀`.

5. **`R1Calculator` `< ε₀` Verification (`by decide`, Section 5).**
-/

namespace LogicUnity.CrossRepo.Walls3LeastMin1Reach

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3Min1ShiftBarrier
open LogicUnity.CrossRepo.Walls3CaseBElimination
open LogicUnity.CrossRepo.Walls3IsoCoreClosure
open LogicUnity.CrossRepo.Walls3MaxIsoCoreLift
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. `IsLeastMin1Reach`: Definition, Existence, Uniqueness, Absorption & Principality -/

section LeastMin1ReachDef

variable {level : ℕ} {rows : Rows}

/-- `M` is the least `Min1 (rows 1)` ordinal such that `rows 1 M (M + r)`. -/
def IsLeastMin1Reach (rows : Rows) (r M : O) : Prop :=
  Min1 (rows 1) M ∧
  rows 1 M (M + r) ∧
  ∀ M' < M, Min1 (rows 1) M' → ¬ rows 1 M' (M' + r)

theorem isLeastMin1Reach_unique {r M₁ M₂ : O}
    (h₁ : IsLeastMin1Reach rows r M₁) (h₂ : IsLeastMin1Reach rows r M₂) :
    M₁ = M₂ := by
  rcases lt_trichotomy M₁ M₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (h₂.2.2 M₁ hlt h₁.1)
  · rfl
  · exact absurd h₂.2.1 (h₁.2.2 M₂ hgt h₂.1)

/-- Existence of `IsLeastMin1Reach rows r M₀` from any `Min1`-reach witness `M`, with `M₀ ≤ M`. -/
theorem exists_isLeastMin1Reach_of_witness {r M : O}
    (hM_min1 : Min1 (rows 1) M) (hM_reach : rows 1 M (M + r)) :
    ∃ M₀ ≤ M, IsLeastMin1Reach rows r M₀ := by
  let S : Set O := { x : O | Min1 (rows 1) x ∧ rows 1 x (x + r) }
  have hne : S.Nonempty := ⟨M, hM_min1, hM_reach⟩
  let M₀ : O := sInf S
  have hM₀_mem : M₀ ∈ S := csInf_mem hne
  have hM₀_le : M₀ ≤ M := csInf_le (OrderBot.bddBelow S) ⟨hM_min1, hM_reach⟩
  refine ⟨M₀, hM₀_le, hM₀_mem.1, hM₀_mem.2, ?_⟩
  intro M' hM'_lt hM'_min1 hM'_reach
  exact not_lt_of_ge (csInf_le (OrderBot.bddBelow S) ⟨hM'_min1, hM'_reach⟩) hM'_lt

theorem isLeastMin1Reach_pos
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {r M : O} (hr0 : 0 < r) (hL : IsLeastMin1Reach rows r M) :
    0 < M := by
  by_contra h0
  have hM0 : M = 0 := le_antisymm (not_lt.mp h0) (zero_le : 0 ≤ M)
  subst hM0
  have h1 := hL.2.1
  rw [zero_add] at h1
  exact hr0.ne' (eq_zero_of_rows_zero hR hl le_rfl hl h1)

theorem isLeastMin1Reach_isSuccLimit
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {r M : O} (hr0 : 0 < r) (hL : IsLeastMin1Reach rows r M) :
    Order.IsSuccLimit M :=
  strict_row_source_isLimit hR (by omega : 0 < 1) hl (lt_add_of_pos_right M hr0) hL.2.1

theorem isLeastMin1Reach_isLimitOfHardWalls
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {r M : O} (hr0 : 0 < r) (hL : IsLeastMin1Reach rows r M) :
    IsLimitOfHardWalls rows M :=
  (min1_iff_isLimitOfHardWalls_of_isSuccLimit hR hl
    (isLeastMin1Reach_isSuccLimit hR hl hr0 hL)).mp hL.1

/-- **Universal Hard-Wall Absorption at `IsLeastMin1Reach`:**
If `IsLeastMin1Reach rows r M`, then every hard wall `H < M` satisfies `H + M = M`. -/
theorem isLeastMin1Reach_hardWall_absorb
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {r M H : O} (hL : IsLeastMin1Reach rows r M)
    (hH : HardWall rows H) (hHM : H < M) :
    H + M = M := by
  by_contra hne
  have hM_le : M ≤ H + M := le_add_self
  have hsub_lt : M - H < M := by
    by_contra hge
    have hle : M ≤ M - H := not_lt.mp hge
    have h1 : H + M ≤ H + (M - H) := add_le_add_right hle H
    rw [Ordinal.add_sub_cancel_of_le hHM.le] at h1
    exact hne (le_antisymm h1 hM_le)
  set β : O := M - H
  have hHβ : H + β = M := Ordinal.add_sub_cancel_of_le hHM.le
  have hβ_pos : 0 < β := lt_of_le_of_ne (zero_le : 0 ≤ β) fun h0 => by
    rw [← h0, add_zero] at hHβ; exact hHM.ne hHβ
  have hβ_min1 : Min1 (rows 1) β := by
    intro u hu hru
    have hHu_lt : H + u < M := by
      rw [← hHβ]; exact add_lt_add_right hu H
    have hHru : rows 1 (H + u) M := by
      rw [← hHβ]
      exact (shift_iff_N hR hl hH β u hu.le 1 le_rfl hl).2 hru
    exact hL.1 (H + u) hHu_lt hHru
  have hβ_reach : rows 1 β (β + r) := by
    have h1 : rows 1 (H + β) (H + (β + r)) := by
      rw [← add_assoc, hHβ]; exact hL.2.1
    exact (shift_iff_N hR hl hH (β + r) β (le_self_add) 1 le_rfl hl).1 h1
  exact hL.2.2 β hsub_lt hβ_min1 hβ_reach

/-- **Universal Additive Principality of `IsLeastMin1Reach`:**
If `0 < r` and `IsLeastMin1Reach rows r M`, then `M` is additively principal (`ω^γ` for some `γ > 0`). -/
theorem isLeastMin1Reach_isPrincipal_add
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {r M : O} (hr0 : 0 < r) (hL : IsLeastMin1Reach rows r M) :
    Ordinal.IsPrincipal (· + ·) M := by
  have hLim := isLeastMin1Reach_isLimitOfHardWalls hR hl hr0 hL
  intro a b ha hb
  obtain ⟨H, haH, hHM, hH_wall⟩ := hLim.2 a ha
  have h1 : a + b < H + M := (add_lt_add_right hb a).trans_le (add_le_add_left haH.le M)
  rwa [isLeastMin1Reach_hardWall_absorb hR hl hL hH_wall hHM] at h1

/-- **Hard-Wall Jump Lower Bound:**
If `HardWall rows H`, `H < r`, and `IsLeastMin1Reach rows r M`, then `H < M` and `H * ω ≤ M`. -/
theorem isLeastMin1Reach_hardWall_mul_omega_le
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H r M : O} (hH : HardWall rows H) (hHr : H < r)
    (hL : IsLeastMin1Reach rows r M) :
    H < M ∧ H * ω ≤ M := by
  have hr0 : 0 < r := (zero_le : 0 ≤ H).trans_lt hHr
  have hHM : H < M := by
    by_contra hle
    have hMH : M ≤ H := not_lt.mp hle
    have hH_lt : H < M + r := hHr.trans_le le_add_self
    exact hH M hMH (M + r) hH_lt hL.2.1
  have hP := isLeastMin1Reach_isPrincipal_add hR hl hr0 hL
  have hMul : ∀ n : ℕ, H * (n : O) < M := by
    intro n
    induction n with
    | zero => simpa using isLeastMin1Reach_pos hR hl hr0 hL
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one]
      exact hP ih hHM
  have hMul_le : H * ω ≤ M := by
    rcases eq_zero_or_pos H with rfl | hH0
    · simp
    · rw [← Ordinal.iSup_natCast, (Ordinal.isNormal_mul_right hH0).map_iSup
        ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩]
      exact Ordinal.iSup_le fun n => (hMul n).le
  exact ⟨hHM, hMul_le⟩

end LeastMin1ReachDef

/-! ### 2. Exact `IsLh`, `PosMinSet`/`MaxIsoCoreN` Lifting, Dichotomy & Strict Monotonicity -/

section PosMinAndIsoCore

variable {level : ℕ} {rows : Rows}

/-- **Exact `IsLh` and `PosMinSet` lifting at `IsLeastMin1Reach`:**
If `0 < r`, `r ∈ PosMinSet rows level`, and `IsLeastMin1Reach rows r M`, then:
1. `M + r ∈ PosMinSet rows level`,
2. `HardWall rows (M + r)`,
3. `IsLh (rows 1) M (M + r)` (the greatest `rows 1`-reach of `M` is exact!),
4. `root (rows 1) (M + r) = M`. -/
theorem isLeastMin1Reach_posMinSet
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {r M : O} (hr0 : 0 < r) (hr_pos : r ∈ PosMinSet rows level)
    (hL : IsLeastMin1Reach rows r M) :
    M + r ∈ PosMinSet rows level ∧
    HardWall rows (M + r) ∧
    IsLh (rows 1) M (M + r) ∧
    root (rows 1) (M + r) = M := by
  have hMr_pos : M + r ∈ PosMinSet rows level :=
    least_min1_reach_posMinSet hR hl hL.1 hr0 hL.2.1 hL.2.2 hr_pos
  have hMr_wall : HardWall rows (M + r) :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level hMr_pos)
  have hLh : IsLh (rows 1) M (M + r) := by
    refine ⟨hL.2.1, ?_⟩
    intro y hy
    by_contra hgt
    exact hMr_wall M le_self_add y (lt_of_not_ge hgt) hy
  have hroot : root (rows 1) (M + r) = M := by
    have L := rowOneLaws_N hR hl
    have hle : root (rows 1) (M + r) ≤ M := RnKappaIndex.root_le_of hL.2.1
    rcases hle.eq_or_lt with heq | hlt
    · exact heq
    · exfalso
      have hrm : rows 1 (root (rows 1) (M + r)) (M + r) := root_mem L (M + r)
      have hrM : rows 1 (root (rows 1) (M + r)) M :=
        Proofs.N61.rowOne_between hR hl hlt.le le_self_add hrm
      exact hL.1 (root (rows 1) (M + r)) hlt hrM
  exact ⟨hMr_pos, hMr_wall, hLh, hroot⟩

/-- **`MaxIsoCoreN` and `IsoCoreN` lifting at `IsLeastMin1Reach`:**
If `0 < r`, `r ∈ MaxIsoCoreN rows level`, and `IsLeastMin1Reach rows r M`, then
`M ∈ IsoCoreN rows level`, `M + r ∈ MaxIsoCoreN rows level`, and
`∀ u ∈ IsoCoreN rows level, M + u ∈ IsoCoreN rows level`. -/
theorem isLeastMin1Reach_maxIsoCoreN
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {r M : O} (hr0 : 0 < r) (hr_max : r ∈ MaxIsoCoreN rows level)
    (hL : IsLeastMin1Reach rows r M) :
    M ∈ IsoCoreN rows level ∧
    M + r ∈ MaxIsoCoreN rows level ∧
    ∀ u ∈ IsoCoreN rows level, M + u ∈ IsoCoreN rows level := by
  obtain ⟨U, hU, hIso, hmax⟩ := hr_max
  have hres := least_min1_reach_isominimalN hR hl hU hIso hL.1
    (hmax.symm ▸ hr0) (hmax.symm ▸ hL.2.1) (fun M' hlt hM1 => hmax.symm ▸ hL.2.2 M' hlt hM1)
  set W : Finset O := insert M ((U.erase 0).image (M + ·))
  have hW_ne : W.Nonempty := ⟨M, Finset.mem_insert_self M _⟩
  have hr_erase : r ∈ U.erase 0 := Finset.mem_erase.2 ⟨hr0.ne', hmax ▸ Finset.max'_mem U hU⟩
  have hMr_mem : M + r ∈ W :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem (M + ·) hr_erase)
  have hW_max : W.max' hW_ne = M + r := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_img
      · exact le_self_add
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx_img
        have hu_le : u ≤ r := hmax ▸ Finset.le_max' U u (Finset.mem_of_mem_erase hu)
        exact add_le_add_right hu_le M
    · exact Finset.le_max' W (M + r) hMr_mem
  have hM_iso : M ∈ IsoCoreN rows level := hres.2.1
  have hMr_max : M + r ∈ MaxIsoCoreN rows level := ⟨W, hW_ne, hres.1, hW_max⟩
  refine ⟨hM_iso, hMr_max, fun u hu => min1_add_mem_isoCoreN hR hl hL.1 hM_iso hu⟩

/-- **Exact Reach-Spectrum Dichotomy for `PosMinSet`:**
If `Min1 (rows 1) M`, `0 < r`, `r ∈ PosMinSet rows level`, and `rows 1 M (M + r)`, then either
`IsLeastMin1Reach rows r M` (in which case `IsLh (rows 1) M (M + r)` and `M + r ∈ PosMinSet`),
or there exists `M₀ < M` with `IsLeastMin1Reach rows r M₀`, `IsLh (rows 1) M₀ (M₀ + r)`,
`M₀ + r ∈ PosMinSet rows level`, and `M₀ + r < M`. -/
theorem min1_reach_spectrum_dichotomy
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {r M : O} (hr0 : 0 < r) (hr_pos : r ∈ PosMinSet rows level)
    (hM_min1 : Min1 (rows 1) M) (hM_reach : rows 1 M (M + r)) :
    (IsLeastMin1Reach rows r M ∧ IsLh (rows 1) M (M + r) ∧ M + r ∈ PosMinSet rows level) ∨
    (∃ M₀ < M, IsLeastMin1Reach rows r M₀ ∧ IsLh (rows 1) M₀ (M₀ + r) ∧
      M₀ + r ∈ PosMinSet rows level ∧ M₀ + r < M) := by
  obtain ⟨M₀, hM₀_le, hL₀⟩ := exists_isLeastMin1Reach_of_witness hM_min1 hM_reach
  have hP₀ := isLeastMin1Reach_posMinSet hR hl hr0 hr_pos hL₀
  rcases hM₀_le.eq_or_lt with rfl | hlt
  · exact Or.inl ⟨hL₀, hP₀.2.2.1, hP₀.1⟩
  · right
    have hM₀r_lt : M₀ + r < M := by
      by_contra hge
      have hM_le : M ≤ M₀ + r := not_lt.mp hge
      have h1 : rows 1 M₀ M := Proofs.N61.rowOne_between hR hl hlt.le hM_le hL₀.2.1
      exact hM_min1 M₀ hlt h1
    exact ⟨M₀, hlt, hL₀, hP₀.2.2.1, hP₀.1, hM₀r_lt⟩

/-- **Strict Component-Disjoint Monotonicity of `IsLeastMin1Reach` on `PosMinSet`:**
If `0 < r₁ < r₂`, `r₁ ∈ PosMinSet rows level`, `IsLeastMin1Reach rows r₁ M₁`, and
`IsLeastMin1Reach rows r₂ M₂`, then `M₁ < M₁ + r₁ < M₂ < M₂ + r₂`. -/
theorem isLeastMin1Reach_strictMono_posMinSet
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {r₁ r₂ M₁ M₂ : O} (hr₁0 : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hr₁_pos : r₁ ∈ PosMinSet rows level)
    (hL₁ : IsLeastMin1Reach rows r₁ M₁) (hL₂ : IsLeastMin1Reach rows r₂ M₂) :
    M₁ < M₂ ∧ M₁ + r₁ < M₂ ∧ M₁ + r₁ < M₂ + r₂ := by
  have hM₂_reach_r₁ : rows 1 M₂ (M₂ + r₁) :=
    Proofs.N61.rowOne_between hR hl le_self_add (add_le_add_right hr₁₂.le M₂) hL₂.2.1
  have hM₁_le_M₂ : M₁ ≤ M₂ := by
    by_contra hgt
    exact hL₁.2.2 M₂ (lt_of_not_ge hgt) hL₂.1 hM₂_reach_r₁
  have hP₁ := isLeastMin1Reach_posMinSet hR hl hr₁0 hr₁_pos hL₁
  have hM₁_lt_M₂ : M₁ < M₂ := by
    rcases hM₁_le_M₂.eq_or_lt with rfl | hlt
    · exfalso
      have hle : M₁ + r₂ ≤ M₁ + r₁ := hP₁.2.2.1.2 hL₂.2.1
      exact not_lt_of_ge hle (add_lt_add_right hr₁₂ M₁)
    · exact hlt
  have hM₁r₁_lt_M₂ : M₁ + r₁ < M₂ := by
    by_contra hge
    have hM₂_le : M₂ ≤ M₁ + r₁ := not_lt.mp hge
    have h1 : rows 1 M₁ M₂ := Proofs.N61.rowOne_between hR hl hM₁_lt_M₂.le hM₂_le hL₁.2.1
    exact hL₂.1 M₁ hM₁_lt_M₂ h1
  have hr₂0 : 0 < r₂ := hr₁0.trans hr₁₂
  exact ⟨hM₁_lt_M₂, hM₁r₁_lt_M₂, hM₁r₁_lt_M₂.trans (lt_add_of_pos_right M₂ hr₂0)⟩

end PosMinAndIsoCore

/-! ### 3. Universal `Min1`-Reach Reflection & Jump-Iteration Closure at `prevWallSup rows H₀` -/

section LeastNonPosWallReflection

variable {level : ℕ} {rows : Rows}

/-- Canonical single-step reach-jump operator on hard walls:
maps `H` to `M + (H + 1)` where `IsLeastMin1Reach rows (H + 1) M`, or `H + 1` if none exists. -/
noncomputable def nextReachWall (rows : Rows) (H : O) : O :=
  if h : ∃ M : O, IsLeastMin1Reach rows (H + 1) M then
    Classical.choose h + (H + 1)
  else
    H + 1

theorem nextReachWall_eq_of_isLeastMin1Reach {H M : O}
    (hL : IsLeastMin1Reach rows (H + 1) M) :
    nextReachWall rows H = M + (H + 1) := by
  have hex : ∃ M' : O, IsLeastMin1Reach rows (H + 1) M' := ⟨M, hL⟩
  simp only [nextReachWall, dif_pos hex]
  rw [isLeastMin1Reach_unique (Classical.choose_spec hex) hL]

/-- **Universal `IsLeastMin1Reach` Closure at `δ := prevWallSup rows H₀`:**
At every `IsLeastNonPosWall rows level H₀` (`1 ≤ level`) with `δ := prevWallSup rows H₀`,
for EVERY positive hard wall `r < δ`, the unique `M` with `IsLeastMin1Reach rows r M` exists
and satisfies `M < δ`, `M + r < δ`, `M + r ∈ PosMinSet rows level`, `HardWall rows (M + r)`,
`IsLh (rows 1) M (M + r)`, and `Ordinal.IsPrincipal (· + ·) M`. -/
theorem leastNonPosWall_sup_leastMin1Reach_lt
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {r : O} (hr0 : 0 < r) (hr_wall : HardWall rows r) (hr_lt : r < prevWallSup rows H₀) :
    ∃ M < prevWallSup rows H₀,
      IsLeastMin1Reach rows r M ∧
      M + r < prevWallSup rows H₀ ∧
      M + r ∈ PosMinSet rows level ∧
      HardWall rows (M + r) ∧
      IsLh (rows 1) M (M + r) ∧
      Ordinal.IsPrincipal (· + ·) M := by
  set δ := prevWallSup rows H₀
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl hmin
  have hδ_reach_H₀ : rows 1 δ H₀ := leastNonPosWall_rowOne_from_sup hR hl hmin
  have hAbs := leastNonPosWall_absorb_sup hR hl hmin
  have hδr_lt_H₀ : δ + r < H₀ := by
    have h1 : δ + r < δ + H₀ := add_lt_add_right (hr_lt.trans hδ_lt) δ
    rwa [hAbs.2.1] at h1
  have hδ_reach_r : rows 1 δ (δ + r) :=
    Proofs.N61.rowOne_between hR hl le_self_add hδr_lt_H₀.le hδ_reach_H₀
  have hr_pos : r ∈ PosMinSet rows level := hmin.2.2 r (hr_lt.trans hδ_lt) hr_wall
  obtain ⟨M, hM_le, hL⟩ := exists_isLeastMin1Reach_of_witness hδ_min1 hδ_reach_r
  have hP := isLeastMin1Reach_posMinSet hR hl hr0 hr_pos hL
  have hPrinc := isLeastMin1Reach_isPrincipal_add hR hl hr0 hL
  have hM_lt_δ : M < δ := by
    rcases hM_le.eq_or_lt with hEq | hlt
    · exfalso
      have hge : δ ≤ M + r := hEq ▸ (lt_add_of_pos_right M hr0).le
      have hlt' : M + r < H₀ := hEq ▸ hδr_lt_H₀
      exact leastNonPosWall_no_hardWall_between hR hl hmin hge hlt' hP.2.1
    · exact hlt
  have hMr_lt_δ : M + r < δ := by
    by_contra hge
    have hδ_le : δ ≤ M + r := not_lt.mp hge
    have h1 : rows 1 M δ := Proofs.N61.rowOne_between hR hl hM_lt_δ.le hδ_le hL.2.1
    exact hδ_min1 M hM_lt_δ h1
  exact ⟨M, hM_lt_δ, hL, hMr_lt_δ, hP.1, hP.2.1, hP.2.2.1, hPrinc⟩

/-- **Universal `Min1`-Reach Reflection at `δ := prevWallSup rows H₀`:**
For EVERY ordinal `r < δ` (not necessarily a hard wall), there exists `M < δ` with
`Min1 (rows 1) M` and `rows 1 M (M + r)`. -/
theorem leastNonPosWall_sup_reach_reflection
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {r : O} (hr_lt : r < prevWallSup rows H₀) :
    ∃ M < prevWallSup rows H₀, Min1 (rows 1) M ∧ rows 1 M (M + r) := by
  have hLim := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  obtain ⟨H, hrH, hH_lt, hH_wall⟩ := hLim.2 r hr_lt
  have hH1_pos : (0 : O) < H + 1 := (zero_le : (0 : O) ≤ H).trans_lt (lt_add_one H)
  have hH1_wall : HardWall rows (H + 1) := hardWall_add_one_N hR hl hH_wall
  have hH1_lt : H + 1 < prevWallSup rows H₀ := by
    obtain ⟨H', hHH', hH'_lt, -⟩ := hLim.2 H hH_lt
    exact (Order.add_one_le_of_lt hHH').trans_lt hH'_lt
  obtain ⟨M, hM_lt, hL, -, -, -, -, -⟩ :=
    leastNonPosWall_sup_leastMin1Reach_lt hR hl hmin hH1_pos hH1_wall hH1_lt
  have hr_le_H1 : r ≤ H + 1 := hrH.le.trans (lt_add_one H).le
  have hM_reach : rows 1 M (M + r) :=
    Proofs.N61.rowOne_between hR hl le_self_add (add_le_add_right hr_le_H1 M) hL.2.1
  exact ⟨M, hM_lt, hL.1, hM_reach⟩

/-- **Single-Step Hard-Wall Jump Closure at `δ := prevWallSup rows H₀`:**
For EVERY hard wall `H < δ`, `nextReachWall rows H < δ`, `HardWall rows (nextReachWall rows H)`,
`nextReachWall rows H ∈ PosMinSet rows level`, and `H * ω < nextReachWall rows H`. -/
theorem leastNonPosWall_sup_closed_hardWall_jump
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {H : O} (hH_wall : HardWall rows H) (hH_lt : H < prevWallSup rows H₀) :
    HardWall rows (nextReachWall rows H) ∧
    nextReachWall rows H < prevWallSup rows H₀ ∧
    nextReachWall rows H ∈ PosMinSet rows level ∧
    H * ω < nextReachWall rows H := by
  have hLim := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  have hH1_pos : (0 : O) < H + 1 := (zero_le : (0 : O) ≤ H).trans_lt (lt_add_one H)
  have hH1_wall : HardWall rows (H + 1) := hardWall_add_one_N hR hl hH_wall
  have hH1_lt : H + 1 < prevWallSup rows H₀ := by
    obtain ⟨H', hHH', hH'_lt, -⟩ := hLim.2 H hH_lt
    exact (Order.add_one_le_of_lt hHH').trans_lt hH'_lt
  obtain ⟨M, -, hL, hM1_lt, hM1_pos, hM1_wall, -, -⟩ :=
    leastNonPosWall_sup_leastMin1Reach_lt hR hl hmin hH1_pos hH1_wall hH1_lt
  have hJump := isLeastMin1Reach_hardWall_mul_omega_le hR hl hH_wall (lt_add_one H) hL
  rw [nextReachWall_eq_of_isLeastMin1Reach hL]
  exact ⟨hM1_wall, hM1_lt, hM1_pos, hJump.2.trans_lt (lt_add_of_pos_right M hH1_pos)⟩

/-- **Arbitrary Finite Jump-Iteration Closure at `δ := prevWallSup rows H₀`:**
For every hard wall `H < δ` and every `k : ℕ`, the `k`-th `nextReachWall` iterate stays a
hard wall in `PosMinSet rows level` strictly below `δ`, with `(iter k) * ω < iter (k + 1)`. -/
theorem leastNonPosWall_sup_closed_iterJump
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {H : O} (hH_wall : HardWall rows H) (hH_lt : H < prevWallSup rows H₀) :
    ∀ k : ℕ,
      HardWall rows ((nextReachWall rows)^[k] H) ∧
      (nextReachWall rows)^[k] H < prevWallSup rows H₀ ∧
      (nextReachWall rows)^[k] H ∈ PosMinSet rows level ∧
      ((nextReachWall rows)^[k] H) * ω < (nextReachWall rows)^[k + 1] H := by
  have hStep : ∀ k : ℕ,
      HardWall rows ((nextReachWall rows)^[k] H) ∧
      (nextReachWall rows)^[k] H < prevWallSup rows H₀ ∧
      (nextReachWall rows)^[k] H ∈ PosMinSet rows level := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply]
      exact ⟨hH_wall, hH_lt, hmin.2.2 H (hH_lt.trans (leastNonPosWall_sup_lt hR hl hmin)) hH_wall⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hJ := leastNonPosWall_sup_closed_hardWall_jump hR hl hmin ih.1 ih.2.1
      exact ⟨hJ.1, hJ.2.1, hJ.2.2.1⟩
  intro k
  have hk := hStep k
  have hJ := leastNonPosWall_sup_closed_hardWall_jump hR hl hmin hk.1 hk.2.1
  rw [Function.iterate_succ_apply']
  exact ⟨hk.1, hk.2.1, hk.2.2, hJ.2.2.2⟩

/-- **Pure-`R_3` Concrete Instantiation (`walls3_leastNonPosWall_iterJump_from_T`):**
For any pure `presents (· ≤ 3) false R`, any `IsLeastNonPosWall R 3 H₀`, and the first
proper `R 3`-target `T` (`RowTargetsAbove R 3 T`), every finite `nextReachWall` iterate from `T`
lies strictly below `prevWallSup R H₀ < H₀` in `PosMinSet R 3` with `* ω` growth at each step. -/
theorem walls3_leastNonPosWall_iterJump_from_T
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T) (ha : a < T) (hr : R 3 a T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    ∀ k : ℕ,
      HardWall R ((nextReachWall R)^[k] T) ∧
      (nextReachWall R)^[k] T < prevWallSup R H₀ ∧
      (nextReachWall R)^[k] T ∈ PosMinSet R 3 ∧
      ((nextReachWall R)^[k] T) * ω < (nextReachWall R)^[k + 1] T := by
  have hl : (1 : ℕ) ≤ 3 := by decide
  have hT_posMin : T ∈ PosMinSet R 3 := first_third_is_positive hT ha hr
  have hT_wall : HardWall R T :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet R 3 hT_posMin)
  have hT_lt_δ : T < prevWallSup R H₀ := by
    have hTω_le : T * ω ≤ prevWallSup R H₀ := by
      rw [← leastNonPosWall_root_eq_sup hR hl hmin]
      exact (walls3_counterexample_root_ge_mul_omega hR hT ha hr hmin).1
    have hT_pos : 0 < T := (zero_le : 0 ≤ a).trans_lt ha
    have h1 : T < T * ω := by
      simpa using (Ordinal.isNormal_mul_right hT_pos).strictMono Ordinal.one_lt_omega0
    exact h1.trans_le hTω_le
  exact leastNonPosWall_sup_closed_iterJump hR hl hmin hT_wall hT_lt_δ

end LeastNonPosWallReflection

/-! ### 4. Universal `MaxIsoCoreN` Closure at Branch-1 `IsLeastOutsideIsoCore` -/

section Branch1Closure

variable {level : ℕ} {rows : Rows}

/-- **Branch-1 `IsLeastOutsideIsoCore` `IsLeastMin1Reach` Closure:**
If `α₀` is the least ordinal outside `IsoCoreN rows level` (`1 ≤ level`) with `Min1 (rows 1) α₀`,
then for EVERY `r ∈ MaxIsoCoreN rows level` with `0 < r` and `rows 1 α₀ (α₀ + r)`, there exists
`M < α₀` with `IsLeastMin1Reach rows r M`, `M ∈ IsoCoreN rows level`, `M + r ∈ MaxIsoCoreN rows level`,
`M + r < α₀`, `IsLh (rows 1) M (M + r)`, and `Ordinal.IsPrincipal (· + ·) M`. -/
theorem leastOutside_branch1_leastMin1Reach_lt
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {α₀ r : O} (hα₀ : Walls3MaxIsoCoreLift.IsLeastOutsideIsoCore rows level α₀)
    (hα₀_min1 : Min1 (rows 1) α₀)
    (hr0 : 0 < r) (hr_max : r ∈ MaxIsoCoreN rows level)
    (hα₀_reach : rows 1 α₀ (α₀ + r)) :
    ∃ M < α₀,
      IsLeastMin1Reach rows r M ∧
      M ∈ IsoCoreN rows level ∧
      M + r ∈ MaxIsoCoreN rows level ∧
      M + r < α₀ ∧
      IsLh (rows 1) M (M + r) ∧
      Ordinal.IsPrincipal (· + ·) M := by
  obtain ⟨M, hM_le, hL⟩ := exists_isLeastMin1Reach_of_witness hα₀_min1 hα₀_reach
  have hIso := isLeastMin1Reach_maxIsoCoreN hR hl hr0 hr_max hL
  have hP := isLeastMin1Reach_posMinSet hR hl hr0 (maxIsoCoreN_subset_posMinSet hr_max) hL
  have hPrinc := isLeastMin1Reach_isPrincipal_add hR hl hr0 hL
  have hM_lt : M < α₀ := by
    rcases hM_le.eq_or_lt with rfl | hlt
    · exact absurd hIso.1 hα₀.1
    · exact hlt
  have hMr_lt : M + r < α₀ := by
    by_contra hge
    have hα_le : α₀ ≤ M + r := not_lt.mp hge
    have h1 : rows 1 M α₀ := Proofs.N61.rowOne_between hR hl hM_lt.le hα_le hL.2.1
    exact hα₀_min1 M hM_lt h1
  exact ⟨M, hM_lt, hL, hIso.1, hIso.2.1, hMr_lt, hP.2.2.1, hPrinc⟩

/-- **Branch-1 Absorbing-Reach Jump-Iteration Closure on `MaxIsoCoreN`:**
If `α₀` is Branch-1 `IsLeastOutsideIsoCore rows level α₀` (`Min1 (rows 1) α₀`) and has absorbing
reach `∀ r < α₀, rows 1 α₀ (α₀ + r)`, then for every `H ∈ MaxIsoCoreN rows level` with `H < α₀`
and every `k : ℕ`, `nextReachWall rows^[k] H ∈ MaxIsoCoreN rows level`,
`nextReachWall rows^[k] H < α₀`, and `(nextReachWall rows^[k] H) * ω < nextReachWall rows^[k + 1] H`. -/
theorem leastOutside_branch1_absorbing_closed_iterJump
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {α₀ : O} (hα₀ : Walls3MaxIsoCoreLift.IsLeastOutsideIsoCore rows level α₀)
    (hα₀_min1 : Min1 (rows 1) α₀)
    (hα₀_abs : ∀ r < α₀, rows 1 α₀ (α₀ + r))
    {H : O} (hH_max : H ∈ MaxIsoCoreN rows level) (hH_lt : H < α₀) :
    ∀ k : ℕ,
      (nextReachWall rows)^[k] H ∈ MaxIsoCoreN rows level ∧
      (nextReachWall rows)^[k] H < α₀ ∧
      ((nextReachWall rows)^[k] H) * ω < (nextReachWall rows)^[k + 1] H := by
  have hOne : ∀ {X : O}, X ∈ MaxIsoCoreN rows level → X < α₀ →
      nextReachWall rows X ∈ MaxIsoCoreN rows level ∧
      nextReachWall rows X < α₀ ∧
      X * ω < nextReachWall rows X := by
    intro X hX_max hX_lt
    have hX1_pos : (0 : O) < X + 1 := (zero_le : (0 : O) ≤ X).trans_lt (lt_add_one X)
    have hX1_max : X + 1 ∈ MaxIsoCoreN rows level := add_one_mem_maxIsoCoreN hX_max
    have hX1_lt : X + 1 < α₀ :=
      lt_of_le_of_ne (Order.add_one_le_of_lt hX_lt) fun hEq =>
        hα₀.1 (hEq ▸ succ_mem_isoCoreN (hα₀.2 X hX_lt))
    obtain ⟨M, -, hL, -, hM1_max, hM1_lt, -, -⟩ :=
      leastOutside_branch1_leastMin1Reach_lt hR hl hα₀ hα₀_min1 hX1_pos hX1_max (hα₀_abs (X + 1) hX1_lt)
    have hX_wall : HardWall rows X := maxIsoCoreN_subset_hardWall hR hl hX_max
    have hJump := isLeastMin1Reach_hardWall_mul_omega_le hR hl hX_wall (lt_add_one X) hL
    rw [nextReachWall_eq_of_isLeastMin1Reach hL]
    exact ⟨hM1_max, hM1_lt, hJump.2.trans_lt (lt_add_of_pos_right M hX1_pos)⟩
  have hStep : ∀ k : ℕ,
      (nextReachWall rows)^[k] H ∈ MaxIsoCoreN rows level ∧
      (nextReachWall rows)^[k] H < α₀ := by
    intro k
    induction k with
    | zero => simpa using And.intro hH_max hH_lt
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hJ := hOne ih.1 ih.2
      exact ⟨hJ.1, hJ.2.1⟩
  intro k
  have hk := hStep k
  have hJ := hOne hk.1 hk.2
  rw [Function.iterate_succ_apply']
  exact ⟨hk.1, hk.2, hJ.2.2⟩

end Branch1Closure

/-! ### 5. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section R1Checks

open R1Calculator

/-- Kernel-checked `R1Calculator` corroboration of exact `IsLeastMin1Reach` / `IsLh` values below `ε₀`:
- `r = 1 ↦ ω, lh = ω + 1`
- `r = 2 ↦ ω², lh = ω² + 2`
- `r = ω + 1 ↦ ω^ω, lh = ω^ω + ω + 1`
- `r = ω + 2 ↦ ω^(ω + 1), lh = ω^(ω + 1) + ω + 2`
- `r = ω² + 2 ↦ ω^(ω²), lh = ω^(ω²) + ω² + 2`. -/
theorem r1calc_least_min1_reach_checks :
    let o1 := ONote.oadd 0 1 0
    let o2 := ONote.oadd 0 2 0
    let o3 := ONote.oadd 0 3 0
    let oW := ONote.oadd o1 1 0
    let oW1 := ONote.oadd o1 1 o1
    let oW2 := ONote.oadd o1 1 o2
    let oWsq := ONote.oadd o2 1 0
    let oWsq2 := ONote.oadd o2 1 o2
    let oWsq3 := ONote.oadd o2 1 o3
    let oWW := ONote.oadd oW 1 0
    let oWW_W1 := ONote.oadd oW 1 oW1
    let oWW_W2 := ONote.oadd oW 1 oW2
    let oWW1 := ONote.oadd oW1 1 0
    let oWW1_W2 := ONote.oadd oW1 1 oW2
    let oWWsq := ONote.oadd oWsq 1 0
    let oWWsq_Wsq2 := ONote.oadd oWsq 1 oWsq2
    endpoint oW = oW1 ∧
    endpoint oWsq = oWsq2 ∧
    endpoint oWW = oWW_W1 ∧
    endpoint oWW1 = oWW1_W2 ∧
    endpoint oWWsq = oWWsq_Wsq2 ∧
    intervalCheck ⟨oW, by decide⟩ ⟨oW1, by decide⟩ = true ∧
    intervalCheck ⟨oW, by decide⟩ ⟨oW2, by decide⟩ = false ∧
    intervalCheck ⟨oWsq, by decide⟩ ⟨oWsq2, by decide⟩ = true ∧
    intervalCheck ⟨oWsq, by decide⟩ ⟨oWsq3, by decide⟩ = false ∧
    intervalCheck ⟨oWW, by decide⟩ ⟨oWW_W1, by decide⟩ = true ∧
    intervalCheck ⟨oWW, by decide⟩ ⟨oWW_W2, by decide⟩ = false ∧
    intervalCheck ⟨oWWsq, by decide⟩ ⟨oWWsq_Wsq2, by decide⟩ = true := by
  decide

end R1Checks

end LogicUnity.CrossRepo.Walls3LeastMin1Reach

#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.isLeastMin1Reach_unique
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.exists_isLeastMin1Reach_of_witness
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.isLeastMin1Reach_isLimitOfHardWalls
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.isLeastMin1Reach_hardWall_absorb
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.isLeastMin1Reach_isPrincipal_add
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.isLeastMin1Reach_hardWall_mul_omega_le
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.isLeastMin1Reach_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.isLeastMin1Reach_maxIsoCoreN
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.min1_reach_spectrum_dichotomy
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.isLeastMin1Reach_strictMono_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.leastNonPosWall_sup_leastMin1Reach_lt
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.leastNonPosWall_sup_reach_reflection
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.leastNonPosWall_sup_closed_hardWall_jump
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.leastNonPosWall_sup_closed_iterJump
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.walls3_leastNonPosWall_iterJump_from_T
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.leastOutside_branch1_leastMin1Reach_lt
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.leastOutside_branch1_absorbing_closed_iterJump
#print axioms LogicUnity.CrossRepo.Walls3LeastMin1Reach.r1calc_least_min1_reach_checks
