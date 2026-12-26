-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3LeastMin1Reach; 149 of 674 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3CaseBElimination
import LogicUnity.CrossRepo.Walls3IsoCoreClosure

/-! # Walls3LeastMin1Reach

9 of the 24 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3LeastMin1Reach:
`O`, `IsLeastMin1Reach`, `leastNonPosWall_sup_leastMin1Reach_lt`.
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

open scoped Ordinal

abbrev O := Ordinal.{0}

section LeastMin1ReachDef

variable {level : ℕ} {rows : Rows}

/-- `M` is the least `Min1 (rows 1)` ordinal such that `rows 1 M (M + r)`. -/
def IsLeastMin1Reach (rows : Rows) (r M : O) : Prop :=
  Min1 (rows 1) M ∧
  rows 1 M (M + r) ∧
  ∀ M' < M, Min1 (rows 1) M' → ¬ rows 1 M' (M' + r)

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

end LeastMin1ReachDef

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

end PosMinAndIsoCore

section LeastNonPosWallReflection

variable {level : ℕ} {rows : Rows}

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

end LeastNonPosWallReflection

end LogicUnity.CrossRepo.Walls3LeastMin1Reach
