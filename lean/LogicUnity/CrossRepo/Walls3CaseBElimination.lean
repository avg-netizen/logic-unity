import LogicUnity.CrossRepo.Walls3Min1ShiftBarrier
import LogicUnity.CrossRepo.Walls3PureBlockReduction
import LogicUnity.CrossRepo.Walls3IsominimalCore
import R1Calculator.Correctness

/-!
# Walls3CaseBElimination: General Least-`Min1`-Reach Lifting and Unconditional Case B (`H₀ - δ < δ`) Elimination

Advances `ROADMAP.md` Queue 2 (`WALLS3`, `HardWallConverseN 3`, components 1, 3, 6, 9)
unconditionally in every pure `R_level` presentation (`presents (· ≤ level) false rows`):

1. **General Least-`Min1`-Reach Lifting (`least_min1_reach_posMinSet`, `least_min1_reach_isominimalN`):**
   For any `1 ≤ level`, any `Min1 (rows 1) M`, and any `0 < r` such that `rows 1 M (M + r)` and
   `M` is the *least* `Min1 (rows 1)` ordinal satisfying `rows 1 M (M + r)`:
   - If `r ∈ PosMinSet rows level`, then **`M + r ∈ PosMinSet rows level`**.
   - If `U` is a nonempty `level`-isominimal finite set with `U.max' hU = r`, then
     `insert M ((U.erase 0).image (M + ·))` is `level`-isominimal; hence `M ∈ IsoCoreN rows level`,
     `M + r ∈ IsoCoreN rows level`, and `∀ u ∈ U, M + u ∈ IsoCoreN rows level`.

2. **Complete Elimination of Case B (`H₀ - δ < δ`) at `IsLeastNonPosWall` (`leastNonPosWall_not_sub_lt`,
   `leastNonPosWall_absorb_sup`):**
   For every `1 ≤ level` and every `IsLeastNonPosWall rows level H₀` with `δ := prevWallSup rows H₀`,
   Case 1 (`H₀ - δ < δ`) of `Walls3Min1ShiftBarrier.leastNonPosWall_dichotomy` is **impossible**:
   - Any pure-block signed minimal table `(m', T', w')` for `H₀` would satisfy `w' 0 = δ`,
     which forces `∀ M < δ, Min1 (rows 1) M → ¬ rows 1 M (M + (H₀ - δ))` via `min1_shift_iff_N_all`.
   - Since `H₀ - δ < δ < H₀` is a hard wall, `H₀ - δ ∈ PosMinSet rows level`, so
     `least_min1_reach_posMinSet` yields `H₀ = δ + (H₀ - δ) ∈ PosMinSet rows level`, contradiction.
   - Consequently, **unconditionally for all `1 ≤ level`**:
     `H₀ - δ = H₀`, **`δ + H₀ = H₀`**, and **`δ * ω ≤ H₀`**.

3. **Unconditional Consequences for Minimum-Cardinality Signed Tables & `IsoCoreN` Branch 1:**
   - For `2 ≤ level`, in any pure-block signed minimal table `(m', T', w')` for `IsLeastNonPosWall rows level H₀`
     whose strict suffix has a realization with top `< δ` (in particular, every minimum-cardinality signed
     minimal table for `H₀`), `δ < w' 0`, `¬ Min1 (rows 1) (w' 0)`, and `∃ j, 0 < j.val ∧ rows 2 (w' 0) (w' j)`.
   - For Branch 1 of `leastOutsideIsoCore` (`Min1 (rows 1) α₀`), any hard wall `H₀` with `rows 1 α₀ H₀`
     and `r := H₀ - α₀ < α₀` either satisfies `H₀ ∈ PosMinSet rows level` or has an earlier `M < α₀`
     with `Min1 (rows 1) M ∧ rows 1 M (M + r)`; if `r` is the max of a `level`-isominimal set, such `M < α₀`
     must exist.

4. **`R1Calculator` `< ε₀` Verification (`by decide`):**
   Kernel-checks `endpoint` and `intervalCheck` at `ω`, `ω²`, and `ω^ω`, illustrating least-`Min1`-reach
   for remainders `1`, `2`, and `ω + 1`.
-/

namespace LogicUnity.CrossRepo.Walls3CaseBElimination

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode Walls3GlobalBoundBarrier
open Walls3Min1ShiftBarrier Walls3PureBlockReduction Walls3IsominimalCore
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Full-Pair `Min1` Shift Isomorphism & Zero-Wall Helper -/

section Min1ShiftAll

variable {level : ℕ} {rows : Rows}

/-- Full-pair `Min1` shift isomorphism: for `1 ≤ level`, `Min1 (rows 1) κ`, and all
`0 < a`, `0 < b` (including `b < a`), `rows k (κ + a) (κ + b) ↔ rows k a b` for `1 ≤ k ≤ level`. -/
theorem min1_shift_iff_N_all (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ : O} (hκ : Min1 (rows 1) κ) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    {a b : O} (ha : 0 < a) (_hb : 0 < b) :
    rows k (κ + a) (κ + b) ↔ rows k a b := by
  rcases le_or_gt a b with hab | hba
  · exact min1_shift_iff_N hR hl hκ b a ha hab k hk1 hkl
  · refine iff_of_false ?_ ?_
    · intro h
      have hle := Proofs.N61.presented_row_le hR hkl h
      exact hba.not_ge ((add_le_add_iff_left κ).1 hle)
    · intro h
      exact hba.not_ge (Proofs.N61.presented_row_le hR hkl h)

/-- In any pure `R_level` (`1 ≤ level`), `rows k 0 y` implies `y = 0`. -/
theorem eq_zero_of_rows_zero (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) {y : O} (h : rows k 0 y) :
    y = 0 := by
  by_contra hne
  have hy0 : 0 < y := lt_of_le_of_ne zero_le (Ne.symm hne)
  exact hardWall_zero hR hl 0 le_rfl y hy0 (Proofs.N61.presented_row_down hR hl hkl hk1 h)

end Min1ShiftAll

/-! ### 2. General Least-`Min1`-Reach Lifting for `PosMinSet` and `IsominimalN` -/

section LeastMin1Reach

variable {level : ℕ} {rows : Rows}

/-- **General Least-`Min1`-Reach Lifting for `PosMinSet`:**
If `Min1 (rows 1) M`, `0 < r`, `rows 1 M (M + r)`, `r ∈ PosMinSet rows level`, and no
strictly smaller `M' < M` with `Min1 (rows 1) M'` satisfies `rows 1 M' (M' + r)`, then
`M + r ∈ PosMinSet rows level`. -/
theorem least_min1_reach_posMinSet
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {M r : O} (hM_min1 : Min1 (rows 1) M) (hr0 : 0 < r)
    (hM_reach : rows 1 M (M + r))
    (hM_least : ∀ M' < M, Min1 (rows 1) M' → ¬ rows 1 M' (M' + r))
    (hr_pos : r ∈ PosMinSet rows level) :
    M + r ∈ PosMinSet rows level := by
  obtain ⟨k, D, ⟨u, hu_sat, hu_last⟩, hD_min⟩ := hr_pos
  rcases eq_zero_or_pos (u ⟨0, Nat.zero_lt_succ k⟩) with hu0_eq | hu0_pos
  · -- Case 1: `u 0 = 0`. Since `u k = r > 0`, we have `k ≥ 1`.
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      have h0 : u (Fin.last 0) = 0 := hu0_eq
      rw [hu_last] at h0
      exact hr0.ne' h0
    let Q : PosDemand level k := fun i j r' =>
      if r'.val = 0 ∧ i.val = 0 ∧ j.val = k then true
      else if 0 < i.val ∧ 0 < j.val then D i j r'
      else false
    let w : Fin (k + 1) → O := fun i => M + u i
    have hw_mono : StrictMono w := fun i j hij => (add_lt_add_iff_left M).2 (hu_sat.1 hij)
    have hu_pos_of_gt : ∀ i : Fin (k + 1), 0 < i.val → 0 < u i := by
      intro i hi
      rw [← hu0_eq]
      exact hu_sat.1 (show (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) < i from hi)
    have hw_sat : SatPos rows level k Q w := by
      refine ⟨hw_mono, fun i j r' hQ => ?_⟩
      by_cases htop : r'.val = 0 ∧ i.val = 0 ∧ j.val = k
      · rcases htop with ⟨hr', hi0, hjk⟩
        have hi_eq : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi0
        have hj_eq : j = Fin.last k := Fin.ext hjk
        have hw0 : w ⟨0, Nat.zero_lt_succ k⟩ = M := by simp only [w, hu0_eq, add_zero]
        have hwk : w (Fin.last k) = M + r := by simp only [w, hu_last]
        rw [hr', hi_eq, hj_eq, hw0, hwk]
        exact hM_reach
      · simp only [Q, htop, ↓reduceIte] at hQ
        split_ifs at hQ with hij
        · have hu_edge := hu_sat.2 i j r' hQ
          exact (min1_shift_iff_N_all hR hl hM_min1 (by omega) r'.isLt
            (hu_pos_of_gt i hij.1) (hu_pos_of_gt j hij.2)).2 hu_edge
    have hw_last : w (Fin.last k) = M + r := by simp [w, hu_last]
    refine ⟨k, Q, ⟨w, hw_sat, hw_last⟩, ?_⟩
    intro v hv
    have hQtop : Q ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) ⟨0, hl⟩ = true := by
      simp [Q]
    have hv_row1 : rows 1 (v ⟨0, Nat.zero_lt_succ k⟩) (v (Fin.last k)) :=
      hv.2 ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) ⟨0, hl⟩ hQtop
    let M' : O := root (rows 1) (v (Fin.last k))
    have hM'_min1 : Min1 (rows 1) M' := min1_root_N hR hl (v (Fin.last k))
    have hM'_reach_v : rows 1 M' (v (Fin.last k)) := root_mem (rowOneLaws_N hR hl) (v (Fin.last k))
    have hM'_le_v0 : M' ≤ v ⟨0, Nat.zero_lt_succ k⟩ :=
      csInf_le (OrderBot.bddBelow _) hv_row1
    let b : Fin (k + 1) → O := fun i =>
      if i.val = 0 then 0 else v i - M'
    have hb_pos : ∀ i : Fin (k + 1), 0 < i.val → 0 < b i ∧ M' + b i = v i := by
      intro i hi
      have hne : i.val ≠ 0 := by omega
      have hlt : M' < v i := hM'_le_v0.trans_lt
        (hv.1 (show (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) < i from hi))
      have hadd : M' + (v i - M') = v i := Ordinal.add_sub_cancel_of_le hlt.le
      have hpos : 0 < v i - M' := lt_of_le_of_ne zero_le fun h0 => by
        rw [← h0, add_zero] at hadd
        exact hlt.ne hadd
      exact ⟨by simp only [b, hne, ↓reduceIte]; exact hpos,
             by simp only [b, hne, ↓reduceIte]; exact hadd⟩
    have hb_mono : StrictMono b := by
      intro i j hij
      have hij_val : i.val < j.val := hij
      by_cases hi0 : i.val = 0
      · have hj_pos : 0 < j.val := by omega
        simp only [b, hi0, ↓reduceIte]
        exact (hb_pos j hj_pos).1
      · have hi_pos : 0 < i.val := by omega
        have hj_pos : 0 < j.val := by omega
        have hlt_v : M' + b i < M' + b j := by
          rw [(hb_pos i hi_pos).2, (hb_pos j hj_pos).2]
          exact hv.1 hij
        exact (add_lt_add_iff_left M').1 hlt_v
    have hb_sat : SatPos rows level k D b := by
      refine ⟨hb_mono, fun i j r' hDij => ?_⟩
      have hu_edge : rows (r'.val + 1) (u i) (u j) := hu_sat.2 i j r' hDij
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi0
        rw [hi_eq, hu0_eq] at hu_edge
        have huj0 : u j = 0 := eq_zero_of_rows_zero hR hl (by omega) r'.isLt hu_edge
        have hj0 : j.val = 0 := by
          by_contra hjne
          exact (hu_pos_of_gt j (by omega)).ne' huj0
        simp only [b, hi0, hj0, ↓reduceIte]
        exact RnHardWall.rows_refl_of_allowed hR (by omega) r'.isLt 0
      · have hi_pos : 0 < i.val := by omega
        have hj_pos : 0 < j.val := by
          by_contra hj0
          have hj_val : j.val = 0 := by omega
          have hj_eq : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj_val
          have hle := Proofs.N61.presented_row_le hR r'.isLt hu_edge
          rw [hj_eq, hu0_eq] at hle
          exact (hu_pos_of_gt i hi_pos).not_ge hle
        have hQij : Q i j r' = true := by
          have hne_top : ¬ (r'.val = 0 ∧ i.val = 0 ∧ j.val = k) := by omega
          simp only [Q, hne_top, ↓reduceIte, hi_pos, hj_pos, and_self, hDij]
        have hv_edge : rows (r'.val + 1) (v i) (v j) := hv.2 i j r' hQij
        rw [← (hb_pos i hi_pos).2, ← (hb_pos j hj_pos).2] at hv_edge
        exact (min1_shift_iff_N_all hR hl hM'_min1 (by omega) r'.isLt
          (hb_pos i hi_pos).1 (hb_pos j hj_pos).1).1 hv_edge
    have hr_le_b : r ≤ b (Fin.last k) := hD_min b hb_sat
    have hM'r_le_v : M' + r ≤ v (Fin.last k) := by
      calc M' + r ≤ M' + b (Fin.last k) := (add_le_add_iff_left M').2 hr_le_b
        _ = v (Fin.last k) := (hb_pos (Fin.last k) hk_pos).2
    have hM'_reach_r : rows 1 M' (M' + r) :=
      (rowOneLaws_N hR hl).between hM'_reach_v le_self_add hM'r_le_v
    have hM_le_M' : M ≤ M' := by
      by_contra hlt
      exact hM_least M' (not_le.1 hlt) hM'_min1 hM'_reach_r
    exact (add_le_add hM_le_M' le_rfl).trans hM'r_le_v
  · -- Case 2: `0 < u 0`. Prepend `M` as index `0` on `k + 2` points.
    let Q : PosDemand level (k + 1) := fun i j r' =>
      if r'.val = 0 ∧ i.val = 0 ∧ j.val = k + 1 then true
      else if hi : 0 < i.val then
        if hj : 0 < j.val then D ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ r'
        else false
      else false
    let w : Fin (k + 2) → O := fun i =>
      if hi : i.val = 0 then M else M + u ⟨i.val - 1, by omega⟩
    have hu_pos_all : ∀ i : Fin (k + 1), 0 < u i := fun i =>
      hu0_pos.trans_le (hu_sat.1.monotone (Fin.zero_le i))
    have hw_mono : StrictMono w := by
      intro i j hij
      have hij_val : i.val < j.val := hij
      by_cases hi0 : i.val = 0
      · have hj0 : j.val ≠ 0 := by omega
        simp only [w, hi0, hj0, ↓reduceDIte]
        exact lt_add_of_pos_right M (hu_pos_all ⟨j.val - 1, by omega⟩)
      · have hj0 : j.val ≠ 0 := by omega
        simp only [w, hi0, hj0, ↓reduceDIte]
        exact (add_lt_add_iff_left M).2 (hu_sat.1 (show (⟨i.val - 1, by omega⟩ : Fin (k + 1)) <
          ⟨j.val - 1, by omega⟩ by change i.val - 1 < j.val - 1; omega))
    have hw_sat : SatPos rows level (k + 1) Q w := by
      refine ⟨hw_mono, fun i j r' hQ => ?_⟩
      by_cases htop : r'.val = 0 ∧ i.val = 0 ∧ j.val = k + 1
      · rcases htop with ⟨hr', hi0, hjk⟩
        have hj0 : j.val ≠ 0 := by omega
        have hj_last : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
          ext; change j.val - 1 = k; omega
        simp only [w, hi0, hj0, ↓reduceDIte, hr', hj_last, hu_last]
        exact hM_reach
      · simp only [Q, htop, ↓reduceIte] at hQ
        split_ifs at hQ with hi hj
        · have hi0 : i.val ≠ 0 := by omega
          have hj0 : j.val ≠ 0 := by omega
          simp only [w, hi0, hj0, ↓reduceDIte]
          have hu_edge := hu_sat.2 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ r' hQ
          exact (min1_shift_iff_N_all hR hl hM_min1 (by omega) r'.isLt
            (hu_pos_all _) (hu_pos_all _)).2 hu_edge
    have hw_last : w (Fin.last (k + 1)) = M + r := by
      have hne : (Fin.last (k + 1)).val ≠ 0 := by simp
      have hlast : (⟨(Fin.last (k + 1)).val - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
        ext; simp
      simp only [w, hne, ↓reduceDIte, hlast, hu_last]
    refine ⟨k + 1, Q, ⟨w, hw_sat, hw_last⟩, ?_⟩
    intro v hv
    have hQtop : Q ⟨0, Nat.zero_lt_succ (k + 1)⟩ (Fin.last (k + 1)) ⟨0, hl⟩ = true := by
      simp [Q]
    have hv_row1 : rows 1 (v ⟨0, Nat.zero_lt_succ (k + 1)⟩) (v (Fin.last (k + 1))) :=
      hv.2 ⟨0, Nat.zero_lt_succ (k + 1)⟩ (Fin.last (k + 1)) ⟨0, hl⟩ hQtop
    let M' : O := root (rows 1) (v (Fin.last (k + 1)))
    have hM'_min1 : Min1 (rows 1) M' := min1_root_N hR hl (v (Fin.last (k + 1)))
    have hM'_reach_v : rows 1 M' (v (Fin.last (k + 1))) :=
      root_mem (rowOneLaws_N hR hl) (v (Fin.last (k + 1)))
    have hM'_le_v0 : M' ≤ v ⟨0, Nat.zero_lt_succ (k + 1)⟩ :=
      csInf_le (OrderBot.bddBelow _) hv_row1
    let b : Fin (k + 1) → O := fun i => v i.succ - M'
    have hb_spec : ∀ i : Fin (k + 1), 0 < b i ∧ M' + b i = v i.succ := by
      intro i
      have hlt : M' < v i.succ := hM'_le_v0.trans_lt
        (hv.1 (show (⟨0, Nat.zero_lt_succ (k + 1)⟩ : Fin (k + 2)) < i.succ by
          change 0 < i.val + 1; omega))
      have hadd : M' + b i = v i.succ := Ordinal.add_sub_cancel_of_le hlt.le
      have hpos : 0 < b i := lt_of_le_of_ne zero_le fun h0 => by
        rw [← h0, add_zero] at hadd
        exact hlt.ne hadd
      exact ⟨hpos, hadd⟩
    have hb_mono : StrictMono b := by
      intro i j hij
      have hlt_v : M' + b i < M' + b j := by
        rw [(hb_spec i).2, (hb_spec j).2]
        exact hv.1 (Fin.succ_lt_succ_iff.2 hij)
      exact (add_lt_add_iff_left M').1 hlt_v
    have hb_sat : SatPos rows level k D b := by
      refine ⟨hb_mono, fun i j r' hDij => ?_⟩
      have hQij : Q i.succ j.succ r' = true := by
        have hne_top : ¬ (r'.val = 0 ∧ i.succ.val = 0 ∧ j.succ.val = k + 1) := by
          simp
        have hi : 0 < i.succ.val := Nat.succ_pos i.val
        have hj : 0 < j.succ.val := Nat.succ_pos j.val
        simp only [Q, hne_top, ↓reduceIte, hi, hj, ↓reduceDIte]
        simpa using hDij
      have hv_edge : rows (r'.val + 1) (v i.succ) (v j.succ) := hv.2 i.succ j.succ r' hQij
      rw [← (hb_spec i).2, ← (hb_spec j).2] at hv_edge
      exact (min1_shift_iff_N_all hR hl hM'_min1 (by omega) r'.isLt
        (hb_spec i).1 (hb_spec j).1).1 hv_edge
    have hr_le_b : r ≤ b (Fin.last k) := hD_min b hb_sat
    have hsucc_last : (Fin.last k).succ = Fin.last (k + 1) := rfl
    have hM'r_le_v : M' + r ≤ v (Fin.last (k + 1)) := by
      calc M' + r ≤ M' + b (Fin.last k) := (add_le_add_iff_left M').2 hr_le_b
        _ = v (Fin.last (k + 1)) := by rw [← hsucc_last]; exact (hb_spec (Fin.last k)).2
    have hM'_reach_r : rows 1 M' (M' + r) :=
      (rowOneLaws_N hR hl).between hM'_reach_v le_self_add hM'r_le_v
    have hM_le_M' : M ≤ M' := by
      by_contra hlt
      exact hM_least M' (not_le.1 hlt) hM'_min1 hM'_reach_r
    exact (add_le_add hM_le_M' le_rfl).trans hM'r_le_v

/-- **General Least-`Min1`-Reach Lifting for `IsominimalN` / `IsoCoreN`:**
If `U` is a nonempty `level`-isominimal finite set with `r := U.max' hU > 0`, and `M` is
the least `Min1 (rows 1)` ordinal with `rows 1 M (M + r)`, then
`W := insert M ((U.erase 0).image (M + ·))` is `level`-isominimal; hence `M ∈ IsoCoreN rows level`,
`M + r ∈ IsoCoreN rows level`, and `∀ u ∈ U, M + u ∈ IsoCoreN rows level`. -/
theorem least_min1_reach_isominimalN
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {U : Finset O} (hU : U.Nonempty) (hIso : IsominimalN rows level U)
    {M : O} (hM_min1 : Min1 (rows 1) M)
    (hr0 : 0 < U.max' hU)
    (hM_reach : rows 1 M (M + U.max' hU))
    (hM_least : ∀ M' < M, Min1 (rows 1) M' → ¬ rows 1 M' (M' + U.max' hU)) :
    let W : Finset O := insert M ((U.erase 0).image (M + ·))
    IsominimalN rows level W ∧
    M ∈ IsoCoreN rows level ∧
    M + U.max' hU ∈ IsoCoreN rows level ∧
    ∀ u ∈ U, M + u ∈ IsoCoreN rows level := by
  set r : O := U.max' hU
  let W : Finset O := insert M ((U.erase 0).image (M + ·))
  have hr_mem_erase : r ∈ U.erase 0 :=
    Finset.mem_erase.2 ⟨hr0.ne', Finset.max'_mem U hU⟩
  have hM_mem : M ∈ W := Finset.mem_insert_self M _
  have hMr_mem : M + r ∈ W :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem (M + ·) hr_mem_erase)
  have hW_iso : IsominimalN rows level W := by
    intro f hf
    have hf_row1 : rows 1 (f M) (f (M + r)) :=
      hf.2 M hM_mem (M + r) hMr_mem 1 le_rfl hl hM_reach
    let M' : O := root (rows 1) (f (M + r))
    have hM'_min1 : Min1 (rows 1) M' := min1_root_N hR hl (f (M + r))
    have hM'_reach_f : rows 1 M' (f (M + r)) := root_mem (rowOneLaws_N hR hl) (f (M + r))
    have hM'_le_fM : M' ≤ f M := csInf_le (OrderBot.bddBelow _) hf_row1
    let g : O → O := fun u => if u = 0 then 0 else f (M + u) - M'
    have hg_pos : ∀ u ∈ U, u ≠ 0 → 0 < g u ∧ M' + g u = f (M + u) := by
      intro u hu hne
      have hu_pos : 0 < u := lt_of_le_of_ne zero_le (Ne.symm hne)
      have hMu_mem : M + u ∈ W :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.2 ⟨hne, hu⟩))
      have hlt : M' < f (M + u) :=
        hM'_le_fM.trans_lt (hf.1 M hM_mem (M + u) hMu_mem (lt_add_of_pos_right M hu_pos))
      have hadd : M' + (f (M + u) - M') = f (M + u) := Ordinal.add_sub_cancel_of_le hlt.le
      have hpos : 0 < f (M + u) - M' := lt_of_le_of_ne zero_le fun h0 => by
        rw [← h0, add_zero] at hadd
        exact hlt.ne hadd
      exact ⟨by simp [g, hne, hpos], by simp [g, hne, hadd]⟩
    have hg_cov : IsCoveringN rows level U g := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        by_cases hx0 : x = 0
        · have hy0 : y ≠ 0 := (hx0 ▸ hxy).ne'
          simp only [g, hx0, ↓reduceIte]
          exact (hg_pos y hy hy0).1
        · have hy0 : y ≠ 0 := ((lt_of_le_of_ne zero_le (Ne.symm hx0)).trans hxy).ne'
          have hMx : M + x ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.2 ⟨hx0, hx⟩))
          have hMy : M + y ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.2 ⟨hy0, hy⟩))
          have hlt_f : M' + g x < M' + g y := by
            rw [(hg_pos x hx hx0).2, (hg_pos y hy hy0).2]
            exact hf.1 (M + x) hMx (M + y) hMy ((add_lt_add_iff_left M).2 hxy)
          exact (add_lt_add_iff_left M').1 hlt_f
      · intro x hx y hy k hk1 hkl hrow
        by_cases hx0 : x = 0
        · subst hx0
          have hy0 : y = 0 := eq_zero_of_rows_zero hR hl hk1 hkl hrow
          subst hy0
          simp only [g, ↓reduceIte]
          exact RnHardWall.rows_refl_of_allowed hR (by omega) hkl 0
        · have hx_pos : 0 < x := lt_of_le_of_ne zero_le (Ne.symm hx0)
          have hxy : x ≤ y := Proofs.N61.presented_row_le hR hkl hrow
          have hy_pos : 0 < y := hx_pos.trans_le hxy
          have hy0 : y ≠ 0 := hy_pos.ne'
          have hMx : M + x ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.2 ⟨hx0, hx⟩))
          have hMy : M + y ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.2 ⟨hy0, hy⟩))
          have hM_row : rows k (M + x) (M + y) :=
            (min1_shift_iff_N_all hR hl hM_min1 hk1 hkl hx_pos hy_pos).2 hrow
          have hf_row : rows k (f (M + x)) (f (M + y)) :=
            hf.2 (M + x) hMx (M + y) hMy k hk1 hkl hM_row
          rw [← (hg_pos x hx hx0).2, ← (hg_pos y hy hy0).2] at hf_row
          exact (min1_shift_iff_N_all hR hl hM'_min1 hk1 hkl
            (hg_pos x hx hx0).1 (hg_pos y hy hy0).1).1 hf_row
    have hg_ge : ∀ u ∈ U, u ≤ g u := hIso g hg_cov
    have hr_le_gr : r ≤ g r := hg_ge r (Finset.max'_mem U hU)
    have hM'r_le_f : M' + r ≤ f (M + r) := by
      calc M' + r ≤ M' + g r := (add_le_add_iff_left M').2 hr_le_gr
        _ = f (M + r) := (hg_pos r (Finset.max'_mem U hU) hr0.ne').2
    have hM'_reach_r : rows 1 M' (M' + r) :=
      (rowOneLaws_N hR hl).between hM'_reach_f le_self_add hM'r_le_f
    have hM_le_M' : M ≤ M' := by
      by_contra hlt
      exact hM_least M' (not_le.1 hlt) hM'_min1 hM'_reach_r
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzImg
    · exact hM_le_M'.trans hM'_le_fM
    · obtain ⟨u, hu_erase, rfl⟩ := Finset.mem_image.1 hzImg
      obtain ⟨hu0, huU⟩ := Finset.mem_erase.1 hu_erase
      calc M + u ≤ M' + g u := add_le_add hM_le_M' (hg_ge u huU)
        _ = f (M + u) := (hg_pos u huU hu0).2
  refine ⟨hW_iso, ⟨W, hM_mem, hW_iso⟩, ⟨W, hMr_mem, hW_iso⟩, fun u hu => ?_⟩
  by_cases hu0 : u = 0
  · subst hu0
    rw [add_zero]
    exact ⟨W, hM_mem, hW_iso⟩
  · exact ⟨W, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.2 ⟨hu0, hu⟩)), hW_iso⟩

end LeastMin1Reach

/-! ### 3. Complete Unconditional Elimination of Case B (`H₀ - δ < δ`) at `IsLeastNonPosWall` -/

section CaseBElimination

variable {level : ℕ} {rows : Rows}

/-- In Case B (`H₀ - δ < δ`), every pure-block signed minimal table `(m', T', w')` for `H₀`
must start at `w' 0 = δ`. -/
theorem leastNonPosWall_pureBlock_start_eq_sup_of_sub_lt
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    (hsub : H₀ - prevWallSup rows H₀ < prevWallSup rows H₀)
    {m' : ℕ} {T' : TblN level (m' + 1)} {w' : Fin (m' + 1) → O}
    (hT' : IsSignedMinOf rows level m' T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl rows level m' T' w')
    (hw'_last : w' (Fin.last m') = H₀)
    (hw'_ge : ∀ i : Fin (m' + 1), prevWallSup rows H₀ ≤ w' i) :
    w' ⟨0, Nat.zero_lt_succ m'⟩ = prevWallSup rows H₀ := by
  set δ := prevWallSup rows H₀
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl hmin
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  by_contra hne
  have hδ_lt_w0 : δ < w' ⟨0, Nat.zero_lt_succ m'⟩ :=
    lt_of_le_of_ne (hw'_ge ⟨0, Nat.zero_lt_succ m'⟩) (Ne.symm hne)
  let a : Fin (m' + 1) → O := fun i => w' i - δ
  have ha_spec : ∀ i : Fin (m' + 1), 0 < a i ∧ δ + a i = w' i := by
    intro i
    have hlt : δ < w' i := hδ_lt_w0.trans_le (hw'_mono.monotone (Fin.zero_le i))
    have hadd : δ + a i = w' i := Ordinal.add_sub_cancel_of_le hlt.le
    have hpos : 0 < a i := lt_of_le_of_ne zero_le fun h0 => by
      rw [← h0, add_zero] at hadd
      exact hlt.ne hadd
    exact ⟨hpos, hadd⟩
  have ha_real : RealizesTbl rows level m' T' a := by
    rw [← hw'_real]
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      have hle : a i ≤ a j ↔ w' i ≤ w' j := by
        rw [← (ha_spec i).2, ← (ha_spec j).2, add_le_add_iff_left]
      exact decide_eq_decide.2 hle
    · funext r
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      refine decide_eq_decide.2 ?_
      rw [← (ha_spec i).2, ← (ha_spec j).2]
      exact (min1_shift_iff_N_all hR hl hδ_min1 (by omega) r.isLt
        (ha_spec i).1 (ha_spec j).1).symm
  have hH₀_le : H₀ ≤ a (Fin.last m') := hT'.2 a ha_real
  have ha_last : a (Fin.last m') = H₀ - δ := by simp [a, hw'_last]
  rw [ha_last] at hH₀_le
  exact (hsub.trans hδ_lt).not_ge hH₀_le

/-- In Case B (`H₀ - δ < δ`, `r := H₀ - δ`), no strictly smaller `M < δ` with `Min1 (rows 1) M`
can satisfy `rows 1 M (M + r)`. -/
theorem leastNonPosWall_no_earlier_min1_reach_of_sub_lt
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    (hsub : H₀ - prevWallSup rows H₀ < prevWallSup rows H₀) :
    ∀ M < prevWallSup rows H₀, Min1 (rows 1) M →
      ¬ rows 1 M (M + (H₀ - prevWallSup rows H₀)) := by
  set δ := prevWallSup rows H₀
  set r := H₀ - δ
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl hmin
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  have hδ_prin : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hl hmin
  obtain ⟨m', T', w', hT', hw'_mono, hw'_real, hw'_last, hw'_ge, hw'_row1⟩ :=
    leastNonPosWall_exists_pureBlock_table hR hl hmin
  have hw'0 : w' ⟨0, Nat.zero_lt_succ m'⟩ = δ :=
    leastNonPosWall_pureBlock_start_eq_sup_of_sub_lt hR hl hmin hsub hT'
      hw'_mono hw'_real hw'_last hw'_ge
  intro M hM_lt hM_min1 hM_reach
  let u : Fin (m' + 1) → O := fun i =>
    if i.val = 0 then M else M + (w' i - δ)
  have ha_spec : ∀ i : Fin (m' + 1), 0 < i.val →
      0 < w' i - δ ∧ w' i - δ ≤ r ∧ δ + (w' i - δ) = w' i := by
    intro i hi
    have hlt : δ < w' i := hw'0 ▸ hw'_mono (show (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)) < i from hi)
    have hadd : δ + (w' i - δ) = w' i := Ordinal.add_sub_cancel_of_le hlt.le
    have hpos : 0 < w' i - δ := lt_of_le_of_ne zero_le fun h0 => by
      rw [← h0, add_zero] at hadd
      exact hlt.ne hadd
    have hle_r : w' i - δ ≤ r := by
      have hle_H₀ : δ + (w' i - δ) ≤ δ + r := by
        rw [hadd, Ordinal.add_sub_cancel_of_le hδ_lt.le, ← hw'_last]
        exact hw'_mono.monotone (Fin.le_last i)
      exact (add_le_add_iff_left δ).1 hle_H₀
    exact ⟨hpos, hle_r, hadd⟩
  have hu_mono : StrictMono u := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    by_cases hi0 : i.val = 0
    · have hj_pos : 0 < j.val := by omega
      have hjne : j.val ≠ 0 := by omega
      simp only [u, hi0, hjne, ↓reduceIte]
      exact lt_add_of_pos_right M (ha_spec j hj_pos).1
    · have hi_pos : 0 < i.val := by omega
      have hj_pos : 0 < j.val := by omega
      have hjne : j.val ≠ 0 := by omega
      simp only [u, hi0, hjne, ↓reduceIte]
      have hlt_a : w' i - δ < w' j - δ := by
        have hlt_w : δ + (w' i - δ) < δ + (w' j - δ) := by
          rw [(ha_spec i hi_pos).2.2, (ha_spec j hj_pos).2.2]
          exact hw'_mono hij
        exact (add_lt_add_iff_left δ).1 hlt_w
      exact (add_lt_add_iff_left M).2 hlt_a
  have hu_real : RealizesTbl rows level m' T' u := by
    rw [← hw'_real]
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu_mono.le_iff_le.trans hw'_mono.le_iff_le.symm)
    · funext k
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      refine decide_eq_decide.2 ?_
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · have hi_eq : i = ⟨0, Nat.zero_lt_succ m'⟩ := Fin.ext hi0
        have hj_eq : j = ⟨0, Nat.zero_lt_succ m'⟩ := Fin.ext hj0
        rw [hi_eq, hj_eq]
        exact iff_of_true (RnHardWall.rows_refl_of_allowed hR (by omega) k.isLt _)
          (RnHardWall.rows_refl_of_allowed hR (by omega) k.isLt _)
      · have hj_pos : 0 < j.val := by omega
        simp only [u, hi0, hj0, ↓reduceIte]
        rw [hw'0]
        rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
        · rw [hk0]
          have hM_j : rows 1 M (M + (w' j - δ)) :=
            (rowOneLaws_N hR hl).between hM_reach le_self_add
              ((add_le_add_iff_left M).2 (ha_spec j hj_pos).2.1)
          exact iff_of_true hM_j (hw'_row1 j)
        · have hk2 : 2 ≤ k.val + 1 := by omega
          exact iff_of_false
            (min1_not_rows_ge_two_N hR hl hM_min1 hk2 k.isLt
              (lt_add_of_pos_right M (ha_spec j hj_pos).1))
            (min1_not_rows_ge_two_N hR hl hδ_min1 hk2 k.isLt
              (hw'0 ▸ hw'_mono (show (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)) < j from hj_pos)))
      · have hi_pos : 0 < i.val := by omega
        have hji : j < i := by change j.val < i.val; omega
        exact iff_of_false
          (fun h => (hu_mono hji).not_ge (Proofs.N61.presented_row_le hR k.isLt h))
          (fun h => (hw'_mono hji).not_ge (Proofs.N61.presented_row_le hR k.isLt h))
      · have hi_pos : 0 < i.val := by omega
        have hj_pos : 0 < j.val := by omega
        simp only [u, hi0, hj0, ↓reduceIte]
        have h1 := min1_shift_iff_N_all hR hl hM_min1 (by omega) k.isLt
          (ha_spec i hi_pos).1 (ha_spec j hj_pos).1
        have h2 := min1_shift_iff_N_all hR hl hδ_min1 (by omega) k.isLt
          (ha_spec i hi_pos).1 (ha_spec j hj_pos).1
        rw [(ha_spec i hi_pos).2.2, (ha_spec j hj_pos).2.2] at h2
        exact h1.trans h2.symm
  have hH₀_le : H₀ ≤ u (Fin.last m') := hT'.2 u hu_real
  have hm'_pos : 0 < m' := by
    have h2 := leastNonPosWall_pureBlock_size_ge_three hR hl hmin hT'
    omega
  have hu_last : u (Fin.last m') = M + r := by
    have hne : (Fin.last m').val ≠ 0 := by simp; omega
    simp only [u, hne, ↓reduceIte, hw'_last, r]
  rw [hu_last] at hH₀_le
  have hMr_lt : M + r < H₀ := (hδ_prin hM_lt hsub).trans hδ_lt
  exact hMr_lt.not_ge hH₀_le

/-- **Unconditional Elimination of Case B (`H₀ - δ < δ`) at `IsLeastNonPosWall`:**
For every `1 ≤ level` and every pure `presents (· ≤ level) false rows`, no least non-positive
hard wall `H₀` can satisfy `H₀ - prevWallSup rows H₀ < prevWallSup rows H₀`. -/
theorem leastNonPosWall_not_sub_lt
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    ¬ (H₀ - prevWallSup rows H₀ < prevWallSup rows H₀) := by
  intro hsub
  set δ := prevWallSup rows H₀
  set r := H₀ - δ
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl hmin
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  have ⟨hr0, hr_HW⟩ := leastNonPosWall_sub_hardWall hR hl hmin
  have hr_pos : r ∈ PosMinSet rows level := hmin.2.2 r (hsub.trans hδ_lt) hr_HW
  have hδr : δ + r = H₀ := Ordinal.add_sub_cancel_of_le hδ_lt.le
  have hδ_reach : rows 1 δ (δ + r) := by
    rw [hδr]
    exact leastNonPosWall_rowOne_from_sup_le hR hl hmin hδ_lt.le le_rfl
  have hδ_least : ∀ M' < δ, Min1 (rows 1) M' → ¬ rows 1 M' (M' + r) :=
    leastNonPosWall_no_earlier_min1_reach_of_sub_lt hR hl hmin hsub
  have hH₀_pos : H₀ ∈ PosMinSet rows level := by
    rw [← hδr]
    exact least_min1_reach_posMinSet hR hl hδ_min1 hr0 hδ_reach hδ_least hr_pos
  exact hmin.2.1 hH₀_pos

/-- **Unconditional Absorption Theorem for `IsLeastNonPosWall` (`leastNonPosWall_absorb_sup`):**
For every `1 ≤ level` and every pure `presents (· ≤ level) false rows`, every least non-positive
hard wall `H₀` absorbs `δ := prevWallSup rows H₀`:
`H₀ - δ = H₀`, `δ + H₀ = H₀`, and `δ * ω ≤ H₀`. -/
theorem leastNonPosWall_absorb_sup
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    H₀ - prevWallSup rows H₀ = H₀ ∧
    prevWallSup rows H₀ + H₀ = H₀ ∧
    prevWallSup rows H₀ * ω ≤ H₀ := by
  rcases leastNonPosWall_dichotomy hR hl hmin with hB | hA
  · exact absurd hB.1 (leastNonPosWall_not_sub_lt hR hl hmin)
  · exact hA

end CaseBElimination

/-! ### 4. Unconditional Consequences for Pure-Block Signed Minimal Tables & `IsoCoreN` Branch 1 -/

section Consequences

variable {level : ℕ} {rows : Rows}

/-- For `2 ≤ level`, in any pure-block signed minimal table `(m' + 1, T', w')` witnessing
`IsLeastNonPosWall rows level H₀`, if the strict suffix `w' ∘ Fin.succ` admits a realization
with top `< δ` (which holds automatically for every minimum-cardinality signed minimal table),
then `δ < w' 0`, `¬ Min1 (rows 1) (w' 0)`, and `∃ j, 0 < j.val ∧ rows 2 (w' 0) (w' j)`. -/
theorem leastNonPosWall_strict_bottom_and_rowTwo_of_suffix_lt_sup
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m' : ℕ} {T' : TblN level (m' + 2)} {w' : Fin (m' + 2) → O}
    (hT' : IsSignedMinOf rows level (m' + 1) T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl rows level (m' + 1) T' w')
    (hw'_ge : ∀ i : Fin (m' + 2), prevWallSup rows H₀ ≤ w' i)
    (hw'_row1_from_0 : ∀ j : Fin (m' + 2), rows 1 (w' 0) (w' j))
    (hsuf_lt : ∃ u : Fin (m' + 1) → O,
      tblN rows level (m' + 1) (ext0 u) = tblN rows level (m' + 1) (ext0 (fun i => w' i.succ)) ∧
      u (Fin.last m') < prevWallSup rows H₀) :
    prevWallSup rows H₀ < w' 0 ∧
    ¬ Min1 (rows 1) (w' 0) ∧
    ∃ j : Fin (m' + 2), 0 < j.val ∧ rows 2 (w' 0) (w' j) := by
  have hl : 1 ≤ level := by omega
  set δ := prevWallSup rows H₀
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl hmin
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  have hδ_prin : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hl hmin
  have hδ_lim : IsLimitOfHardWalls rows δ := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  have h1_lt_δ : (1 : O) < δ := by
    obtain ⟨W, h0W, hWδ, _⟩ := hδ_lim.2 0 hδ_lim.1
    exact (Order.one_le_iff_pos.2 h0W).trans_lt hWδ
  have hno_pure : ¬ (∀ j : Fin (m' + 2), 0 < j.val → ¬ rows 2 (w' 0) (w' j)) := by
    intro hpure
    obtain ⟨u, hu_tbl, hu_lt_δ⟩ := hsuf_lt
    have hu_mono : StrictMono u := by
      intro i j hij
      have hle_eq := congrArg Prod.fst (congrFun (congrFun hu_tbl i) j)
      have hge_eq := congrArg Prod.fst (congrFun (congrFun hu_tbl j) i)
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
        decide_eq_decide] at hle_eq hge_eq
      have hmono_suf : StrictMono (fun t : Fin (m' + 1) => w' t.succ) :=
        fun a b hab => hw'_mono (Fin.succ_lt_succ_iff.2 hab)
      exact lt_of_le_not_ge (hle_eq.2 (hmono_suf hij).le) (fun h => (hmono_suf hij).not_ge (hge_eq.1 h))
    have hu_iff : ∀ (i j : Fin (m' + 1)) (k : Fin level),
        rows (k.val + 1) (u i) (u j) ↔ rows (k.val + 1) (w' i.succ) (w' j.succ) := by
      intro i j k
      have h := congrFun (congrArg Prod.snd (congrFun (congrFun hu_tbl i) j)) k
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
        decide_eq_decide] at h
      exact h
    let v : Fin (m' + 2) → O := fun i =>
      if hi : i.val = 0 then δ else δ + (1 + u ⟨i.val - 1, by omega⟩)
    have hv_mono : StrictMono v := by
      intro i j hij
      have hij_val : i.val < j.val := hij
      by_cases hi0 : i.val = 0
      · have hj0 : j.val ≠ 0 := by omega
        simp only [v, hi0, hj0, ↓reduceDIte]
        exact lt_add_of_pos_right δ (zero_lt_one.trans_le le_self_add)
      · have hj0 : j.val ≠ 0 := by omega
        simp only [v, hi0, hj0, ↓reduceDIte]
        exact (add_lt_add_iff_left δ).2 ((add_lt_add_iff_left 1).2
          (hu_mono (show (⟨i.val - 1, by omega⟩ : Fin (m' + 1)) < ⟨j.val - 1, by omega⟩ by
            change i.val - 1 < j.val - 1; omega)))
    have hv_lt_H₀ : ∀ i : Fin (m' + 2), v i < H₀ := by
      intro i
      by_cases hi0 : i.val = 0
      · simp only [v, hi0, ↓reduceDIte]; exact hδ_lt
      · simp only [v, hi0, ↓reduceDIte]
        have hu_le : u ⟨i.val - 1, by omega⟩ ≤ u (Fin.last m') :=
          hu_mono.monotone (Fin.le_last _)
        have h1u_lt : 1 + u ⟨i.val - 1, by omega⟩ < δ :=
          hδ_prin h1_lt_δ (hu_le.trans_lt hu_lt_δ)
        have hδH₀ : δ + H₀ = H₀ := (leastNonPosWall_absorb_sup hR hl hmin).2.1
        calc δ + (1 + u ⟨i.val - 1, by omega⟩) < δ + δ := (add_lt_add_iff_left δ).2 h1u_lt
          _ < δ + H₀ := (add_lt_add_iff_left δ).2 hδ_lt
          _ = H₀ := hδH₀
    have hv_real : RealizesTbl rows level (m' + 1) T' v := by
      rw [← hw'_real]
      funext i j
      refine Prod.ext ?_ ?_
      · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
        exact decide_eq_decide.2 (hv_mono.le_iff_le.trans hw'_mono.le_iff_le.symm)
      · funext k
        simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
        refine decide_eq_decide.2 ?_
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · have hi_eq : i = 0 := Fin.ext hi0
          have hj_eq : j = 0 := Fin.ext hj0
          rw [hi_eq, hj_eq]
          exact iff_of_true (RnHardWall.rows_refl_of_allowed hR (by omega) k.isLt _)
            (RnHardWall.rows_refl_of_allowed hR (by omega) k.isLt _)
        · have hj_pos : 0 < j.val := by omega
          simp only [v, hi0, hj0, ↓reduceDIte]
          rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
          · rw [hk0]
            have hδ_le_v : δ ≤ δ + (1 + u ⟨j.val - 1, by omega⟩) := le_self_add
            have hv_le_H₀ : δ + (1 + u ⟨j.val - 1, by omega⟩) ≤ H₀ := by
              have := (hv_lt_H₀ j).le
              simp only [v, hj0, ↓reduceDIte] at this
              exact this
            exact iff_of_true
              (leastNonPosWall_rowOne_from_sup_le hR hl hmin hδ_le_v hv_le_H₀)
              (hw'_row1_from_0 j)
          · have hk2 : 2 ≤ k.val + 1 := by omega
            refine iff_of_false
              (min1_not_rows_ge_two_N hR hl hδ_min1 hk2 k.isLt
                (lt_add_of_pos_right δ (zero_lt_one.trans_le le_self_add)))
              (fun h => hpure j hj_pos (Proofs.N61.presented_row_down hR hl2 k.isLt hk2 h))
        · have hji : j < i := by change j.val < i.val; omega
          exact iff_of_false
            (fun h => (hv_mono hji).not_ge (Proofs.N61.presented_row_le hR k.isLt h))
            (fun h => (hw'_mono hji).not_ge (Proofs.N61.presented_row_le hR k.isLt h))
        · simp only [v, hi0, hj0, ↓reduceDIte]
          have h1i : (0 : O) < 1 + u ⟨i.val - 1, by omega⟩ := zero_lt_one.trans_le le_self_add
          have h1j : (0 : O) < 1 + u ⟨j.val - 1, by omega⟩ := zero_lt_one.trans_le le_self_add
          rw [min1_shift_iff_N_all hR hl hδ_min1 (by omega) k.isLt h1i h1j]
          rw [shift_iff_N_all hR hl (hardWall_one hR hl) (by omega) k.isLt]
          have his : (⟨i.val - 1, by omega⟩ : Fin (m' + 1)).succ = i := by
            ext; simp; omega
          have hjs : (⟨j.val - 1, by omega⟩ : Fin (m' + 1)).succ = j := by
            ext; simp; omega
          simpa [his, hjs] using hu_iff ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ k
    exact (hv_lt_H₀ (Fin.last (m' + 1))).not_ge (hT'.2 v hv_real)
  push Not at hno_pure
  obtain ⟨j, hj_pos, hj_row2⟩ := hno_pure
  have hnot_min1 : ¬ Min1 (rows 1) (w' 0) := fun hmin1 =>
    min1_not_rows_ge_two_N hR hl hmin1 le_rfl hl2
      (hw'_mono (show (0 : Fin (m' + 2)) < j from hj_pos)) hj_row2
  have hδ_lt_w0 : δ < w' 0 :=
    lt_of_le_of_ne (hw'_ge 0) (fun heq => hnot_min1 (heq ▸ hδ_min1))
  exact ⟨hδ_lt_w0, hnot_min1, j, hj_pos, hj_row2⟩

/-- **Branch-1 `IsoCoreN` reach constraint:**
If `α₀` is the least ordinal outside `IsoCoreN rows level` (`1 ≤ level`) with `Min1 (rows 1) α₀`,
and `H₀` is a hard wall with `rows 1 α₀ H₀` and `r := H₀ - α₀ < α₀`:
1. Either `H₀ ∈ PosMinSet rows level`, or `∃ M < α₀, Min1 (rows 1) M ∧ rows 1 M (M + r)`.
2. Moreover, if `r` is the maximum of some nonempty `level`-isominimal finite set `U`, then
   `∃ M < α₀, Min1 (rows 1) M ∧ rows 1 M (M + r)` holds unconditionally. -/
theorem leastOutside_branch1_reach_constraint
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {α₀ H₀ : O} (hα₀_not : α₀ ∉ IsoCoreN rows level)
    (hα₀_below : ∀ β < α₀, β ∈ IsoCoreN rows level)
    (hα₀_min1 : Min1 (rows 1) α₀)
    (hH₀_wall : HardWall rows H₀) (hα₀_lt : α₀ < H₀) (hα₀_reach : rows 1 α₀ H₀)
    (hr_lt : H₀ - α₀ < α₀) :
    (H₀ ∈ PosMinSet rows level ∨
      ∃ M < α₀, Min1 (rows 1) M ∧ rows 1 M (M + (H₀ - α₀))) ∧
    ((∃ (U : Finset O) (hU : U.Nonempty),
        IsominimalN rows level U ∧ U.max' hU = H₀ - α₀) →
      ∃ M < α₀, Min1 (rows 1) M ∧ rows 1 M (M + (H₀ - α₀))) := by
  set r := H₀ - α₀
  have hαr : α₀ + r = H₀ := Ordinal.add_sub_cancel_of_le hα₀_lt.le
  have hr0 : 0 < r := lt_of_le_of_ne zero_le fun h0 => by
    rw [← h0, add_zero] at hαr; exact hα₀_lt.ne hαr
  have hr_wall : HardWall rows r := hardWall_of_min1_add_N hR hl hα₀_min1 hr0 (hαr ▸ hH₀_wall)
  have hr_pos : r ∈ PosMinSet rows level :=
    hardWall_mem_posMinSet_of_mem_isoCoreN hR hl hr_wall (hα₀_below r hr_lt)
  constructor
  · by_cases hex : ∃ M < α₀, Min1 (rows 1) M ∧ rows 1 M (M + r)
    · exact Or.inr hex
    · left
      push Not at hex
      rw [← hαr]
      exact least_min1_reach_posMinSet hR hl hα₀_min1 hr0 (hαr.symm ▸ hα₀_reach) hex hr_pos
  · rintro ⟨U, hU, hIso, hmax⟩
    by_contra hno
    push Not at hno
    have hres := least_min1_reach_isominimalN hR hl hU hIso hα₀_min1
      (hmax.symm ▸ hr0) (hmax.symm ▸ (hαr.symm ▸ hα₀_reach))
      (fun M hM hM1 => hmax.symm ▸ hno M hM hM1)
    exact hα₀_not hres.2.1

end Consequences

/-! ### 5. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaPlus2 : NONote := ⟨ONote.oadd nOne.val 1 nTwo.val, by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmegaSqPlus2 : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaSqPlus3 : NONote := ⟨ONote.oadd nTwo.val 1 (ONote.oadd ONote.zero 3 ONote.zero), by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaPlusOmegaPlus1 : NONote :=
  ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩
private def nOmegaPowOmegaPlusOmegaPlus2 : NONote :=
  ⟨ONote.oadd nOmega.val 1 nOmegaPlus2.val, by decide⟩

/-- `< ε₀` calibration via `R1Calculator`: `ω` is the least `Min1` reaching `+ 1`,
`ω²` is the least `Min1` reaching `+ 2`, and `ω^ω` is the least `Min1` reaching `+ (ω + 1)`. -/
theorem r1calc_caseb_checks :
    endpoint nOmega.val = nOmegaPlus1.val ∧
    intervalCheck nOmega nOmegaPlus1 = true ∧
    intervalCheck nOmega nOmegaPlus2 = false ∧
    endpoint nOmegaSq.val = nOmegaSqPlus2.val ∧
    intervalCheck nOmegaSq nOmegaSqPlus2 = true ∧
    intervalCheck nOmegaSq nOmegaSqPlus3 = false ∧
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaPlusOmegaPlus1.val ∧
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOmegaPlus1 = true ∧
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOmegaPlus2 = false := by
  decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3CaseBElimination

#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.min1_shift_iff_N_all
#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.eq_zero_of_rows_zero
#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.least_min1_reach_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.least_min1_reach_isominimalN
#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.leastNonPosWall_pureBlock_start_eq_sup_of_sub_lt
#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.leastNonPosWall_no_earlier_min1_reach_of_sub_lt
#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.leastNonPosWall_not_sub_lt
#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.leastNonPosWall_absorb_sup
#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.leastNonPosWall_strict_bottom_and_rowTwo_of_suffix_lt_sup
#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.leastOutside_branch1_reach_constraint
#print axioms LogicUnity.CrossRepo.Walls3CaseBElimination.r1calc_caseb_checks
