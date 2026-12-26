-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3GlobalBoundBarrier; 518 of 939 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.DotWallsPositiveCode

/-! # Walls3GlobalBoundBarrier

21 of the 47 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3GlobalBoundBarrier:
`O`, `wallSup_eq_coreBoundN_iff`, `wallSup_eq_coreBoundN_iff_rowOne_all`, `zero_mem_posMinSet`,
`add_one_mem_posMinSet`, `IsLeastNonPosWall`, `exists_leastNonPosWall_of_not_hardWallConverseN`,
`prevWallSup`, `leastNonPosWall_sup_isLimitOfHardWalls`, `leastNonPosWall_sup_lt`,
`leastNonPosWall_no_hardWall_between`, `leastNonPosWall_rowOne_from_sup`, `leastNonPosWall_sup_min1`,
`leastNonPosWall_sup_isPrincipal`, `posPart`.
-/

namespace LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)

open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma rows_le_of_presents {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_of_presents {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma hardWall_not_rows {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := by
  intro h
  exact hH u hu y hy (Proofs.N61.presented_row_down hR hl hkl hk1 h)

section LimitWallExclusion

variable {rows : Rows} {level : ℕ}

/-- **Limit-wall exclusion (`not_hardWall_of_isLimitOfHardWalls`):**
No strict limit of hard walls is itself a hard wall, in any pure `R_level` (`level ≥ 1`).
Strengthens `RnHardWall.not_valueIs_of_limit_hardWalls` from positive code values to all
hard walls (= signed minima). -/
theorem not_hardWall_of_isLimitOfHardWalls
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {σ : O} (hlim : IsLimitOfHardWalls rows σ) : ¬ HardWall rows σ := by
  intro hσ
  have hS : σ ∈ SignedMinSet rows level := hardWall_subset_signedMinSet hR hl hσ
  obtain ⟨m, T, ⟨μ, hμ_mono, hμ_real, hμ_last⟩, hmin⟩ := hS
  cases m with
  | zero =>
    let ν : Fin 1 → O := fun _ => 0
    have hν_real : RealizesTbl rows level 0 T ν := by
      rw [← hμ_real]
      funext i j
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi; subst hj
      refine Prod.ext (by simp [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, ν]) ?_
      funext r
      have h1 : rows (r.val + 1) 0 0 := rows_refl_of_presents hR (by omega) (by omega) 0
      have h2 : rows (r.val + 1) (μ 0) (μ 0) :=
        rows_refl_of_presents hR (by omega) (by omega) (μ 0)
      simp [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, ν, h1, h2]
    have hle : σ ≤ 0 := hmin ν hν_real
    exact hlim.1.not_ge hle
  | succ m' =>
    let prev : Fin (m' + 2) := ⟨m', by omega⟩
    let last : Fin (m' + 2) := Fin.last (m' + 1)
    have hprev_lt : μ prev < σ := by
      rw [← hμ_last]
      exact hμ_mono (show prev < last from Nat.lt_succ_self m')
    obtain ⟨H, hprev_H, hH_lt, hH_wall⟩ := hlim.2 (μ prev) hprev_lt
    obtain ⟨H', hH_H', hH'_lt, _⟩ := hlim.2 H hH_lt
    have hH1_lt : H + 1 < σ := (Order.add_one_le_of_lt hH_H').trans_lt hH'_lt
    let ν : Fin (m' + 2) → O := fun i => if i = last then H + 1 else μ i
    have hν_last : ν last = H + 1 := by simp [ν]
    have hν_ne : ∀ i : Fin (m' + 2), i ≠ last → ν i = μ i := fun i hi => by simp [ν, hi]
    have hν_mono : StrictMono ν := by
      intro i j hij
      have hi_ne : i ≠ last := by
        intro h; subst h
        exact (Fin.le_last j).not_gt hij
      rw [hν_ne i hi_ne]
      by_cases hj : j = last
      · rw [hj, hν_last]
        have hi_le : i ≤ prev := by
          change i.val ≤ m'
          have hne : i.val ≠ m' + 1 := fun h => hi_ne (Fin.ext h)
          have := i.isLt
          omega
        exact (hμ_mono.monotone hi_le).trans_lt (hprev_H.trans (lt_add_one H))
      · rw [hν_ne j hj]
        exact hμ_mono hij
    have hν_real : RealizesTbl rows level (m' + 1) T ν := by
      rw [← hμ_real]
      funext i j
      refine Prod.ext ?_ ?_
      · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
        exact decide_eq_decide.2 (hν_mono.le_iff_le.trans hμ_mono.le_iff_le.symm)
      · funext r
        simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
        have hr1 : 1 ≤ r.val + 1 := by omega
        have hrl : r.val + 1 ≤ level := by omega
        apply decide_eq_decide.2
        by_cases hi : i = last <;> by_cases hj : j = last
        · subst hi; subst hj
          simp [rows_refl_of_presents hR hr1 hrl]
        · subst hi
          have hlt_j : j < last := lt_of_le_of_ne (Fin.le_last j) hj
          constructor
          · intro h
            exact absurd (rows_le_of_presents hR hrl h) (hν_mono hlt_j).not_ge
          · intro h
            exact absurd (rows_le_of_presents hR hrl h) (hμ_mono hlt_j).not_ge
        · subst hj
          rw [hν_ne i hi, hν_last, hμ_last]
          have hi_le : i ≤ prev := by
            change i.val ≤ m'
            have hne : i.val ≠ m' + 1 := fun h => hi (Fin.ext h)
            have := i.isLt
            omega
          have hμi_le : μ i ≤ H := ((hμ_mono.monotone hi_le).trans_lt hprev_H).le
          have hL : ¬ rows (r.val + 1) (μ i) (H + 1) :=
            hardWall_not_rows hR hl hH_wall hr1 hrl hμi_le (lt_add_one H)
          have hR' : ¬ rows (r.val + 1) (μ i) σ :=
            hardWall_not_rows hR hl hH_wall hr1 hrl hμi_le hH_lt
          exact ⟨fun h => absurd h hL, fun h => absurd h hR'⟩
        · rw [hν_ne i hi, hν_ne j hj]
    have hle : σ ≤ H + 1 := by
      have h := hmin ν hν_real
      change σ ≤ ν last at h
      rwa [hν_last] at h
    exact hH1_lt.not_ge hle

end LimitWallExclusion

section GlobalBoundCharacterization

variable {rows : Rows} {level : ℕ}

/-- `wallSup rows = coreBoundN level` iff every hard wall lies strictly below `coreBoundN level`. -/
theorem wallSup_eq_coreBoundN_iff
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    wallSup rows = coreBoundN level ↔ ∀ H, HardWall rows H → H < coreBoundN level := by
  constructor
  · intro hEq H hH
    rw [← hEq]
    exact lt_wallSup_of_hardWall hR hl hH
  · intro hall
    apply le_antisymm
    · have h0W : HardWall rows 0 :=
        signedMinSet_subset_hardWall hR hl (zero_mem_signedMinSet rows level)
      exact csSup_le ⟨0, h0W⟩ fun H hH => (hall H hH).le
    · exact coreBoundN_le_wallSup hR hl

/-- `wallSup rows = coreBoundN level` iff row 1 reflects every ordinal `≥ coreBoundN level`
down to `coreBoundN level`. -/
theorem wallSup_eq_coreBoundN_iff_rowOne_all
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    wallSup rows = coreBoundN level ↔
      ∀ y, coreBoundN level ≤ y → rows 1 (coreBoundN level) y := by
  constructor
  · intro hEq y hy
    rw [← hEq] at hy ⊢
    exact wallSup_rowOne_all hR hl hy
  · intro hrow
    rw [wallSup_eq_coreBoundN_iff hR hl]
    intro H hH
    by_contra hge
    push Not at hge
    exact hH (coreBoundN level) hge (H + 1) (lt_add_one H)
      (hrow (H + 1) (hge.trans (lt_add_one H).le))

end GlobalBoundCharacterization

section PosMinSetAdditive

variable {rows : Rows} {level : ℕ}

theorem zero_mem_posMinSet
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    (0 : O) ∈ PosMinSet rows level := by
  rw [posMinSet_eq_canonicalRange hl hR]
  exact RnGeneralKappaRecursion.zero_mem_canonicalRangeN hl

theorem add_one_mem_posMinSet
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : H ∈ PosMinSet rows level) :
    H + 1 ∈ PosMinSet rows level := by
  rw [posMinSet_eq_canonicalRange hl hR] at hH ⊢
  exact RnGeneralKappaRecursion.add_one_mem_canonicalRangeN hH

/-- **Additive closure of `PosMinSet` (`posMinSet_add_of_mem`):**
For every `level ≥ 1` and pure `presents (· ≤ level) false rows`, `PosMinSet rows level`
(= `canonicalRange level`) is closed under ordinal addition. -/
theorem posMinSet_add_of_mem
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₁ H₂ : O} (h₁ : H₁ ∈ PosMinSet rows level) (h₂ : H₂ ∈ PosMinSet rows level) :
    H₁ + H₂ ∈ PosMinSet rows level := by
  have hH₁_wall : HardWall rows H₁ :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level h₁)
  obtain ⟨m₁, D₁, ⟨w₁, hw₁_sat, hw₁_last⟩, hmin₁⟩ := h₁
  obtain ⟨m₂, D₂, ⟨w₂, hw₂_sat, hw₂_last⟩, hmin₂⟩ := h₂
  by_cases hw₂0 : w₂ 0 = 0
  · -- Glue the top of `D₁` (index `m₁`) to the bottom of `D₂` (index `0`).
    let D : PosDemand level (m₁ + m₂) := fun i j r =>
      (if hi : i.val ≤ m₁ then if hj : j.val ≤ m₁ then D₁ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r else false else false) ||
      (if hi : m₁ ≤ i.val then if hj : m₁ ≤ j.val then D₂ ⟨i.val - m₁, by omega⟩ ⟨j.val - m₁, by omega⟩ r else false else false)
    let w : Fin (m₁ + m₂ + 1) → O := fun i =>
      if hi : i.val ≤ m₁ then w₁ ⟨i.val, by omega⟩ else H₁ + w₂ ⟨i.val - m₁, by omega⟩
    have hw_le : ∀ i : Fin (m₁ + m₂ + 1), (hi : i.val ≤ m₁) → w i = w₁ ⟨i.val, by omega⟩ :=
      fun i hi => by simp [w, hi]
    have hw_ge : ∀ i : Fin (m₁ + m₂ + 1), (hi : m₁ ≤ i.val) → w i = H₁ + w₂ ⟨i.val - m₁, by omega⟩ := by
      intro i hi
      by_cases hle : i.val ≤ m₁
      · have hEq : i.val = m₁ := le_antisymm hle hi
        simp only [w, hle, ↓reduceDIte]
        have h1 : (⟨i.val, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext hEq
        have h2 : (⟨i.val - m₁, by omega⟩ : Fin (m₂ + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [h1, h2, hw₁_last, hw₂0, add_zero]
      · simp [w, hle]
    have hw_mono : StrictMono w := by
      intro i j hij
      by_cases hi : i.val ≤ m₁ <;> by_cases hj : j.val ≤ m₁
      · rw [hw_le i hi, hw_le j hj]
        exact hw₁_sat.1 hij
      · have hj_gt : m₁ < j.val := Nat.lt_of_not_le hj
        rw [hw_le i hi, hw_ge j hj_gt.le]
        have h1 : w₁ ⟨i.val, by omega⟩ ≤ H₁ := by
          rw [← hw₁_last]; exact hw₁_sat.1.monotone (Fin.le_last _)
        have h2 : H₁ < H₁ + w₂ ⟨j.val - m₁, by omega⟩ := by
          have hpos : 0 < w₂ ⟨j.val - m₁, by omega⟩ := by
            rw [← hw₂0]
            exact hw₂_sat.1 (show (0 : Fin (m₂ + 1)) < ⟨j.val - m₁, by omega⟩ by
              change 0 < j.val - m₁; omega)
          simpa using (add_lt_add_iff_left H₁).2 hpos
        exact h1.trans_lt h2
      · exfalso
        have : j.val < i.val := lt_of_le_of_lt hj (Nat.lt_of_not_le hi)
        exact (not_lt.2 this.le) hij
      · have hi_ge : m₁ ≤ i.val := le_of_not_ge hi
        have hj_ge : m₁ ≤ j.val := le_of_not_ge hj
        rw [hw_ge i hi_ge, hw_ge j hj_ge]
        exact (add_lt_add_iff_left H₁).2 (hw₂_sat.1 (by
          change i.val - m₁ < j.val - m₁
          have := (show i.val < j.val from hij)
          omega))
    have hw_sat : SatPos rows level (m₁ + m₂) D w := by
      refine ⟨hw_mono, fun i j r hD => ?_⟩
      simp only [D, Bool.or_eq_true] at hD
      rcases hD with hD1 | hD2
      · split_ifs at hD1 with hi hj
        rw [hw_le i hi, hw_le j hj]
        exact hw₁_sat.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r hD1
      · split_ifs at hD2 with hi hj
        rw [hw_ge i hi, hw_ge j hj]
        have hrow := hw₂_sat.2 ⟨i.val - m₁, by omega⟩ ⟨j.val - m₁, by omega⟩ r hD2
        have hle := rows_le_of_presents hR (by omega : r.val + 1 ≤ level) hrow
        exact (shift_iff_N hR hl hH₁_wall _ _ hle (r.val + 1) (by omega) (by omega)).2 hrow
    have hw_last : w (Fin.last (m₁ + m₂)) = H₁ + H₂ := by
      rw [hw_ge (Fin.last (m₁ + m₂)) (by simp [Fin.last])]
      have hidx : (⟨(Fin.last (m₁ + m₂)).val - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ :=
        Fin.ext (by simp [Fin.last])
      rw [hidx, hw₂_last]
    refine ⟨m₁ + m₂, D, ⟨w, hw_sat, hw_last⟩, fun v hv => ?_⟩
    let v₁ : Fin (m₁ + 1) → O := fun i => v ⟨i.val, by omega⟩
    have hv₁_sat : SatPos rows level m₁ D₁ v₁ := by
      refine ⟨fun i j hij => hv.1 hij, fun i j r hD1 => ?_⟩
      have hD : D ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r = true := by
        simp only [D, Bool.or_eq_true]
        left
        have hi : i.val ≤ m₁ := by omega
        have hj : j.val ≤ m₁ := by omega
        simp [hi, hj, hD1]
      exact hv.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r hD
    have hH₁_le : H₁ ≤ v ⟨m₁, by omega⟩ := hmin₁ v₁ hv₁_sat
    let u : Fin (m₂ + 1) → O := fun j => v ⟨m₁ + j.val, by omega⟩ - H₁
    have hu_add : ∀ j : Fin (m₂ + 1), H₁ + u j = v ⟨m₁ + j.val, by omega⟩ := fun j =>
      Ordinal.add_sub_cancel_of_le (hH₁_le.trans (hv.1.monotone (show (⟨m₁, by omega⟩ : Fin (m₁ + m₂ + 1)) ≤ ⟨m₁ + j.val, by omega⟩ by
        change m₁ ≤ m₁ + j.val; omega)))
    have hu_sat : SatPos rows level m₂ D₂ u := by
      refine ⟨fun i j hij => ?_, fun i j r hD2 => ?_⟩
      · exact (add_lt_add_iff_left H₁).1 (by
          rw [hu_add i, hu_add j]
          exact hv.1 (by change m₁ + i.val < m₁ + j.val; exact Nat.add_lt_add_left hij m₁))
      · have hD : D ⟨m₁ + i.val, by omega⟩ ⟨m₁ + j.val, by omega⟩ r = true := by
          simp only [D, Bool.or_eq_true]
          right
          have hi : m₁ ≤ m₁ + i.val := Nat.le_add_right m₁ i.val
          have hj : m₁ ≤ m₁ + j.val := Nat.le_add_right m₁ j.val
          simp [hi, hj, hD2]
        have hrow := hv.2 ⟨m₁ + i.val, by omega⟩ ⟨m₁ + j.val, by omega⟩ r hD
        rw [← hu_add i, ← hu_add j] at hrow
        have hle : u i ≤ u j := (add_le_add_iff_left H₁).1 (rows_le_of_presents hR (by omega) hrow)
        exact (shift_iff_N hR hl hH₁_wall _ _ hle (r.val + 1) (by omega) (by omega)).1 hrow
    have hH₂_le : H₂ ≤ u (Fin.last m₂) := hmin₂ u hu_sat
    have hle := (add_le_add_iff_left H₁).2 hH₂_le
    rw [hu_add (Fin.last m₂)] at hle
    exact hle
  · -- `0 < w₂ 0`: take the disjoint concatenation on `(m₁ + 1) + (m₂ + 1)` points.
    have hw₂0_pos : 0 < w₂ 0 := pos_iff_ne_zero.2 hw₂0
    let D : PosDemand level (m₁ + m₂ + 1) := fun i j r =>
      (if hi : i.val ≤ m₁ then if hj : j.val ≤ m₁ then D₁ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r else false else false) ||
      (if hi : m₁ + 1 ≤ i.val then if hj : m₁ + 1 ≤ j.val then D₂ ⟨i.val - (m₁ + 1), by omega⟩ ⟨j.val - (m₁ + 1), by omega⟩ r else false else false)
    let w : Fin (m₁ + m₂ + 2) → O := fun i =>
      if hi : i.val ≤ m₁ then w₁ ⟨i.val, by omega⟩ else H₁ + w₂ ⟨i.val - (m₁ + 1), by omega⟩
    have hw_le : ∀ i : Fin (m₁ + m₂ + 2), (hi : i.val ≤ m₁) → w i = w₁ ⟨i.val, by omega⟩ :=
      fun i hi => by simp [w, hi]
    have hw_gt : ∀ i : Fin (m₁ + m₂ + 2), (hi : m₁ + 1 ≤ i.val) → w i = H₁ + w₂ ⟨i.val - (m₁ + 1), by omega⟩ := by
      intro i hi
      have hnot : ¬ i.val ≤ m₁ := by omega
      simp [w, hnot]
    have hw_mono : StrictMono w := by
      intro i j hij
      by_cases hi : i.val ≤ m₁ <;> by_cases hj : j.val ≤ m₁
      · rw [hw_le i hi, hw_le j hj]
        exact hw₁_sat.1 hij
      · have hj_ge : m₁ + 1 ≤ j.val := by omega
        rw [hw_le i hi, hw_gt j hj_ge]
        have h1 : w₁ ⟨i.val, by omega⟩ ≤ H₁ := by
          rw [← hw₁_last]; exact hw₁_sat.1.monotone (Fin.le_last _)
        have h2 : H₁ < H₁ + w₂ ⟨j.val - (m₁ + 1), by omega⟩ := by
          have hpos : 0 < w₂ ⟨j.val - (m₁ + 1), by omega⟩ :=
            hw₂0_pos.trans_le (hw₂_sat.1.monotone (Fin.zero_le _))
          simpa using (add_lt_add_iff_left H₁).2 hpos
        exact h1.trans_lt h2
      · exfalso
        have : j.val < i.val := by omega
        exact (not_lt.2 this.le) hij
      · have hi_ge : m₁ + 1 ≤ i.val := by omega
        have hj_ge : m₁ + 1 ≤ j.val := by omega
        rw [hw_gt i hi_ge, hw_gt j hj_ge]
        exact (add_lt_add_iff_left H₁).2 (hw₂_sat.1 (by
          change i.val - (m₁ + 1) < j.val - (m₁ + 1)
          have := (show i.val < j.val from hij)
          omega))
    have hw_sat : SatPos rows level (m₁ + m₂ + 1) D w := by
      refine ⟨hw_mono, fun i j r hD => ?_⟩
      simp only [D, Bool.or_eq_true] at hD
      rcases hD with hD1 | hD2
      · split_ifs at hD1 with hi hj
        rw [hw_le i hi, hw_le j hj]
        exact hw₁_sat.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r hD1
      · split_ifs at hD2 with hi hj
        rw [hw_gt i hi, hw_gt j hj]
        have hrow := hw₂_sat.2 ⟨i.val - (m₁ + 1), by omega⟩ ⟨j.val - (m₁ + 1), by omega⟩ r hD2
        have hle := rows_le_of_presents hR (by omega : r.val + 1 ≤ level) hrow
        exact (shift_iff_N hR hl hH₁_wall _ _ hle (r.val + 1) (by omega) (by omega)).2 hrow
    have hw_last : w (Fin.last (m₁ + m₂ + 1)) = H₁ + H₂ := by
      rw [hw_gt (Fin.last (m₁ + m₂ + 1)) (by simp [Fin.last])]
      have hidx : (⟨(Fin.last (m₁ + m₂ + 1)).val - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ :=
        Fin.ext (by dsimp [Fin.last]; omega)
      rw [hidx, hw₂_last]
    refine ⟨m₁ + m₂ + 1, D, ⟨w, hw_sat, hw_last⟩, fun v hv => ?_⟩
    let v₁ : Fin (m₁ + 1) → O := fun i => v ⟨i.val, by omega⟩
    have hv₁_sat : SatPos rows level m₁ D₁ v₁ := by
      refine ⟨fun i j hij => hv.1 hij, fun i j r hD1 => ?_⟩
      have hD : D ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r = true := by
        simp only [D, Bool.or_eq_true]
        left
        have hi : i.val ≤ m₁ := by omega
        have hj : j.val ≤ m₁ := by omega
        simp [hi, hj, hD1]
      exact hv.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r hD
    have hH₁_le : H₁ ≤ v ⟨m₁, by omega⟩ := hmin₁ v₁ hv₁_sat
    let u : Fin (m₂ + 1) → O := fun j => v ⟨m₁ + 1 + j.val, by omega⟩ - H₁
    have hu_add : ∀ j : Fin (m₂ + 1), H₁ + u j = v ⟨m₁ + 1 + j.val, by omega⟩ := fun j =>
      Ordinal.add_sub_cancel_of_le (hH₁_le.trans (hv.1.monotone (show (⟨m₁, by omega⟩ : Fin (m₁ + m₂ + 2)) ≤ ⟨m₁ + 1 + j.val, by omega⟩ by
        change m₁ ≤ m₁ + 1 + j.val; omega)))
    have hu_sat : SatPos rows level m₂ D₂ u := by
      refine ⟨fun i j hij => ?_, fun i j r hD2 => ?_⟩
      · exact (add_lt_add_iff_left H₁).1 (by
          rw [hu_add i, hu_add j]
          exact hv.1 (by change m₁ + 1 + i.val < m₁ + 1 + j.val; omega))
      · have hD : D ⟨m₁ + 1 + i.val, by omega⟩ ⟨m₁ + 1 + j.val, by omega⟩ r = true := by
          simp only [D, Bool.or_eq_true]
          right
          have hi : m₁ + 1 ≤ m₁ + 1 + i.val := by omega
          have hj : m₁ + 1 ≤ m₁ + 1 + j.val := by omega
          simp [hi, hj, hD2]
        have hrow := hv.2 ⟨m₁ + 1 + i.val, by omega⟩ ⟨m₁ + 1 + j.val, by omega⟩ r hD
        rw [← hu_add i, ← hu_add j] at hrow
        have hle : u i ≤ u j := (add_le_add_iff_left H₁).1 (rows_le_of_presents hR (by omega) hrow)
        exact (shift_iff_N hR hl hH₁_wall _ _ hle (r.val + 1) (by omega) (by omega)).1 hrow
    have hH₂_le : H₂ ≤ u (Fin.last m₂) := hmin₂ u hu_sat
    have hle := (add_le_add_iff_left H₁).2 hH₂_le
    rw [hu_add (Fin.last m₂)] at hle
    have hidx : (⟨m₁ + 1 + (Fin.last m₂).val, by omega⟩ : Fin (m₁ + m₂ + 2)) = Fin.last (m₁ + m₂ + 1) :=
      Fin.ext (by dsimp [Fin.last]; omega)
    rw [hidx] at hle
    exact hle

end PosMinSetAdditive

section MinimalCounterexample

variable {rows : Rows} {level : ℕ}

/-- `H₀` is the least hard wall not in `PosMinSet rows level`. -/
def IsLeastNonPosWall (rows : Rows) (level : ℕ) (H₀ : O) : Prop :=
  HardWall rows H₀ ∧ H₀ ∉ PosMinSet rows level ∧
    ∀ H < H₀, HardWall rows H → H ∈ PosMinSet rows level

/-- If `HardWallConverseN level` fails, there exists a least non-positive hard wall
strictly below `coreBoundN level`. -/
theorem exists_leastNonPosWall_of_not_hardWallConverseN {level : ℕ} (hl : 1 ≤ level)
    (hnot : ¬ HardWallConverseN level) :
    ∃ H₀ < coreBoundN level, IsLeastNonPosWall (canon (· ≤ level) false) level H₀ := by
  have hR := presents_canon (· ≤ level) false
  have hP := posMinSet_eq_canonicalRange hl hR
  have hex : ∃ H : O, H < coreBoundN level ∧ HardWall (canon (· ≤ level) false) H ∧
      H ∉ PosMinSet (canon (· ≤ level) false) level := by
    by_contra hno
    push Not at hno
    apply hnot
    intro H hlt hW
    rw [← hP]
    exact hno H hlt hW
  let S : Set O := { H : O | HardWall (canon (· ≤ level) false) H ∧
      H ∉ PosMinSet (canon (· ≤ level) false) level }
  obtain ⟨H_wit, hH_lt, hH_W, hH_notP⟩ := hex
  have hne : S.Nonempty := ⟨H_wit, hH_W, hH_notP⟩
  let H₀ : O := sInf S
  have hmem : H₀ ∈ S := csInf_mem hne
  have hle : H₀ ≤ H_wit := csInf_le (OrderBot.bddBelow S) ⟨hH_W, hH_notP⟩
  refine ⟨H₀, hle.trans_lt hH_lt, hmem.1, hmem.2, fun H hlt hW => ?_⟩
  by_contra hnotP
  exact hlt.not_ge (csInf_le (OrderBot.bddBelow S) ⟨hW, hnotP⟩)

/-- The supremum of all hard walls strictly below `H₀`. -/
noncomputable def prevWallSup (rows : Rows) (H₀ : O) : O :=
  sSup { H : O | HardWall rows H ∧ H < H₀ }

/-- Every hard wall strictly below a least non-positive wall `H₀` is left-absorbed by `H₀`. -/
theorem leastNonPosWall_left_absorb
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {H : O} (hH_lt : H < H₀) (hH_wall : HardWall rows H) :
    H + H₀ = H₀ := by
  have hH_pos : H ∈ PosMinSet rows level := hmin.2.2 H hH_lt hH_wall
  have hsub_wall : HardWall rows (H₀ - H) := by
    have hEq : H + (H₀ - H) = H₀ := Ordinal.add_sub_cancel_of_le hH_lt.le
    exact (wall_add_iff_of_wall_N hR hl hH_wall (H₀ - H)).1 (by rw [hEq]; exact hmin.1)
  have hsub_le : H₀ - H ≤ H₀ := Ordinal.sub_le_self H₀ H
  have hsub_eq : H₀ - H = H₀ := by
    by_contra hne
    have hsub_lt : H₀ - H < H₀ := lt_of_le_of_ne hsub_le hne
    have hsub_pos : H₀ - H ∈ PosMinSet rows level := hmin.2.2 (H₀ - H) hsub_lt hsub_wall
    have hH₀_pos : H₀ ∈ PosMinSet rows level := by
      have hEq : H + (H₀ - H) = H₀ := Ordinal.add_sub_cancel_of_le hH_lt.le
      rw [← hEq]
      exact posMinSet_add_of_mem hR hl hH_pos hsub_pos
    exact hmin.2.1 hH₀_pos
  calc H + H₀ = H + (H₀ - H) := by rw [hsub_eq]
    _ = H₀ := Ordinal.add_sub_cancel_of_le hH_lt.le

/-- `prevWallSup rows H₀` is a strict limit of hard walls (all in `PosMinSet rows level`). -/
theorem leastNonPosWall_sup_isLimitOfHardWalls
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    IsLimitOfHardWalls rows (prevWallSup rows H₀) := by
  let A : Set O := { H : O | HardWall rows H ∧ H < H₀ }
  have h0P : (0 : O) ∈ PosMinSet rows level := zero_mem_posMinSet hR hl
  have h0W : HardWall rows 0 :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level h0P)
  have h0_lt : 0 < H₀ := pos_iff_ne_zero.2 fun h0 => hmin.2.1 (h0 ▸ h0P)
  have hA_bdd : BddAbove A := ⟨H₀, fun x hx => hx.2.le⟩
  have hmem_lt : ∀ W ∈ A, W < prevWallSup rows H₀ := by
    intro W ⟨hWW, hWH⟩
    have hWP : W ∈ PosMinSet rows level := hmin.2.2 W hWH hWW
    have hW1P : W + 1 ∈ PosMinSet rows level := add_one_mem_posMinSet hR hl hWP
    have hW1W : HardWall rows (W + 1) :=
      signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level hW1P)
    have hW1_lt : W + 1 < H₀ :=
      lt_of_le_of_ne (Order.add_one_le_of_lt hWH) fun hEq => hmin.2.1 (hEq ▸ hW1P)
    exact (lt_add_one W).trans_le (le_csSup hA_bdd ⟨hW1W, hW1_lt⟩)
  refine ⟨hmem_lt 0 ⟨h0W, h0_lt⟩, fun α hα => ?_⟩
  by_contra hno
  push Not at hno
  have hle : prevWallSup rows H₀ ≤ α := csSup_le ⟨0, h0W, h0_lt⟩ fun W hWA => by
    by_contra hgt
    push Not at hgt
    exact hno W hgt (hmem_lt W hWA) hWA.1
  exact hα.not_ge hle

/-- `prevWallSup rows H₀ < H₀` strictly (by `not_hardWall_of_isLimitOfHardWalls`). -/
theorem leastNonPosWall_sup_lt
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    prevWallSup rows H₀ < H₀ := by
  have h0P : (0 : O) ∈ PosMinSet rows level := zero_mem_posMinSet hR hl
  have h0W : HardWall rows 0 :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level h0P)
  have h0_lt : 0 < H₀ := pos_iff_ne_zero.2 fun h0 => hmin.2.1 (h0 ▸ h0P)
  have hle : prevWallSup rows H₀ ≤ H₀ := csSup_le ⟨0, h0W, h0_lt⟩ fun _ h => h.2.le
  refine lt_of_le_of_ne hle fun hEq => ?_
  have hnotW := not_hardWall_of_isLimitOfHardWalls hR hl
    (leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin)
  exact hnotW (by rw [hEq]; exact hmin.1)

/-- No hard wall lies in `[prevWallSup rows H₀, H₀)`. -/
theorem leastNonPosWall_no_hardWall_between
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {H : O} (hge : prevWallSup rows H₀ ≤ H) (hlt : H < H₀) :
    ¬ HardWall rows H := by
  intro hW
  let A : Set O := { x : O | HardWall rows x ∧ x < H₀ }
  have hA_bdd : BddAbove A := ⟨H₀, fun x hx => hx.2.le⟩
  have hHP : H ∈ PosMinSet rows level := hmin.2.2 H hlt hW
  have hH1P : H + 1 ∈ PosMinSet rows level := add_one_mem_posMinSet hR hl hHP
  have hH1W : HardWall rows (H + 1) :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level hH1P)
  have hH1_lt : H + 1 < H₀ :=
    lt_of_le_of_ne (Order.add_one_le_of_lt hlt) fun hEq => hmin.2.1 (hEq ▸ hH1P)
  have hH_lt : H < prevWallSup rows H₀ := (lt_add_one H).trans_le (le_csSup hA_bdd ⟨hH1W, hH1_lt⟩)
  exact hH_lt.not_ge hge

/-- Row 1 reflects `H₀` all the way down to `prevWallSup rows H₀`. -/
theorem leastNonPosWall_rowOne_from_sup
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    rows 1 (prevWallSup rows H₀) H₀ := by
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  have hlt := leastNonPosWall_sup_lt hR hl hmin
  have hcof : ∀ β < prevWallSup rows H₀,
      ∃ W ∈ SignedMinSet rows level, β < W ∧ W < prevWallSup rows H₀ := by
    intro β hβ
    obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
    exact ⟨W, hardWall_subset_signedMinSet hR hl hWW, hβW, hWδ⟩
  have hno : ∀ W ∈ SignedMinSet rows level, W < H₀ → W < prevWallSup rows H₀ := by
    intro W hWS hWH
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hl hmin hge hWH
      (signedMinSet_subset_hardWall hR hl hWS)
  exact reflect_of_cofinal_signedMin hR hl hlim.1 hlt.le hcof hno

/-- `prevWallSup rows H₀` is row-1 minimal (`Min1`). -/
theorem leastNonPosWall_sup_min1
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    Min1 (rows 1) (prevWallSup rows H₀) := by
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  intro u hu hrow
  obtain ⟨W, huW, hWδ, hWW⟩ := hlim.2 u hu
  exact hWW u huW.le (prevWallSup rows H₀) hWδ hrow

/-- `prevWallSup rows H₀` is additively principal (`∀ a b < δ, a + b < δ`). -/
theorem leastNonPosWall_sup_isPrincipal
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    Ordinal.IsPrincipal (· + ·) (prevWallSup rows H₀) := by
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  have hlt_H₀ := leastNonPosWall_sup_lt hR hl hmin
  intro a b ha hb
  obtain ⟨W₁, haW₁, hW₁δ, hW₁W⟩ := hlim.2 a ha
  obtain ⟨W₂, hbW₂, hW₂δ, hW₂W⟩ := hlim.2 b hb
  have hW₁P : W₁ ∈ PosMinSet rows level := hmin.2.2 W₁ (hW₁δ.trans hlt_H₀) hW₁W
  have hW₂P : W₂ ∈ PosMinSet rows level := hmin.2.2 W₂ (hW₂δ.trans hlt_H₀) hW₂W
  have hsumP : W₁ + W₂ ∈ PosMinSet rows level := posMinSet_add_of_mem hR hl hW₁P hW₂P
  have hsumW : HardWall rows (W₁ + W₂) :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level hsumP)
  have hsum_lt_H₀ : W₁ + W₂ < H₀ := by
    have hlt2 : W₁ + W₂ < W₁ + H₀ := (add_lt_add_iff_left W₁).2 (hW₂δ.trans hlt_H₀)
    rwa [leastNonPosWall_left_absorb hR hl hmin (hW₁δ.trans hlt_H₀) hW₁W] at hlt2
  have hsum_lt_δ : W₁ + W₂ < prevWallSup rows H₀ := by
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hl hmin hge hsum_lt_H₀ hsumW
  exact (add_le_add haW₁.le hbW₂.le).trans_lt hsum_lt_δ

/-- The positive part of a signed table `T`: keeps only the `true` row edges. -/
def posPart {level m : ℕ} (T : TblN level (m + 1)) : PosDemand level m :=
  fun i j r => (T i j).2 r

end MinimalCounterexample

end LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
