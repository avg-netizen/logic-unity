import LogicUnity.CrossRepo.Walls3CaseBElimination
import LogicUnity.CrossRepo.Walls3MinCardAnatomy
import LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination
import R1Calculator.Correctness

/-!
# Walls3SignedMinTopAnatomy: General Top-Point Anatomy of Signed Minimal Tables (`IsSignedMinOf` & `IsMinCardSignedMinOf`)

Advances `ROADMAP.md` Queue 2 (`WALLS3`, `HardWallConverseN 3`, components 1, 3, 6, 9) by
proving universal top-point structural laws for **arbitrary** signed minimal tables
`IsSignedMinOf rows level m T H₀` and combining them with `Walls3CaseBElimination` and
`Walls3MinCardAnatomy` into the unconditional Case-A + top-point anatomy of
`IsMinCardSignedMinOf`.

## Main results (sorry-free, zero `native_decide`, standard axioms only)

1. **Limit-Top `rows 2`-Target Necessity (`signedMin_limit_top_exists_rowTwo`,
   `signedMin_limit_top_not_min1`, ALL `2 ≤ level`, ANY `IsSignedMinOf`):**
   In any pure `presents (· ≤ level) false rows` (`2 ≤ level`), for **every** signed minimal
   table `(m, T, w)` witnessing a limit ordinal `H₀` (`Order.IsSuccLimit H₀`):
   - `0 < m`,
   - **`∃ i : Fin (m + 1), i.val < m ∧ rows 2 (w i) H₀`**, and hence
   - **`¬ Min1 (rows 1) H₀`** (no `Min1` limit ordinal belongs to `SignedMinSet rows level`).

2. **Successor-Top Exact Boundary Dichotomy (`signedMin_succ_top_boundary`, ALL `1 ≤ level`,
   ANY `IsSignedMinOf`):**
   In any pure `presents (· ≤ level) false rows` (`1 ≤ level`), for **every** signed minimal
   table `(m, T, w)` witnessing a successor ordinal `β + 1`:
   - `0 < m`, and either
   - `w ⟨m - 1, _⟩ = β` (unit top step `β → β + 1`), **or**
   - `∃ i : Fin (m + 1), i.val < m ∧ rows 1 (w i) β ∧ ¬ rows 1 (w i) (β + 1)`
     (`β` is the exact `rows 1`-endpoint of some earlier witness point `w i`).

3. **Exact `R 3`-Into-Top Characterization in Pure `R_3`
   (`signedMin_three_rowThree_into_top_iff_rowOne_cofinal`,
   `signedMin_three_exists_rowThree_into_top_of_any_rowThree_into_top`):**
   In pure `R_3` (`presents (· ≤ 3) false R`), for **every** signed minimal table `(m, T, w)`
   witnessing a limit ordinal `H₀`:
   $$\bigl(\exists i < m,\ R\ 3\ (w\ i)\ H_0\bigr) \;\Longleftrightarrow\;
     \bigl(\forall y < H_0,\ \exists z,\ y < z \wedge z < H_0 \wedge R\ 1\ z\ H_0\bigr).$$
   In particular, if `H₀` is an `R 3`-target of *any* ordinal `a < H₀`, then **every** signed
   minimal table for `H₀` must contain an `R 3`-edge directly into `H₀`.

4. **Unconditional Case-A + Top-Point Anatomy of `IsMinCardSignedMinOf`
   (`minCardSignedMin_unconditional_anatomy`, `minCardSignedMin_three_unconditional_anatomy`):**
   Combines `Walls3CaseBElimination.leastNonPosWall_absorb_sup` and `Walls3MinCardAnatomy`
   with Theorems 1–3, removing the Case A hypothesis unconditionally and adding the top-point
   laws for both limit and successor `H₀` (including `0 < i.val` in the successor endpoint case,
   and `3 ≤ m`, `∃ R 3`-edge, and the exact `R 3`-into-top iff at `level = 3`).

5. **`R1Calculator` `< ε₀` Verification (`by decide`):**
   Verifies `endpoint` and `intervalCheck` at `ω`, `ω + 1`, `ω²`, `ω² + 2`, and `ω^ω`,
   illustrating successor-top `R_1`-endpoint boundaries and `Min1` limit behavior below `ε₀`.
-/

namespace LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.R3FirstLaws
open LogicUnity.CrossRepo.RnKappaIndex (Min1 root)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3Min1ShiftBarrier
open LogicUnity.CrossRepo.Walls3PureBlockReduction
open LogicUnity.CrossRepo.Walls3CaseBElimination
open LogicUnity.CrossRepo.Walls3MinCardAnatomy
open LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Basic Helpers: Positive Length, Finite Upper Bounds, and Top-Point Replacement -/

section Helpers

variable {level : ℕ} {rows : Rows}

private lemma rows_le_h (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_h (hR : presents (· ≤ level) false rows) {k : ℕ}
    (hk1 : 1 ≤ k) (hkl : k ≤ level) (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma rows_down_h (hR : presents (· ≤ level) false rows) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ level) {a b : O} (h : rows j a b) : rows i a b :=
  Proofs.N61.presented_row_down hR (hij.trans hj) hj hij h

private lemma rows_between1_h (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (hac : rows 1 a c) : rows 1 a b :=
  Proofs.N61.rowOne_between hR hl hab hbc hac

/-- Any signed minimal table for a positive ordinal `0 < H₀` has `0 < m` (at least 2 points). -/
theorem signedMin_pos_m_of_pos
    (hR : presents (· ≤ level) false rows) (_hl : 1 ≤ level)
    {m : ℕ} {T : TblN level (m + 1)} {H₀ : O}
    (hT : IsSignedMinOf rows level m T H₀) (hpos : 0 < H₀) :
    0 < m := by
  by_contra hm0
  have hm : m = 0 := by omega
  subst hm
  obtain ⟨w, _, hw_real, _⟩ := hT.1
  let v : Fin 1 → O := fun _ => 0
  have hv_real : RealizesTbl rows level 0 T v := by
    change tblN rows level 1 (ext0 v) = T
    rw [← hw_real]
    funext i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    refine Prod.ext ?_ ?_
    · simp [tblN, ext0, RnFiniteDiagramCap.assign]
    · funext r
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, Fin.is_lt, ↓reduceDIte, decide_eq_decide]
      exact iff_of_true (rows_refl_h hR (by omega) r.isLt 0)
        (rows_refl_h hR (by omega) r.isLt (w 0))
  have hle : H₀ ≤ v (Fin.last 0) := hT.2 v hv_real
  exact hpos.not_ge hle

/-- Replacing only the last entry `w (Fin.last m)` by `y` (with `w i < y` for all `i < m`)
preserves `RealizesTbl rows level m T` whenever all `(i, m)` edges match. -/
private lemma realizesTbl_replace_top
    (hR : presents (· ≤ level) false rows)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    {y : O} (hy_gt : ∀ i : Fin (m + 1), i.val < m → w i < y)
    (hy_edges : ∀ (i : Fin (m + 1)), i.val < m → ∀ r : Fin level,
      rows (r.val + 1) (w i) y ↔ rows (r.val + 1) (w i) (w (Fin.last m))) :
    let v : Fin (m + 1) → O := fun i => if i.val < m then w i else y
    RealizesTbl rows level m T v := by
  intro v
  have hv_mono : StrictMono v := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    have hi_lt : i.val < m := by omega
    by_cases hj_lt : j.val < m
    · simp only [v, hi_lt, hj_lt, ↓reduceIte]
      exact hw_mono hij
    · simp only [v, hi_lt, hj_lt, ↓reduceIte]
      exact hy_gt i hi_lt
  change tblN rows level (m + 1) (ext0 v) = T
  rw [← hw_real]
  funext i j
  refine Prod.ext ?_ ?_
  · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
      decide_eq_decide]
    exact hv_mono.le_iff_le.trans hw_mono.le_iff_le.symm
  · funext r
    simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
      decide_eq_decide]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hi_lt : i.val < m := by have : i.val < j.val := hij; omega
      by_cases hj_lt : j.val < m
      · simp only [v, hi_lt, hj_lt, ↓reduceIte]
      · have hj_last : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        have hlt_m : ¬ (Fin.last m).val < m := by simp
        simpa [v, hi_lt, hj_last, hlt_m, Fin.last] using hy_edges i hi_lt r
    · exact iff_of_true (rows_refl_h hR (by omega) r.isLt _)
        (rows_refl_h hR (by omega) r.isLt _)
    · exact iff_of_false
        (fun h => (hv_mono hji).not_ge (rows_le_h hR r.isLt h))
        (fun h => (hw_mono hji).not_ge (rows_le_h hR r.isLt h))

/-- Given `0 < c` and a finite family `f : Fin k → O` with `∀ i, f i < c`, there is a single
strict upper bound `Y < c` with `∀ i, f i ≤ Y`. -/
private lemma exists_fin_bound_lt {k : ℕ} {c : O} (hc : 0 < c)
    (f : Fin k → O) (hf : ∀ i, f i < c) :
    ∃ Y < c, ∀ i, f i ≤ Y := by
  refine ⟨Finset.univ.sup f, ?_, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  rw [Finset.sup_lt_iff hc]
  intro i _
  exact hf i

end Helpers

/-! ### 2. Theorem 1: Limit-Top `rows 2`-Target Necessity (ALL `2 ≤ level`, ANY `IsSignedMinOf`) -/

section LimitTopRowTwo

variable {level : ℕ} {rows : Rows}

/-- **Limit-Top `rows 2`-Target Necessity (`signedMin_limit_top_exists_rowTwo`):**
In any pure `presents (· ≤ level) false rows` (`2 ≤ level`), for **every** signed minimal table
`(m, T, w)` witnessing a limit ordinal `H₀`, there exists `i < m` with `rows 2 (w i) H₀`. -/
theorem signedMin_limit_top_exists_rowTwo
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {m : ℕ} {T : TblN level (m + 1)} {H₀ : O} {w : Fin (m + 1) → O}
    (hT : IsSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀)
    (hlim : Order.IsSuccLimit H₀) :
    ∃ i : Fin (m + 1), i.val < m ∧ rows 2 (w i) H₀ := by
  have hl1 : 1 ≤ level := by omega
  have hH₀_pos : 0 < H₀ := hlim.bot_lt
  have hm_pos : 0 < m := signedMin_pos_m_of_pos hR hl1 hT hH₀_pos
  by_contra hno2
  push Not at hno2
  -- For each `i < m`: if `¬ rows 1 (w i) H₀`, pick `z_i ∈ [w i, H₀)` with `¬ rows 1 (w i) z_i`;
  -- otherwise set `z_i := w i < H₀`.
  have hpick : ∀ i : Fin m, ∃ z < H₀, w i.castSucc ≤ z ∧
      (¬ rows 1 (w i.castSucc) H₀ → ¬ rows 1 (w i.castSucc) z) := by
    intro i
    have hwi_lt : w i.castSucc < H₀ := hw_last ▸ hw_mono (Fin.castSucc_lt_last i)
    by_cases h1 : rows 1 (w i.castSucc) H₀
    · exact ⟨w i.castSucc, hwi_lt, le_rfl, fun hn => absurd h1 hn⟩
    · have hex : ∃ d, w i.castSucc ≤ d ∧ d < H₀ ∧ ¬ rows 1 (w i.castSucc) d := by
        by_contra hall
        push Not at hall
        exact h1 (rowOne_limit_right hR hl1 hwi_lt hlim hall)
      obtain ⟨d, hwd, hdH, hnd⟩ := hex
      exact ⟨d, hdH, hwd, fun _ => hnd⟩
  choose z hz_lt hz_ge hz_neg using hpick
  obtain ⟨Z, hZ_lt, hZ_ge⟩ := exists_fin_bound_lt hH₀_pos z hz_lt
  have hZ1_lt : Z + 1 < H₀ := by
    simpa [Order.succ_eq_add_one] using hlim.succ_lt hZ_lt
  let v : Fin (m + 1) → O := fun i => if i.val < m then w i else Z + 1
  have hv_real : RealizesTbl rows level m T v := by
    refine realizesTbl_replace_top hR hw_mono hw_real (y := Z + 1) ?_ ?_
    · intro i hi
      let i' : Fin m := ⟨i.val, hi⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      rw [hi_eq]
      exact (hz_ge i').trans_lt ((hZ_ge i').trans_lt (lt_add_one Z))
    · intro i hi r
      rw [hw_last]
      rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
      · rw [hr0]
        by_cases h1 : rows 1 (w i) H₀
        · have hwi_le : w i ≤ Z + 1 := by
            let i' : Fin m := ⟨i.val, hi⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            exact ((hz_ge i').trans (hZ_ge i')).trans (lt_add_one Z).le
          exact iff_of_true (rows_between1_h hR hl1 hwi_le hZ1_lt.le h1) h1
        · refine iff_of_false (fun h1z => ?_) h1
          let i' : Fin m := ⟨i.val, hi⟩
          have hi_eq : i = i'.castSucc := Fin.ext rfl
          rw [hi_eq] at h1 h1z
          have h1zi : rows 1 (w i'.castSucc) (z i') :=
            rows_between1_h hR hl1 (hz_ge i') ((hZ_ge i').trans (lt_add_one Z).le) h1z
          exact hz_neg i' h1 h1zi
      · have hr2 : 2 ≤ r.val + 1 := by omega
        have hwi_lt : w i < Z + 1 := by
          let i' : Fin m := ⟨i.val, hi⟩
          have hi_eq : i = i'.castSucc := Fin.ext rfl
          rw [hi_eq]
          exact (hz_ge i').trans_lt ((hZ_ge i').trans_lt (lt_add_one Z))
        exact iff_of_false
          (not_rows_ge_two_succ_right_N hR hr2 r.isLt hwi_lt)
          (fun hr => hno2 i hi (rows_down_h hR hr2 r.isLt hr))
  have hv_last : v (Fin.last m) = Z + 1 := by simp [v]
  exact hZ1_lt.not_ge (hv_last ▸ hT.2 v hv_real)

/-- **Corollary (`signedMin_limit_top_not_min1`):**
In any pure `presents (· ≤ level) false rows` (`2 ≤ level`), no `Min1 (rows 1)` limit ordinal
can belong to `SignedMinSet rows level`. -/
theorem signedMin_limit_top_not_min1
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmem : H₀ ∈ SignedMinSet rows level) (hlim : Order.IsSuccLimit H₀) :
    ¬ Min1 (rows 1) H₀ := by
  obtain ⟨m, T, hT⟩ := hmem
  obtain ⟨w, hw_mono, hw_real, hw_last⟩ := hT.1
  obtain ⟨i, hi, h2⟩ := signedMin_limit_top_exists_rowTwo hR hl2 hT hw_mono hw_real hw_last hlim
  have h1 : rows 1 (w i) H₀ := rows_down_h hR (by decide : 1 ≤ 2) hl2 h2
  have hlt : w i < H₀ := hw_last ▸ hw_mono (show i < Fin.last m from hi)
  intro hmin1
  exact hmin1 (w i) hlt h1

end LimitTopRowTwo

/-! ### 3. Theorem 2: Successor-Top Exact Boundary Dichotomy (ALL `1 ≤ level`, ANY `IsSignedMinOf`) -/

section SuccTopBoundary

variable {level : ℕ} {rows : Rows}

/-- **Successor-Top Exact Boundary Dichotomy (`signedMin_succ_top_boundary`):**
In any pure `presents (· ≤ level) false rows` (`1 ≤ level`), for **every** signed minimal table
`(m, T, w)` witnessing a successor ordinal `β + 1`:
- `0 < m`, and
- either `w ⟨m - 1, _⟩ = β` (the top step is a unit step `β → β + 1`),
- or `∃ i < m, rows 1 (w i) β ∧ ¬ rows 1 (w i) (β + 1)` (`β` is the exact `rows 1`-endpoint of
  some earlier witness point `w i`). -/
theorem signedMin_succ_top_boundary
    (hR : presents (· ≤ level) false rows) (hl1 : 1 ≤ level)
    {m : ℕ} {T : TblN level (m + 1)} {β : O} {w : Fin (m + 1) → O}
    (hT : IsSignedMinOf rows level m T (β + 1))
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = β + 1) :
    ∃ hm : 0 < m,
      w ⟨m - 1, by omega⟩ = β ∨
      ∃ i : Fin (m + 1), i.val < m ∧ rows 1 (w i) β ∧ ¬ rows 1 (w i) (β + 1) := by
  have hm_pos : 0 < m :=
    signedMin_pos_m_of_pos hR hl1 hT ((zero_le : (0 : O) ≤ β).trans_lt (lt_add_one β))
  refine ⟨hm_pos, ?_⟩
  have hprev_lt_top : w ⟨m - 1, by omega⟩ < β + 1 :=
    hw_last ▸ hw_mono (show (⟨m - 1, by omega⟩ : Fin (m + 1)) < Fin.last m by
      change m - 1 < m; omega)
  have hprev_le_β : w ⟨m - 1, by omega⟩ ≤ β := Order.le_of_lt_add_one hprev_lt_top
  rcases hprev_le_β.eq_or_lt with heq | hprev_lt_β
  · exact Or.inl heq
  · right
    by_contra hno
    push Not at hno
    have hneg_at_β : ∀ i : Fin (m + 1), i.val < m →
        ¬ rows 1 (w i) (β + 1) → ¬ rows 1 (w i) β := by
      intro i hi hnot1 h1β
      exact hnot1 (hno i hi h1β)
    have hwi_lt_β : ∀ i : Fin (m + 1), i.val < m → w i < β := by
      intro i hi
      have hle : i ≤ ⟨m - 1, by omega⟩ := by change i.val ≤ m - 1; omega
      exact (hw_mono.monotone hle).trans_lt hprev_lt_β
    have hβ_pos : 0 < β := (zero_le : (0 : O) ≤ w ⟨m - 1, by omega⟩).trans_lt hprev_lt_β
    by_cases hlim : Order.IsSuccLimit β
    · -- Case 1: `β` is a limit ordinal. Replace top with `Z + 1 < β < β + 1`.
      have hpick : ∀ i : Fin m, ∃ z < β, w i.castSucc ≤ z ∧
          (¬ rows 1 (w i.castSucc) (β + 1) → ¬ rows 1 (w i.castSucc) z) := by
        intro i
        have hlt : w i.castSucc < β := hwi_lt_β i.castSucc i.isLt
        by_cases h1 : rows 1 (w i.castSucc) (β + 1)
        · exact ⟨w i.castSucc, hlt, le_rfl, fun hn => absurd h1 hn⟩
        · have hnotβ : ¬ rows 1 (w i.castSucc) β := hneg_at_β i.castSucc i.isLt h1
          have hex : ∃ d, w i.castSucc ≤ d ∧ d < β ∧ ¬ rows 1 (w i.castSucc) d := by
            by_contra hall; push Not at hall
            exact hnotβ (rowOne_limit_right hR hl1 hlt hlim hall)
          obtain ⟨d, hwd, hdβ, hnd⟩ := hex
          exact ⟨d, hdβ, hwd, fun _ => hnd⟩
      choose z hz_lt hz_ge hz_neg using hpick
      obtain ⟨Z, hZ_lt, hZ_ge⟩ := exists_fin_bound_lt hβ_pos z hz_lt
      have hZ1_lt_β : Z + 1 < β := by
        simpa [Order.succ_eq_add_one] using hlim.succ_lt hZ_lt
      have hZ1_lt_top : Z + 1 < β + 1 := hZ1_lt_β.trans (lt_add_one β)
      let v : Fin (m + 1) → O := fun i => if i.val < m then w i else Z + 1
      have hv_real : RealizesTbl rows level m T v := by
        refine realizesTbl_replace_top hR hw_mono hw_real (y := Z + 1) ?_ ?_
        · intro i hi
          let i' : Fin m := ⟨i.val, hi⟩
          have hi_eq : i = i'.castSucc := Fin.ext rfl
          rw [hi_eq]
          exact (hz_ge i').trans_lt ((hZ_ge i').trans_lt (lt_add_one Z))
        · intro i hi r
          rw [hw_last]
          rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
          · rw [hr0]
            by_cases h1 : rows 1 (w i) (β + 1)
            · have hwi_le : w i ≤ Z + 1 := by
                let i' : Fin m := ⟨i.val, hi⟩
                have hi_eq : i = i'.castSucc := Fin.ext rfl
                rw [hi_eq]
                exact ((hz_ge i').trans (hZ_ge i')).trans (lt_add_one Z).le
              exact iff_of_true (rows_between1_h hR hl1 hwi_le hZ1_lt_top.le h1) h1
            · refine iff_of_false (fun h1z => ?_) h1
              let i' : Fin m := ⟨i.val, hi⟩
              have hi_eq : i = i'.castSucc := Fin.ext rfl
              rw [hi_eq] at h1 h1z
              have h1zi : rows 1 (w i'.castSucc) (z i') :=
                rows_between1_h hR hl1 (hz_ge i') ((hZ_ge i').trans (lt_add_one Z).le) h1z
              exact hz_neg i' h1 h1zi
          · have hr2 : 2 ≤ r.val + 1 := by omega
            have hwi_lt_Z1 : w i < Z + 1 := by
              let i' : Fin m := ⟨i.val, hi⟩
              have hi_eq : i = i'.castSucc := Fin.ext rfl
              rw [hi_eq]
              exact (hz_ge i').trans_lt ((hZ_ge i').trans_lt (lt_add_one Z))
            exact iff_of_false
              (not_rows_ge_two_succ_right_N hR hr2 r.isLt hwi_lt_Z1)
              (not_rows_ge_two_succ_right_N hR hr2 r.isLt ((hwi_lt_β i hi).trans (lt_add_one β)))
      have hv_last : v (Fin.last m) = Z + 1 := by simp [v]
      exact hZ1_lt_top.not_ge (hv_last ▸ hT.2 v hv_real)
    · -- Case 2: `β` is a successor ordinal `γ + 1`. Replace top directly with `β = γ + 1 < β + 1`.
      have hnot_pre : ¬ Order.IsSuccPrelimit β := fun hp =>
        hlim ((Order.isSuccLimit_iff β).2 ⟨isMin_iff_eq_bot.not.2 hβ_pos.ne', hp⟩)
      obtain ⟨γ, hγ⟩ := Order.not_isSuccPrelimit_iff.mp hnot_pre
      have hβ_eq : β = γ + 1 := by
        simpa [Order.succ_eq_add_one] using hγ.succ_eq.symm
      let v : Fin (m + 1) → O := fun i => if i.val < m then w i else β
      have hv_real : RealizesTbl rows level m T v := by
        refine realizesTbl_replace_top hR hw_mono hw_real (y := β) hwi_lt_β ?_
        intro i hi r
        rw [hw_last]
        rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
        · rw [hr0]
          by_cases h1 : rows 1 (w i) (β + 1)
          · exact iff_of_true
              (rows_between1_h hR hl1 (hwi_lt_β i hi).le (lt_add_one β).le h1) h1
          · exact iff_of_false (hneg_at_β i hi h1) h1
        · have hr2 : 2 ≤ r.val + 1 := by omega
          have h1 : ¬ rows (r.val + 1) (w i) β := by
            rw [hβ_eq]
            exact not_rows_ge_two_succ_right_N hR hr2 r.isLt (hβ_eq ▸ hwi_lt_β i hi)
          have h2 : ¬ rows (r.val + 1) (w i) (β + 1) :=
            not_rows_ge_two_succ_right_N hR hr2 r.isLt ((hwi_lt_β i hi).trans (lt_add_one β))
          exact iff_of_false h1 h2
      have hv_last : v (Fin.last m) = β := by simp [v]
      exact (lt_add_one β).not_ge (hv_last ▸ hT.2 v hv_real)

end SuccTopBoundary

/-! ### 4. Theorem 3: Exact `R 3`-Into-Top Characterization in Pure `R_3` -/

section PureR3Top

/-- **Exact `R 3`-Into-Top Characterization (`signedMin_three_rowThree_into_top_iff_rowOne_cofinal`):**
In pure `R_3`, for **every** signed minimal table `(m, T, w)` witnessing a limit ordinal `H₀`:
`(∃ i < m, R 3 (w i) H₀) ↔ (∀ y < H₀, ∃ z, y < z ∧ z < H₀ ∧ R 1 z H₀)`. -/
theorem signedMin_three_rowThree_into_top_iff_rowOne_cofinal
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {m : ℕ} {T : TblN 3 (m + 1)} {H₀ : O} {w : Fin (m + 1) → O}
    (hT : IsSignedMinOf R 3 m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl R 3 m T w)
    (hw_last : w (Fin.last m) = H₀)
    (hlim : Order.IsSuccLimit H₀) :
    (∃ i : Fin (m + 1), i.val < m ∧ R 3 (w i) H₀) ↔
    (∀ y < H₀, ∃ z, y < z ∧ z < H₀ ∧ R 1 z H₀) := by
  constructor
  · rintro ⟨i, hi, h3⟩ y hy
    have hlt : w i < H₀ := hw_last ▸ hw_mono (show i < Fin.last m from hi)
    exact third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) hlt h3 y hy
  · intro hcof
    have hH₀_pos : 0 < H₀ := hlim.bot_lt
    by_contra hno3
    push Not at hno3
    -- For each `i < m`, pick a threshold `b i < H₀` above `w i` locking in `¬ R 1` or `¬ R 2`.
    have hpick : ∀ i : Fin m, ∃ b < H₀, w i.castSucc ≤ b ∧
        (¬ R 1 (w i.castSucc) H₀ → ¬ R 1 (w i.castSucc) b) ∧
        (R 1 (w i.castSucc) H₀ → ¬ R 2 (w i.castSucc) H₀ →
          ∀ z, b < z → z < H₀ → ¬ R 2 (w i.castSucc) z) := by
      intro i
      have hwi_lt : w i.castSucc < H₀ := hw_last ▸ hw_mono (Fin.castSucc_lt_last i)
      by_cases h1 : R 1 (w i.castSucc) H₀
      · by_cases h2 : R 2 (w i.castSucc) H₀
        · exact ⟨w i.castSucc, hwi_lt, le_rfl,
            fun hn => absurd h1 hn, fun _ hn => absurd h2 hn⟩
        · have hex : ∃ y < H₀, ∀ z, y < z → z < H₀ → ¬ R 2 (w i.castSucc) z := by
            by_contra hall; push Not at hall
            exact h2 (rowTwo_of_cofinal_rowTwo hR (by decide) hwi_lt hall)
          obtain ⟨y, hyH, hy_no2⟩ := hex
          refine ⟨max (w i.castSucc) y, max_lt hwi_lt hyH, le_max_left _ _,
            fun hn => absurd h1 hn, fun _ _ z hz hzH =>
              hy_no2 z ((le_max_right _ _).trans_lt hz) hzH⟩
      · have hex : ∃ d, w i.castSucc ≤ d ∧ d < H₀ ∧ ¬ R 1 (w i.castSucc) d := by
          by_contra hall; push Not at hall
          exact h1 (rowOne_limit_right hR (by decide) hwi_lt hlim hall)
        obtain ⟨d, hwd, hdH, hnd⟩ := hex
        exact ⟨d, hdH, hwd, fun _ => hnd, fun h1' => absurd h1' h1⟩
    choose b hb_lt hb_ge hb_no1 hb_no2 using hpick
    obtain ⟨Y, hY_lt, hY_ge⟩ := exists_fin_bound_lt hH₀_pos b hb_lt
    -- Use cofinal `R 1`-sources in `H₀` to obtain `z₀ ∈ (Y, H₀)` with `R 1 z₀ H₀`,
    -- which pushes all `R 2 (w i) H₀` edges down to `z₀` simultaneously.
    obtain ⟨z₀, hYz₀, hz₀H, h1z₀H⟩ := hcof Y hY_lt
    let S : Set O := { z : O | Y < z ∧ z < H₀ ∧
      ∀ i : Fin m, R 2 (w i.castSucc) H₀ → R 2 (w i.castSucc) z }
    have hSne : S.Nonempty := by
      refine ⟨z₀, hYz₀, hz₀H, fun i h2i => ?_⟩
      have hwi_le_z₀ : w i.castSucc ≤ z₀ := ((hb_ge i).trans (hY_ge i)).trans hYz₀.le
      exact row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hwi_le_z₀ h2i h1z₀H
    let z : O := WellFounded.min wellFounded_lt S hSne
    have hz_mem : z ∈ S := WellFounded.min_mem wellFounded_lt S hSne
    obtain ⟨hYz, hzH, hz_r2⟩ := hz_mem
    -- Minimality of `z` excludes `R 3 (w i) z` for every `i < m` with `R 2 (w i) H₀`.
    have hz_no3 : ∀ i : Fin m, R 2 (w i.castSucc) H₀ → ¬ R 3 (w i.castSucc) z := by
      intro i h2i h3iz
      have hwi_lt_z : w i.castSucc < z := ((hb_ge i).trans (hY_ge i)).trans_lt hYz
      obtain ⟨z', hYz', hz'z, h1z'z⟩ :=
        third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) hwi_lt_z h3iz Y hYz
      have hz'_mem : z' ∈ S := by
        refine ⟨hYz', hz'z.trans hzH, fun j h2j => ?_⟩
        have hwj_le_z' : w j.castSucc ≤ z' := ((hb_ge j).trans (hY_ge j)).trans hYz'.le
        exact row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hwj_le_z' (hz_r2 j h2j) h1z'z
      exact WellFounded.not_lt_min wellFounded_lt S hz'_mem hz'z
    -- Replace `w (Fin.last m) = H₀` by `z < H₀`.
    let v : Fin (m + 1) → O := fun i => if i.val < m then w i else z
    have hv_real : RealizesTbl R 3 m T v := by
      refine realizesTbl_replace_top hR hw_mono hw_real (y := z) ?_ ?_
      · intro i hi
        let i' : Fin m := ⟨i.val, hi⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq]
        exact ((hb_ge i').trans (hY_ge i')).trans_lt hYz
      · intro i hi r
        rw [hw_last]
        let i' : Fin m := ⟨i.val, hi⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq]
        have hwi_le_z : w i'.castSucc ≤ z := ((hb_ge i').trans (hY_ge i')).trans hYz.le
        fin_cases r
        · -- `R 1`
          by_cases h1 : R 1 (w i'.castSucc) H₀
          · exact iff_of_true (rows_between1_h hR (by decide) hwi_le_z hzH.le h1) h1
          · refine iff_of_false (fun h1z => ?_) h1
            have h1b : R 1 (w i'.castSucc) (b i') :=
              rows_between1_h hR (by decide) (hb_ge i') ((hY_ge i').trans hYz.le) h1z
            exact hb_no1 i' h1 h1b
        · -- `R 2`
          by_cases h2 : R 2 (w i'.castSucc) H₀
          · exact iff_of_true (hz_r2 i' h2) h2
          · refine iff_of_false (fun h2z => ?_) h2
            by_cases h1 : R 1 (w i'.castSucc) H₀
            · exact hb_no2 i' h1 h2 z ((hY_ge i').trans_lt hYz) hzH h2z
            · have h1z : R 1 (w i'.castSucc) z := rows_down_h hR (by decide : 1 ≤ 2) (by decide) h2z
              have h1b : R 1 (w i'.castSucc) (b i') :=
                rows_between1_h hR (by decide) (hb_ge i') ((hY_ge i').trans hYz.le) h1z
              exact hb_no1 i' h1 h1b
        · -- `R 3`
          have hnot3_H : ¬ R 3 (w i'.castSucc) H₀ := by
            have := hno3 i'.castSucc i'.isLt
            exact this
          refine iff_of_false (fun h3z => ?_) hnot3_H
          by_cases h2 : R 2 (w i'.castSucc) H₀
          · exact hz_no3 i' h2 h3z
          · have h2z : R 2 (w i'.castSucc) z := rows_down_h hR (by decide : 2 ≤ 3) le_rfl h3z
            by_cases h1 : R 1 (w i'.castSucc) H₀
            · exact hb_no2 i' h1 h2 z ((hY_ge i').trans_lt hYz) hzH h2z
            · have h1z : R 1 (w i'.castSucc) z := rows_down_h hR (by decide : 1 ≤ 2) (by decide) h2z
              have h1b : R 1 (w i'.castSucc) (b i') :=
                rows_between1_h hR (by decide) (hb_ge i') ((hY_ge i').trans hYz.le) h1z
              exact hb_no1 i' h1 h1b
    have hv_last : v (Fin.last m) = z := by simp [v]
    exact hzH.not_ge (hv_last ▸ hT.2 v hv_real)

/-- **Corollary (`signedMin_three_exists_rowThree_into_top_of_any_rowThree_into_top`):**
In pure `R_3`, if `H₀` is an `R 3`-target of *any* ordinal `a < H₀`, then **every** signed
minimal table `(m, T, w)` witnessing `H₀` contains an `R 3`-edge directly into `H₀`. -/
theorem signedMin_three_exists_rowThree_into_top_of_any_rowThree_into_top
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {m : ℕ} {T : TblN 3 (m + 1)} {H₀ : O} {w : Fin (m + 1) → O}
    (hT : IsSignedMinOf R 3 m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl R 3 m T w)
    (hw_last : w (Fin.last m) = H₀)
    {a : O} (ha : a < H₀) (h3 : R 3 a H₀) :
    ∃ i : Fin (m + 1), i.val < m ∧ R 3 (w i) H₀ := by
  have hlim : Order.IsSuccLimit H₀ :=
    Proofs.N61.strict_higher_row_target_isLimit hR (by decide) le_rfl ha h3
  have hcof : ∀ y < H₀, ∃ z, y < z ∧ z < H₀ ∧ R 1 z H₀ := fun y hy =>
    third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) ha h3 y hy
  exact (signedMin_three_rowThree_into_top_iff_rowOne_cofinal hR hT hw_mono hw_real hw_last hlim).mpr hcof

end PureR3Top

/-! ### 5. Unconditional Case-A + Top-Point Anatomy of `IsMinCardSignedMinOf` -/

section MinCardCombined

variable {level : ℕ} {rows : Rows}

/-- **Unconditional Combined Anatomy of `IsMinCardSignedMinOf` (ALL `2 ≤ level`):**
Combines `Walls3CaseBElimination.leastNonPosWall_absorb_sup`, `Walls3MinCardAnatomy`,
`signedMin_limit_top_exists_rowTwo`, and `signedMin_succ_top_boundary` without any Case A
assumption. -/
theorem minCardSignedMin_unconditional_anatomy
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    let δ := prevWallSup rows H₀
    (δ + H₀ = H₀ ∧ δ * ω ≤ H₀) ∧
    (2 ≤ m) ∧
    (δ < w ⟨0, Nat.zero_lt_succ m⟩) ∧
    (Order.IsSuccLimit (w ⟨0, Nat.zero_lt_succ m⟩)) ∧
    (∀ i : Fin (m + 1), rows 1 (w ⟨0, Nat.zero_lt_succ m⟩) (w i)) ∧
    (∃ j : Fin (m + 1), 0 < j.val ∧ rows 2 (w ⟨0, Nat.zero_lt_succ m⟩) (w j)) ∧
    (Order.IsSuccLimit H₀ →
      (∃ i : Fin (m + 1), i.val < m ∧ rows 2 (w i) H₀) ∧ ¬ Min1 (rows 1) H₀) ∧
    (∀ β : O, H₀ = β + 1 →
      w ⟨m - 1, by
        have hm2 := minCardSignedMin_size_ge_three hR (by omega) hmin hMC; omega⟩ = β ∨
      ∃ i : Fin (m + 1), 0 < i.val ∧ i.val < m ∧
        rows 1 (w i) β ∧ ¬ rows 1 (w i) (β + 1)) := by
  have hl1 : 1 ≤ level := by omega
  have habs := leastNonPosWall_absorb_sup hR hl1 hmin
  have hm2 : 2 ≤ m := minCardSignedMin_size_ge_three hR hl1 hmin hMC
  have hrow1 := minCardSignedMin_rowOne_from_bottom hR hl1 hmin hMC hw_mono hw_real hw_last
  have hlim0 := minCardSignedMin_bottom_isSuccLimit hR hl1 hmin hMC hw_mono hw_real hw_last
  have hcaseA := minCardSignedMin_caseA_strict_bottom_and_rowTwo hR hl2 hmin habs.2.1
    hMC hw_mono hw_real hw_last
  refine ⟨⟨habs.2.1, habs.2.2⟩, hm2, hcaseA.1, hlim0.1, hrow1, hcaseA.2, ?_, ?_⟩
  · intro hlim
    exact ⟨signedMin_limit_top_exists_rowTwo hR hl2 hMC.1 hw_mono hw_real hw_last hlim,
      signedMin_limit_top_not_min1 hR hl2 ⟨m, T, hMC.1⟩ hlim⟩
  · intro β hβ
    subst hβ
    obtain ⟨_, hstep | ⟨i, hi, h1β, hnot1⟩⟩ :=
      signedMin_succ_top_boundary hR hl1 hMC.1 hw_mono hw_real hw_last
    · exact Or.inl hstep
    · right
      have hi_pos : 0 < i.val := by
        by_contra h0
        have hi_eq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (by change i.val = 0; omega)
        rw [hi_eq] at hnot1
        exact hnot1 (hw_last ▸ hrow1 (Fin.last m))
      exact ⟨i, hi_pos, hi, h1β, hnot1⟩

/-- **Unconditional Combined Anatomy of `IsMinCardSignedMinOf` in Pure `R_3`:**
Adds `3 ≤ m` (size ≥ 4), existence of a strict `R 3`-edge, and the exact `R 3`-into-top iff
for limit `H₀`. -/
theorem minCardSignedMin_three_unconditional_anatomy
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {m : ℕ} {T : TblN 3 (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf R 3 m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl R 3 m T w)
    (hw_last : w (Fin.last m) = H₀) :
    3 ≤ m ∧
    (∃ i j : Fin (m + 1), i < j ∧ R 3 (w i) (w j)) ∧
    (Order.IsSuccLimit H₀ →
      ((∃ i : Fin (m + 1), i.val < m ∧ R 3 (w i) H₀) ↔
        (∀ y < H₀, ∃ z, y < z ∧ z < H₀ ∧ R 1 z H₀))) := by
  refine ⟨leastNonPosWall_three_size_ge_four hR hmin hMC.1,
    leastNonPosWall_three_has_row3_edge hR hmin hMC.1 hw_mono hw_real,
    fun hlim => signedMin_three_rowThree_into_top_iff_rowOne_cofinal hR hMC.1
      hw_mono hw_real hw_last hlim⟩

end MinCardCombined

/-! ### 6. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def tOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def tTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def tThree : NONote := ⟨ONote.oadd ONote.zero 3 ONote.zero, by decide⟩
private def tOmega : NONote := ⟨ONote.oadd tOne.val 1 ONote.zero, by decide⟩
private def tOmegaPlus1 : NONote := ⟨ONote.oadd tOne.val 1 tOne.val, by decide⟩
private def tOmegaPlus2 : NONote := ⟨ONote.oadd tOne.val 1 tTwo.val, by decide⟩
private def tOmegaSq : NONote := ⟨ONote.oadd tTwo.val 1 ONote.zero, by decide⟩
private def tOmegaSqPlus2 : NONote := ⟨ONote.oadd tTwo.val 1 tTwo.val, by decide⟩
private def tOmegaSqPlus3 : NONote := ⟨ONote.oadd tTwo.val 1 tThree.val, by decide⟩
private def tOmegaPowOmega : NONote := ⟨ONote.oadd tOmega.val 1 ONote.zero, by decide⟩
private def tOmegaPowOmegaPlusOmega1 : NONote :=
  ⟨ONote.oadd tOmega.val 1 tOmegaPlus1.val, by decide⟩
private def tOmegaPowOmegaPlusOmega2 : NONote :=
  ⟨ONote.oadd tOmega.val 1 tOmegaPlus2.val, by decide⟩

/-- `< ε₀` calibration via `R1Calculator`: verifies the exact `R_1`-endpoint boundary
`R_1(α, β) ∧ ¬ R_1(α, β + 1)` at `β = ω + 1` (`α = ω`), `β = ω² + 2` (`α = ω²`), and
`β = ω^ω + ω + 1` (`α = ω^ω`), illustrating the successor-top boundary dichotomy below `ε₀`. -/
theorem r1calc_top_anatomy_checks :
    endpoint tOmega.val = tOmegaPlus1.val ∧
    intervalCheck tOmega tOmegaPlus1 = true ∧
    intervalCheck tOmega tOmegaPlus2 = false ∧
    endpoint tOmegaSq.val = tOmegaSqPlus2.val ∧
    intervalCheck tOmegaSq tOmegaSqPlus2 = true ∧
    intervalCheck tOmegaSq tOmegaSqPlus3 = false ∧
    endpoint tOmegaPowOmega.val = tOmegaPowOmegaPlusOmega1.val ∧
    intervalCheck tOmegaPowOmega tOmegaPowOmegaPlusOmega1 = true ∧
    intervalCheck tOmegaPowOmega tOmegaPowOmegaPlusOmega2 = false := by
  decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy

#print axioms LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy.signedMin_pos_m_of_pos
#print axioms LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy.signedMin_limit_top_exists_rowTwo
#print axioms LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy.signedMin_limit_top_not_min1
#print axioms LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy.signedMin_succ_top_boundary
#print axioms LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy.signedMin_three_rowThree_into_top_iff_rowOne_cofinal
#print axioms LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy.signedMin_three_exists_rowThree_into_top_of_any_rowThree_into_top
#print axioms LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy.minCardSignedMin_unconditional_anatomy
#print axioms LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy.minCardSignedMin_three_unconditional_anatomy
#print axioms LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy.r1calc_top_anatomy_checks
