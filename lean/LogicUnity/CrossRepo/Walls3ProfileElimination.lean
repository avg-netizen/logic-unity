import LogicUnity.CrossRepo.Walls3PureBlockReduction
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import LogicUnity.CrossRepo.R3FirstLaws
import R1Calculator.Correctness

/-!
# WALLS3: Unconditional 3-Point & 4-Point Profile Elimination via Higher-Row Cofinality and `T * ω`-Block Shifting

Target: `ROADMAP.md` Queue 2 — `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (all sorry-free, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **General pure-`R₃` edge-level and truncation helpers:**
   - `edgeLevel3`: exact edge level `∈ {0, 1, 2, 3}` of a pair `(a, b)` in pure `R₃`, with
     characterization lemmas `edgeLevel3_iff_rows`, `edgeLevel3_eq_*_iff`, and table-realization
     criterion `realizesTbl_iff_edgeLevel3`.
   - `not_rows_ge_two_succ_right_N`: using `Proofs.N61.strict_higher_row_target_isLimit`, no
     successor ordinal `b + 1` is ever a strict `rows k`-target for `2 ≤ k ≤ lvl`.
   - `rowOne_limit_right` & `exists_succ_first_not_rowOne`: using `Proofs.N61.rowOne_right_at_limit`
     (Σ₁-limit-closure on the right), for any `a < b` with `¬ rows 1 a b`, the least `z > a` with
     `¬ rows 1 a z` is a successor ordinal `y + 1 ≤ b` with `rows 1 a y`.

2. **Six unconditional explicit 3-point witnesses below `T + 1`:**
   For any first proper row-3 pair `(a₀, T)` (`RowTargetsAbove R 3 T`, `a₀ < T`, `R 3 a₀ T`),
   we construct explicit strictly increasing tuples `0 < x 0 < x 1 < x 2 ≤ T + 1` realizing all
   six profiles:
   - `(0, 0, 3)` via `(1, a₀, T)`,
   - `(1, 1, 3)` via `(root (R 1) a₀, a₀, T)`,
   - `(2, 2, 3)` via `(v₀, a₀, T)` using `R3FirstLaws.third_source_rowTwo_cofinal`,
   - `(1, 3, 0)` via `(a₀, a₀ + 1, T)`,
   - `(2, 3, 1)` via `(a₀, y, T)` using `R3FirstLaws.third_target_rowOne_cofinal` + `row_succ_respects`,
   - `(3, 0, 0)` via `(a₀, T, T + 1)`.

3. **Unconditional `T * ω`-block lifting (`lift_3pt_to_4pt_pureBlock`):**
   Using `Walls3MulOmegaPowOmega.walls3_omega_pow_tower` (at `n = 0`: `M = T * ω`, `ρ = T + 1`,
   `R 1 (T * ω) (T * ω + (T + 1))`, `Min1 (R 1) (T * ω)`) and `min1_shift_iff_N`, any 3-point
   realization `0 < x 0 < x 1 < x 2 ≤ T + 1` lifts to a 4-point realization
   `(T * ω, T * ω + x 0, T * ω + x 1, T * ω + x 2)` with boundary level `1` and identical interior
   profile at top `≤ T * ω + (T + 1) < H₀`.

4. **Unconditional 3-point and 4-point pure-block profile elimination:**
   - **7 of 15 profiles eliminated unconditionally** in BOTH arbitrary 3-point minimal signed tables
     (no Case-1 or `w' 0 = δ` assumption!) AND 4-point pure-block minimal signed tables (`w' 0 = δ`):
     all 3 right-anchored profiles `(0,0,3)`, `(1,1,3)`, `(2,2,3)` (`no_3pt_row3_12`,
     `no_4pt_pureBlock_row3_23`), 2 of 3 spanning profiles `(1,3,0)`, `(2,3,1)`, and 2 of 9
     left-anchored profiles `(3,0,0)`, `(3,1,1)` (the latter via successor truncation of any
     `posPart` witness below `H₀`).
   - **Successor-endpoint obstruction for `(3, 1, 0)`** (`threePt_3_1_0_forces_succ_top`,
     `fourPt_pureBlock_3_1_0_forces_succ_top`): forces `H₀ = y + 1` (eliminating `(3, 1, 0)`
     whenever `Order.IsSuccLimit H₀`).
   - **Exact 8-profile residual theorems** (`threePoint_reduced_to_8_profiles`,
     `fourPoint_pureBlock_reduced_to_8_profiles`): any 3-point signed table or 4-point pure-block
     signed table with a strict `R 3`-edge witnessing `IsLeastNonPosWall R 3 H₀` has its profile
     in the exact same 8-element set `ResidualProfile3`:
     `{(2,3,0), (3,3,0), (3,3,1), (3,3,2), (3,1,0), (3,2,0), (3,2,1), (3,2,2)}`
     (and at most 7 when `Order.IsSuccLimit H₀`).

5. **`R1Calculator` `< ε₀` sanity checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.Walls3ProfileElimination

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode Walls3GlobalBoundBarrier
open Walls3PureBlockReduction Walls3MulOmegaPowOmega
open R3FirstLaws
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_mul_omega_lt_third_source)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem root_min)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open R3FirstReduct (RowTargetsAbove)
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Edge-Level Classification and General Pure-`R₃` Helpers -/

section Helpers

/-- Exact edge level `∈ {0, 1, 2, 3}` of a pair `(a, b)` in a `Rows` relation. -/
noncomputable def edgeLevel3 (R : Rows) (a b : O) : ℕ :=
  if R 3 a b then 3 else if R 2 a b then 2 else if R 1 a b then 1 else 0

theorem edgeLevel3_le_three (R : Rows) (a b : O) : edgeLevel3 R a b ≤ 3 := by
  unfold edgeLevel3; split_ifs <;> omega

theorem edgeLevel3_iff_rows (hR : presents (· ≤ 3) false R) {a b : O} (r : Fin 3) :
    R (r.val + 1) a b ↔ r.val + 1 ≤ edgeLevel3 R a b := by
  have h32 : R 3 a b → R 2 a b := fun h =>
    Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) h
  have h21 : R 2 a b → R 1 a b := fun h =>
    Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) h
  have h31 : R 3 a b → R 1 a b := fun h => h21 (h32 h)
  fin_cases r <;> unfold edgeLevel3
  · split_ifs with h3 h2 h1
    · exact iff_of_true (h31 h3) (by decide)
    · exact iff_of_true (h21 h2) (by decide)
    · exact iff_of_true h1 (by decide)
    · exact iff_of_false h1 (by decide)
  · split_ifs with h3 h2 h1
    · exact iff_of_true (h32 h3) (by decide)
    · exact iff_of_true h2 (by decide)
    · exact iff_of_false h2 (by decide)
    · exact iff_of_false h2 (by decide)
  · split_ifs with h3 h2 h1
    · exact iff_of_true h3 (by decide)
    · exact iff_of_false h3 (by decide)
    · exact iff_of_false h3 (by decide)
    · exact iff_of_false h3 (by decide)

theorem edgeLevel3_eq_zero_iff (hR : presents (· ≤ 3) false R) {a b : O} :
    edgeLevel3 R a b = 0 ↔ ¬ R 1 a b := by
  have h1 : R 1 a b ↔ 1 ≤ edgeLevel3 R a b := edgeLevel3_iff_rows hR ⟨0, by decide⟩
  constructor
  · intro h0 hr1; have := h1.1 hr1; omega
  · intro hn
    by_contra hne
    exact hn (h1.2 (by omega))

theorem edgeLevel3_eq_one_iff (hR : presents (· ≤ 3) false R) {a b : O} :
    edgeLevel3 R a b = 1 ↔ R 1 a b ∧ ¬ R 2 a b := by
  have h1 : R 1 a b ↔ 1 ≤ edgeLevel3 R a b := edgeLevel3_iff_rows hR ⟨0, by decide⟩
  have h2 : R 2 a b ↔ 2 ≤ edgeLevel3 R a b := edgeLevel3_iff_rows hR ⟨1, by decide⟩
  constructor
  · intro h; exact ⟨h1.2 (by omega), fun hr2 => by have := h2.1 hr2; omega⟩
  · rintro ⟨hr1, hnr2⟩
    have hge := h1.1 hr1
    have hlt : ¬ 2 ≤ edgeLevel3 R a b := fun h => hnr2 (h2.2 h)
    omega

theorem edgeLevel3_eq_two_iff (hR : presents (· ≤ 3) false R) {a b : O} :
    edgeLevel3 R a b = 2 ↔ R 2 a b ∧ ¬ R 3 a b := by
  have h2 : R 2 a b ↔ 2 ≤ edgeLevel3 R a b := edgeLevel3_iff_rows hR ⟨1, by decide⟩
  have h3 : R 3 a b ↔ 3 ≤ edgeLevel3 R a b := edgeLevel3_iff_rows hR ⟨2, by decide⟩
  constructor
  · intro h; exact ⟨h2.2 (by omega), fun hr3 => by have := h3.1 hr3; omega⟩
  · rintro ⟨hr2, hnr3⟩
    have hge := h2.1 hr2
    have hlt : ¬ 3 ≤ edgeLevel3 R a b := fun h => hnr3 (h3.2 h)
    omega

theorem edgeLevel3_eq_three_iff (hR : presents (· ≤ 3) false R) {a b : O} :
    edgeLevel3 R a b = 3 ↔ R 3 a b := by
  have h3 : R 3 a b ↔ 3 ≤ edgeLevel3 R a b := edgeLevel3_iff_rows hR ⟨2, by decide⟩
  have hle := edgeLevel3_le_three R a b
  constructor
  · intro h; exact h3.2 (by omega)
  · intro hr3; have := h3.1 hr3; omega

/-- Two strictly increasing tuples realize the same pure-`R₃` signed table iff all their
strict upper-triangular `edgeLevel3` values agree. -/
theorem realizesTbl_iff_edgeLevel3 (hR : presents (· ≤ 3) false R) {m : ℕ}
    {w u : Fin (m + 1) → O} (hw : StrictMono w) (hu : StrictMono u) :
    tblN R 3 (m + 1) (ext0 u) = tblN R 3 (m + 1) (ext0 w) ↔
      ∀ i j : Fin (m + 1), i < j → edgeLevel3 R (u i) (u j) = edgeLevel3 R (w i) (w j) := by
  constructor
  · intro hEq i j _
    have hiff : ∀ r : Fin 3, R (r.val + 1) (u i) (u j) ↔ R (r.val + 1) (w i) (w j) := by
      intro r
      have h := congrFun (congrArg Prod.snd (congrFun (congrFun hEq i) j)) r
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
        decide_eq_decide] at h
      exact h
    unfold edgeLevel3
    simp only [hiff ⟨2, by decide⟩, hiff ⟨1, by decide⟩, hiff ⟨0, by decide⟩]
  · intro hEq
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu.le_iff_le.trans hw.le_iff_le.symm)
    · funext r
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      refine decide_eq_decide.2 ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [edgeLevel3_iff_rows hR r, edgeLevel3_iff_rows hR r, hEq i j hij]
      · exact iff_of_true
          (RnHardWall.rows_refl_of_allowed hR (by omega) r.isLt (u i))
          (RnHardWall.rows_refl_of_allowed hR (by omega) r.isLt (w i))
      · refine iff_of_false (fun h => ?_) (fun h => ?_)
        · exact (hu hji).not_ge (Proofs.N61.presented_row_le hR r.isLt h)
        · exact (hw hji).not_ge (Proofs.N61.presented_row_le hR r.isLt h)

/-- No successor ordinal `b + 1` is ever a strict `rows k`-target for `2 ≤ k ≤ lvl`. -/
theorem not_rows_ge_two_succ_right_N {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows)
    {k : ℕ} (hk2 : 2 ≤ k) (hkl : k ≤ lvl) {a b : O} (hlt : a < b + 1) :
    ¬ rows k a (b + 1) := by
  intro h
  have hlim : Order.IsSuccLimit (b + 1) :=
    Proofs.N61.strict_higher_row_target_isLimit hR hk2 hkl hlt h
  rw [← Order.succ_eq_add_one] at hlim
  exact Order.not_isSuccLimit_succ b hlim

/-- **Σ₁-limit-closure on the right:** if `lam` is a limit ordinal, `a < lam`, and
`rows 1 a y` holds for all `y ∈ [a, lam)`, then `rows 1 a lam`. -/
theorem rowOne_limit_right {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hl : 1 ≤ lvl)
    {a lam : O} (hlim : Order.IsSuccLimit lam) (hal : a < lam)
    (hbelow : ∀ y, a ≤ y → y < lam → rows 1 a y) :
    rows 1 a lam :=
  Proofs.N61.rowOne_right_at_limit hR hl hal
    (fun _ hp => hlim.isSuccPrelimit.lt_iff_exists_lt.mp hp) hbelow

/-- **Successor truncation of `¬ rows 1 a b`:**
For any `a < b` with `¬ rows 1 a b`, there is an ordinal `y` with `a ≤ y`, `y + 1 ≤ b`,
`rows 1 a y`, and `¬ rows 1 a (y + 1)` (the exact `rows 1`-endpoint of `a` plus 1). -/
theorem exists_succ_first_not_rowOne {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hl : 1 ≤ lvl)
    {a b : O} (hab : a < b) (hnot : ¬ rows 1 a b) :
    ∃ y : O, a ≤ y ∧ y + 1 ≤ b ∧ rows 1 a y ∧ ¬ rows 1 a (y + 1) := by
  let S : Set O := { z : O | a < z ∧ ¬ rows 1 a z }
  have hSne : S.Nonempty := ⟨b, hab, hnot⟩
  let z : O := sInf S
  have hz_mem : z ∈ S := csInf_mem hSne
  have hz_le : z ≤ b := csInf_le' ⟨hab, hnot⟩
  have hbelow : ∀ y, a ≤ y → y < z → rows 1 a y := by
    intro y hay hyz
    rcases hay.eq_or_lt with rfl | hlt
    · exact RnHardWall.rows_refl_of_allowed hR one_pos hl a
    · by_contra hn
      exact not_lt_of_ge (csInf_le' (show y ∈ S from ⟨hlt, hn⟩)) hyz
  have hnot_lim : ¬ Order.IsSuccLimit z := fun hlim =>
    hz_mem.2 (rowOne_limit_right hR hl hlim hz_mem.1 hbelow)
  have hz_ne0 : z ≠ 0 := ne_of_gt ((zero_le (a := a)).trans_lt hz_mem.1)
  have hnot_pre : ¬ Order.IsSuccPrelimit z := fun hpre =>
    hnot_lim ⟨fun hmin => hz_ne0 (le_antisymm (hmin (zero_le (a := z))) zero_le), hpre⟩
  rw [Order.isSuccPrelimit_iff_succ_lt] at hnot_pre
  push Not at hnot_pre
  obtain ⟨y, hyz, hzy⟩ := hnot_pre
  have hEq : z = y + 1 := by
    have h1 : y + 1 ≤ z := Order.succ_le_of_lt hyz
    have h2 : z ≤ y + 1 := by simpa [Order.succ_eq_add_one] using hzy
    exact le_antisymm h2 h1
  have hay : a ≤ y := by
    have hlt : a < y + 1 := hEq ▸ hz_mem.1
    exact Order.lt_succ_iff.mp (by simpa [Order.succ_eq_add_one] using hlt)
  exact ⟨y, hay, hEq ▸ hz_le, hbelow y hay hyz, hEq ▸ hz_mem.2⟩

end Helpers

/-! ### 2. Six Explicit 3-Point Realizations Below `T + 1` and `T * ω`-Block Lifting -/

section ExplicitWitnesses

variable {R : Rows}

/-- Helper: given a first proper `R 3`-pair `(a₀, T)`, `1 < a₀ < T`, `HardWall R T`,
`T + 1 < H₀`, and `T * ω + (T + 1) < H₀` for any `IsLeastNonPosWall R 3 H₀`. -/
theorem first_row3_pair_bounds (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    (1 : O) < a₀ ∧ 0 < T ∧ HardWall R T ∧
    T + 1 < H₀ ∧ T * ω + (T + 1) < H₀ := by
  have hcb_mul : coreBound * ω < a₀ := coreBound_mul_omega_lt_third_source hR ha₀ hr
  have h1_lt_a0 : (1 : O) < a₀ := by
    have h1_le_cb : (1 : O) ≤ coreBound := Order.one_le_iff_pos.2 RnBeyondCore.coreBound_pos
    have h1_lt_w : (1 : O) < ω := by simp
    have h1_lt_cbw : (1 : O) < coreBound * ω :=
      calc (1 : O) < ω := h1_lt_w
        _ = 1 * ω := (one_mul ω).symm
        _ ≤ coreBound * ω := mul_le_mul_left h1_le_cb ω
    exact h1_lt_cbw.trans hcb_mul
  have hTpos : 0 < T := (zero_lt_one.trans h1_lt_a0).trans ha₀
  -- `T ∈ PosMinSet R 3` (via the 2-point demand `R 3 (w 0) (w 1)`), hence `HardWall R T`.
  have hT_posMem : T ∈ PosMinSet R 3 := by
    let D : PosDemand 3 1 := fun i j r => decide (i = 0 ∧ j = 1 ∧ r.val = 2)
    let wT : Fin 2 → O := ![a₀, T]
    have hwT_mono : StrictMono wT := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
      simpa [wT] using ha₀
    refine ⟨1, D, ⟨wT, ⟨hwT_mono, fun i j r hd => ?_⟩, rfl⟩, fun v hv => ?_⟩
    · simp only [D, decide_eq_true_eq] at hd
      obtain ⟨rfl, rfl, hr2⟩ := hd
      have hr3 : r.val + 1 = 3 := by omega
      rw [hr3]; simpa [wT] using hr
    · have hv3 : R 3 (v 0) (v 1) := hv.2 0 1 ⟨2, by decide⟩ (by simp [D])
      exact hT (v 0) (v 1) (hv.1 (by decide : (0 : Fin 2) < 1)) hv3
  have hTW : HardWall R T :=
    signedMinSet_subset_hardWall hR (by decide) (posMinSet_subset_signedMinSet R 3 hT_posMem)
  have htower0 := walls3_omega_pow_tower hR hT ha₀ hr 0
  have hH1_eq : T * ω ^ ((1 : ℕ) : O) + (T + ((1 : ℕ) : O)) = T * ω + (T + 1) := by simp
  have hH1_lt : T * ω + (T + 1) < H₀ := by
    by_contra hge; push Not at hge
    have hAll := htower0.2.2.2.2.2.1
    rw [hH1_eq] at hAll
    exact hmin.2.1 (hAll H₀ hge hmin.1)
  have hT1_lt : T + 1 < H₀ := (le_add_self (a := T + 1) (b := T * ω)).trans_lt hH1_lt
  exact ⟨h1_lt_a0, hTpos, hTW, hT1_lt, hH1_lt⟩

/-- **Unconditional `T * ω`-block lifting:**
Given any strictly increasing 3-point tuple `0 < x 0 < x 1 < x 2 ≤ T + 1`,
the 4-point tuple `(T * ω, T * ω + x 0, T * ω + x 1, T * ω + x 2)` is strictly increasing,
has top `≤ T * ω + (T + 1) < H₀`, has boundary `edgeLevel3` equal to `1` on all `(0, j)` (`j > 0`),
and has the exact same interior `edgeLevel3` values on `(i + 1, j + 1)` as `x` on `(i, j)`. -/
theorem lift_3pt_to_4pt_pureBlock (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {x : Fin 3 → O} (hx_mono : StrictMono x) (hx_pos : 0 < x 0) (hx_top : x 2 ≤ T + 1) :
    let u : Fin 4 → O := fun i =>
      if _ : i.val = 0 then T * ω else T * ω + x ⟨i.val - 1, by omega⟩
    StrictMono u ∧ u 3 < H₀ ∧
      (∀ j : Fin 4, 0 < j.val → edgeLevel3 R (u 0) (u j) = 1) ∧
      (∀ i j : Fin 3, i < j →
        edgeLevel3 R (u ⟨i.val + 1, by omega⟩) (u ⟨j.val + 1, by omega⟩) =
          edgeLevel3 R (x i) (x j)) := by
  have hbounds := first_row3_pair_bounds hR hT ha₀ hr hmin
  have htower0 := walls3_omega_pow_tower hR hT ha₀ hr 0
  have hM_eq : T * ω ^ ((1 : ℕ) : O) = T * ω := by simp
  have hρ_eq : T + ((1 : ℕ) : O) = T + 1 := by simp
  have hreach : R 1 (T * ω) (T * ω + (T + 1)) := by
    have h := htower0.1; rwa [hM_eq, hρ_eq] at h
  have hM_min1 : Min1 (R 1) (T * ω) := by
    have h := htower0.2.1; rwa [hM_eq] at h
  dsimp only
  set u : Fin 4 → O := fun i =>
    if hi : i.val = 0 then T * ω else T * ω + x ⟨i.val - 1, by omega⟩
  have hx_pos_all : ∀ k : Fin 3, 0 < x k := fun k =>
    hx_pos.trans_le (hx_mono.monotone (Fin.zero_le k))
  have hx_le_top : ∀ k : Fin 3, x k ≤ T + 1 := fun k =>
    (hx_mono.monotone (show k ≤ 2 by fin_cases k <;> decide)).trans hx_top
  have hu_mono : StrictMono u := by
    intro i j hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · omega
    · simp only [u, hi, hj, ↓reduceDIte]
      exact lt_add_of_pos_right (T * ω) (hx_pos_all ⟨j.val - 1, by omega⟩)
    · omega
    · simp only [u, hi, hj, ↓reduceDIte]
      exact (add_lt_add_iff_left (T * ω)).2 (hx_mono (by
        change i.val - 1 < j.val - 1; change i.val < j.val at hij; omega))
  have hu3_lt : u 3 < H₀ := by
    have hu3_eq : u 3 = T * ω + x 2 := by simp [u]
    rw [hu3_eq]
    exact ((add_le_add_iff_left (T * ω)).2 hx_top).trans_lt hbounds.2.2.2.2
  have hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (u 0) (u j) = 1 := by
    intro j hj
    have hj0 : j.val ≠ 0 := by omega
    have hu0 : u 0 = T * ω := by simp [u]
    have huj : u j = T * ω + x ⟨j.val - 1, by omega⟩ := by
      dsimp only [u]; rw [dif_neg hj0]
    rw [hu0, huj, edgeLevel3_eq_one_iff hR]
    refine ⟨?_, ?_⟩
    · exact (rowOneLaws_N hR (by decide)).between hreach le_self_add
        ((add_le_add_iff_left (T * ω)).2 (hx_le_top ⟨j.val - 1, by omega⟩))
    · exact min1_not_rows_ge_two_N hR (by decide) hM_min1 le_rfl (by decide)
        (lt_add_of_pos_right (T * ω) (hx_pos_all ⟨j.val - 1, by omega⟩))
  have hint : ∀ i j : Fin 3, i < j →
      edgeLevel3 R (u ⟨i.val + 1, by omega⟩) (u ⟨j.val + 1, by omega⟩) =
        edgeLevel3 R (x i) (x j) := by
    intro i j hij
    have hui : u ⟨i.val + 1, by omega⟩ = T * ω + x i := by simp [u]
    have huj : u ⟨j.val + 1, by omega⟩ = T * ω + x j := by simp [u]
    rw [hui, huj]
    have hshift : ∀ r : Fin 3,
        R (r.val + 1) (T * ω + x i) (T * ω + x j) ↔ R (r.val + 1) (x i) (x j) := fun r =>
      min1_shift_iff_N hR (by decide) hM_min1 (x j) (x i) (hx_pos_all i) (hx_mono hij).le
        (r.val + 1) (by omega) r.isLt
    unfold edgeLevel3
    simp only [hshift ⟨2, by decide⟩, hshift ⟨1, by decide⟩, hshift ⟨0, by decide⟩]
  exact ⟨hu_mono, hu3_lt, hbdry, hint⟩

/-- **Explicit 3-point witness for `(0, 0, 3)`:** `(1, a₀, T)`. -/
theorem witness_0_0_3 (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    ∃ x : Fin 3 → O, StrictMono x ∧ 0 < x 0 ∧ x 2 ≤ T + 1 ∧
      edgeLevel3 R (x 0) (x 1) = 0 ∧
      edgeLevel3 R (x 0) (x 2) = 0 ∧
      edgeLevel3 R (x 1) (x 2) = 3 := by
  have hb := first_row3_pair_bounds hR hT ha₀ hr hmin
  let x : Fin 3 → O := ![1, a₀, T]
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp [x]
    · exact hb.1
    · exact hb.1.trans ha₀
    · exact ha₀
  have hW1 : HardWall R 1 := hardWall_one hR (by decide)
  refine ⟨x, hx_mono, by simp [x], by simp [x], ?_, ?_, ?_⟩
  · rw [edgeLevel3_eq_zero_iff hR]; exact hW1 1 le_rfl a₀ hb.1
  · rw [edgeLevel3_eq_zero_iff hR]; exact hW1 1 le_rfl T (hb.1.trans ha₀)
  · rw [edgeLevel3_eq_three_iff hR]; exact hr

/-- **Explicit 3-point witness for `(1, 1, 3)`:** `(root (R 1) a₀, a₀, T)`. -/
theorem witness_1_1_3 (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    ∃ x : Fin 3 → O, StrictMono x ∧ 0 < x 0 ∧ x 2 ≤ T + 1 ∧
      edgeLevel3 R (x 0) (x 1) = 1 ∧
      edgeLevel3 R (x 0) (x 2) = 1 ∧
      edgeLevel3 R (x 1) (x 2) = 3 := by
  have hb := first_row3_pair_bounds hR hT ha₀ hr hmin
  have hL := rowOneLaws_N hR (by decide : 1 ≤ 3)
  let r₀ : O := root (R 1) a₀
  have hr₀_mem : R 1 r₀ a₀ := root_mem hL a₀
  have hr₀_min : Min1 (R 1) r₀ := root_min hL a₀
  have hr₀_lt_a₀ : r₀ < a₀ := by
    have hle : r₀ ≤ a₀ := Proofs.N61.presented_row_le hR (by decide) hr₀_mem
    refine lt_of_le_of_ne hle fun hEq => ?_
    have ha₀_min : Min1 (R 1) a₀ := hEq ▸ hr₀_min
    exact min1_not_rows_ge_two_N hR (by decide) ha₀_min (by decide) (by decide) ha₀ hr
  have hr₀_pos : 0 < r₀ := by
    by_contra h0
    have hr₀0 : r₀ = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [hr₀0] at hr₀_mem
    exact hardWall_zero hR (by decide) 0 le_rfl a₀ (zero_lt_one.trans hb.1) hr₀_mem
  have hr₀_T : R 1 r₀ T :=
    Proofs.N61.presented_row_trans hR (by decide) hr₀_mem
      (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr)
  let x : Fin 3 → O := ![r₀, a₀, T]
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp [x]
    · exact hr₀_lt_a₀
    · exact hr₀_lt_a₀.trans ha₀
    · exact ha₀
  refine ⟨x, hx_mono, by simp [x, hr₀_pos], by simp [x], ?_, ?_, ?_⟩
  · rw [edgeLevel3_eq_one_iff hR]
    exact ⟨hr₀_mem, min1_not_rows_ge_two_N hR (by decide) hr₀_min le_rfl (by decide) hr₀_lt_a₀⟩
  · rw [edgeLevel3_eq_one_iff hR]
    exact ⟨hr₀_T, min1_not_rows_ge_two_N hR (by decide) hr₀_min le_rfl (by decide) (hr₀_lt_a₀.trans ha₀)⟩
  · rw [edgeLevel3_eq_three_iff hR]; exact hr

/-- **Explicit 3-point witness for `(2, 2, 3)`:** `(v₀, a₀, T)` via `R3FirstLaws.third_source_rowTwo_cofinal`. -/
theorem witness_2_2_3 (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    ∃ x : Fin 3 → O, StrictMono x ∧ 0 < x 0 ∧ x 2 ≤ T + 1 ∧
      edgeLevel3 R (x 0) (x 1) = 2 ∧
      edgeLevel3 R (x 0) (x 2) = 2 ∧
      edgeLevel3 R (x 1) (x 2) = 3 := by
  have hb := first_row3_pair_bounds hR hT ha₀ hr hmin
  have ha₀_pos : 0 < a₀ := zero_lt_one.trans hb.1
  obtain ⟨v₀, hv₀_pos, hv₀_lt, hv₀_2⟩ :=
    R3FirstLaws.third_source_rowTwo_cofinal hR (by decide) (by decide) (by decide) ha₀ hr 0 ha₀_pos
  have hv₀_2T : R 2 v₀ T :=
    Proofs.N61.presented_row_trans hR (by decide) hv₀_2
      (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr)
  have hnot3_va : ¬ R 3 v₀ a₀ := fun h3 =>
    ha₀.not_ge (hT v₀ a₀ hv₀_lt h3)
  have hnot3_vT : ¬ R 3 v₀ T := fun h3 =>
    hnot3_va (R3FirstLaws.row_succ_respects (i := 2) hR (by decide) (by decide) (by decide)
      hv₀_lt.le h3 (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr))
  let x : Fin 3 → O := ![v₀, a₀, T]
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp [x]
    · exact hv₀_lt
    · exact hv₀_lt.trans ha₀
    · exact ha₀
  refine ⟨x, hx_mono, by simp [x, hv₀_pos], by simp [x], ?_, ?_, ?_⟩
  · rw [edgeLevel3_eq_two_iff hR]; exact ⟨hv₀_2, hnot3_va⟩
  · rw [edgeLevel3_eq_two_iff hR]; exact ⟨hv₀_2T, hnot3_vT⟩
  · rw [edgeLevel3_eq_three_iff hR]; exact hr

/-- **Explicit 3-point witness for `(1, 3, 0)`:** `(a₀, a₀ + 1, T)`. -/
theorem witness_1_3_0 (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    ∃ x : Fin 3 → O, StrictMono x ∧ 0 < x 0 ∧ x 2 ≤ T + 1 ∧
      edgeLevel3 R (x 0) (x 1) = 1 ∧
      edgeLevel3 R (x 0) (x 2) = 3 ∧
      edgeLevel3 R (x 1) (x 2) = 0 := by
  have hb := first_row3_pair_bounds hR hT ha₀ hr hmin
  have hT_lim : Order.IsSuccLimit T :=
    Proofs.N61.strict_higher_row_target_isLimit hR (by decide : 2 ≤ 3) (by decide) ha₀ hr
  have ha1_lt : a₀ + 1 < T := by
    simpa [Order.succ_eq_add_one] using hT_lim.isSuccPrelimit.succ_lt ha₀
  have h1_aT : R 1 a₀ T := Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr
  have h1_aa1 : R 1 a₀ (a₀ + 1) :=
    (rowOneLaws_N hR (by decide)).between h1_aT (Order.lt_succ a₀).le ha1_lt.le
  have hnot2_aa1 : ¬ R 2 a₀ (a₀ + 1) :=
    not_rows_ge_two_succ_right_N hR le_rfl (by decide) (Order.lt_succ a₀)
  have hnot1_a1T : ¬ R 1 (a₀ + 1) T :=
    not_rows_succ_left_N hR (by decide) le_rfl (by decide) ha1_lt
  let x : Fin 3 → O := ![a₀, a₀ + 1, T]
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp [x]
    · exact Order.lt_succ a₀
    · exact ha₀
    · exact ha1_lt
  refine ⟨x, hx_mono, by simp [x, zero_lt_one.trans hb.1], by simp [x], ?_, ?_, ?_⟩
  · rw [edgeLevel3_eq_one_iff hR]; exact ⟨h1_aa1, hnot2_aa1⟩
  · rw [edgeLevel3_eq_three_iff hR]; exact hr
  · rw [edgeLevel3_eq_zero_iff hR]; exact hnot1_a1T

/-- **Explicit 3-point witness for `(2, 3, 1)`:** `(a₀, y, T)` via `R3FirstLaws.third_target_rowOne_cofinal`. -/
theorem witness_2_3_1 (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    ∃ x : Fin 3 → O, StrictMono x ∧ 0 < x 0 ∧ x 2 ≤ T + 1 ∧
      edgeLevel3 R (x 0) (x 1) = 2 ∧
      edgeLevel3 R (x 0) (x 2) = 3 ∧
      edgeLevel3 R (x 1) (x 2) = 1 := by
  have hb := first_row3_pair_bounds hR hT ha₀ hr hmin
  obtain ⟨y, ha₀y, hyT, h1_yT⟩ :=
    R3FirstLaws.third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) ha₀ hr a₀ ha₀
  have h2_aT : R 2 a₀ T := Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr
  have h2_ay : R 2 a₀ y :=
    R3FirstLaws.row_succ_respects (i := 1) hR one_pos (by decide) (by decide) ha₀y.le h2_aT h1_yT
  have hnot3_ay : ¬ R 3 a₀ y := fun h3 => hyT.not_ge (hT a₀ y ha₀y h3)
  have hnot2_yT : ¬ R 2 y T := fun h2 =>
    hnot3_ay (R3FirstLaws.row_succ_respects (i := 2) hR (by decide) (by decide) (by decide) ha₀y.le hr h2)
  let x : Fin 3 → O := ![a₀, y, T]
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp [x]
    · exact ha₀y
    · exact ha₀
    · exact hyT
  refine ⟨x, hx_mono, by simp [x, zero_lt_one.trans hb.1], by simp [x], ?_, ?_, ?_⟩
  · rw [edgeLevel3_eq_two_iff hR]; exact ⟨h2_ay, hnot3_ay⟩
  · rw [edgeLevel3_eq_three_iff hR]; exact hr
  · rw [edgeLevel3_eq_one_iff hR]; exact ⟨h1_yT, hnot2_yT⟩

/-- **Explicit 3-point witness for `(3, 0, 0)`:** `(a₀, T, T + 1)`. -/
theorem witness_3_0_0 (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    ∃ x : Fin 3 → O, StrictMono x ∧ 0 < x 0 ∧ x 2 ≤ T + 1 ∧
      edgeLevel3 R (x 0) (x 1) = 3 ∧
      edgeLevel3 R (x 0) (x 2) = 0 ∧
      edgeLevel3 R (x 1) (x 2) = 0 := by
  have hb := first_row3_pair_bounds hR hT ha₀ hr hmin
  let x : Fin 3 → O := ![a₀, T, T + 1]
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp [x]
    · exact ha₀
    · exact ha₀.trans (Order.lt_succ T)
    · exact Order.lt_succ T
  refine ⟨x, hx_mono, by simp [x, zero_lt_one.trans hb.1], by simp [x], ?_, ?_, ?_⟩
  · rw [edgeLevel3_eq_three_iff hR]; exact hr
  · rw [edgeLevel3_eq_zero_iff hR]; exact hb.2.2.1 a₀ ha₀.le (T + 1) (Order.lt_succ T)
  · rw [edgeLevel3_eq_zero_iff hR]; exact hb.2.2.1 T le_rfl (T + 1) (Order.lt_succ T)

end ExplicitWitnesses

/-! ### 3. Unconditional 3-Point Profile Elimination (Arbitrary Signed Tables) -/

section ThreePointElimination

variable {R : Rows}

/-- The 8 surviving 3-point (and 4-point pure-block interior) profiles in pure `R₃`. -/
def ResidualProfile3 (l01 l02 l12 : ℕ) : Prop :=
  (l01 = 2 ∧ l02 = 3 ∧ l12 = 0) ∨
  (l01 = 3 ∧ l02 = 3 ∧ l12 = 0) ∨
  (l01 = 3 ∧ l02 = 3 ∧ l12 = 1) ∨
  (l01 = 3 ∧ l02 = 3 ∧ l12 = 2) ∨
  (l01 = 3 ∧ l02 = 1 ∧ l12 = 0) ∨
  (l01 = 3 ∧ l02 = 2 ∧ l12 = 0) ∨
  (l01 = 3 ∧ l02 = 2 ∧ l12 = 1) ∨
  (l01 = 3 ∧ l02 = 2 ∧ l12 = 2)

/-- Helper: if a 3-point table `(2, T', w')` witnessing `IsSignedMinOf R 3 2 T' H₀` has edge
profile matching some `x` with `x 2 < H₀`, contradiction. -/
private theorem elim_3pt_by_witness (hR : presents (· ≤ 3) false R)
    {H₀ : O} {T' : TblN 3 3} {w' x : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀)
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w')
    (hx_mono : StrictMono x) (hx_top : x 2 < H₀)
    (h01 : edgeLevel3 R (x 0) (x 1) = edgeLevel3 R (w' 0) (w' 1))
    (h02 : edgeLevel3 R (x 0) (x 2) = edgeLevel3 R (w' 0) (w' 2))
    (h12 : edgeLevel3 R (x 1) (x 2) = edgeLevel3 R (w' 1) (w' 2)) : False := by
  have hx_real : RealizesTbl R 3 2 T' x := by
    rw [← hw'_real]
    refine (realizesTbl_iff_edgeLevel3 hR hw'_mono hx_mono).2 fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    · exact h01
    · exact h02
    · exact h12
  exact hx_top.not_ge (hT'.2 x hx_real)

/-- **Unconditional elimination of `(3, 1, 1)` in arbitrary 3-point signed tables.** -/
theorem no_3pt_3_1_1 (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀)
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w')
    (h01 : edgeLevel3 R (w' 0) (w' 1) = 3)
    (h02 : edgeLevel3 R (w' 0) (w' 2) = 1)
    (h12 : edgeLevel3 R (w' 1) (w' 2) = 1) : False := by
  obtain ⟨⟨u, hu_sat, hu_lt⟩, _⟩ := leastNonPosWall_pureBlock_has_neg_edge hR hmin hT'
  have hpos_eq : ∀ (i j : Fin 3) (r : Fin 3),
      Walls3GlobalBoundBarrier.posPart T' i j r = true ↔ R (r.val + 1) (w' i) (w' j) := by
    intro i j r
    have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw'_real i) j)) r
    simp only [Walls3GlobalBoundBarrier.posPart]
    rw [← hEq]
    simp [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt]
  have hu3_01 : R 3 (u 0) (u 1) :=
    hu_sat.2 0 1 ⟨2, by decide⟩ ((hpos_eq 0 1 ⟨2, by decide⟩).2 ((edgeLevel3_eq_three_iff hR).1 h01))
  have hu1_12 : R 1 (u 1) (u 2) :=
    hu_sat.2 1 2 ⟨0, by decide⟩ ((hpos_eq 1 2 ⟨0, by decide⟩).2 ((edgeLevel3_eq_one_iff hR).1 h12).1)
  have hu1_le : u 1 + 1 ≤ u 2 := Order.succ_le_of_lt (hu_sat.1 (by decide : (1 : Fin 3) < 2))
  have hu1_succ : R 1 (u 1) (u 1 + 1) :=
    (rowOneLaws_N hR (by decide)).between hu1_12 (Order.lt_succ (u 1)).le hu1_le
  have hu0_succ : R 1 (u 0) (u 1 + 1) :=
    Proofs.N61.presented_row_trans hR (by decide)
      (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hu3_01) hu1_succ
  let x : Fin 3 → O := ![u 0, u 1, u 1 + 1]
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp [x]
    · exact hu_sat.1 (by decide : (0 : Fin 3) < 1)
    · exact (hu_sat.1 (by decide : (0 : Fin 3) < 1)).trans (Order.lt_succ (u 1))
    · exact Order.lt_succ (u 1)
  refine elim_3pt_by_witness hR hT' hw'_mono hw'_real hx_mono (hu1_le.trans_lt hu_lt) ?_ ?_ ?_
  · rw [h01, edgeLevel3_eq_three_iff hR]; exact hu3_01
  · rw [h02, edgeLevel3_eq_one_iff hR]
    exact ⟨hu0_succ, not_rows_ge_two_succ_right_N hR le_rfl (by decide)
      ((hu_sat.1 (by decide : (0 : Fin 3) < 1)).trans (Order.lt_succ (u 1)))⟩
  · rw [h12, edgeLevel3_eq_one_iff hR]
    exact ⟨hu1_succ, not_rows_ge_two_succ_right_N hR le_rfl (by decide) (Order.lt_succ (u 1))⟩

/-- **Successor-endpoint obstruction for `(3, 1, 0)` in arbitrary 3-point signed tables:**
forces `H₀ = y + 1` with `R 1 (w' 1) y` and `¬ R 1 (w' 1) (y + 1)` (hence impossible whenever
`Order.IsSuccLimit H₀`). -/
theorem threePt_3_1_0_forces_succ_top (hR : presents (· ≤ 3) false R)
    {H₀ : O} {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀)
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w') (hw'_last : w' 2 = H₀)
    (_h01 : edgeLevel3 R (w' 0) (w' 1) = 3)
    (h02 : edgeLevel3 R (w' 0) (w' 2) = 1)
    (h12 : edgeLevel3 R (w' 1) (w' 2) = 0) :
    ∃ y : O, H₀ = y + 1 ∧ w' 1 ≤ y ∧ R 1 (w' 1) y ∧ ¬ R 1 (w' 1) (y + 1) := by
  have h12_not : ¬ R 1 (w' 1) (w' 2) := (edgeLevel3_eq_zero_iff hR).1 h12
  have h02_1 : R 1 (w' 0) (w' 2) := ((edgeLevel3_eq_one_iff hR).1 h02).1
  obtain ⟨y, hw1y, hy1_le, h1_wy, hnot_wy1⟩ :=
    exists_succ_first_not_rowOne hR (by decide) (hw'_mono (by decide : (1 : Fin 3) < 2)) h12_not
  have h0y1_1 : R 1 (w' 0) (y + 1) :=
    (rowOneLaws_N hR (by decide)).between h02_1
      ((hw'_mono (by decide : (0 : Fin 3) < 1)).le.trans (hw1y.trans (Order.lt_succ y).le)) hy1_le
  have h0y1_not2 : ¬ R 2 (w' 0) (y + 1) :=
    not_rows_ge_two_succ_right_N hR le_rfl (by decide)
      ((hw'_mono (by decide : (0 : Fin 3) < 1)).trans_le (hw1y.trans (Order.lt_succ y).le))
  let x : Fin 3 → O := ![w' 0, w' 1, y + 1]
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp [x]
    · exact hw'_mono (by decide : (0 : Fin 3) < 1)
    · exact (hw'_mono (by decide : (0 : Fin 3) < 1)).trans_le (hw1y.trans (Order.lt_succ y).le)
    · exact hw1y.trans_lt (Order.lt_succ y)
  have hx_real : RealizesTbl R 3 2 T' x := by
    rw [← hw'_real]
    refine (realizesTbl_iff_edgeLevel3 hR hw'_mono hx_mono).2 fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> dsimp [x]
    · rw [h02]; exact (edgeLevel3_eq_one_iff hR).2 ⟨h0y1_1, h0y1_not2⟩
    · rw [h12]; exact (edgeLevel3_eq_zero_iff hR).2 hnot_wy1
  have hH0_le : H₀ ≤ y + 1 := by simpa [x] using hT'.2 x hx_real
  have hEq : H₀ = y + 1 := le_antisymm hH0_le (hw'_last ▸ hy1_le)
  exact ⟨y, hEq, hw1y, h1_wy, hnot_wy1⟩

/-- **Unconditional elimination of ALL right-anchored `R 3` 3-point signed tables (`¬ R 3 (w' 1) (w' 2)`):**
eliminates `(0,0,3)`, `(1,1,3)`, and `(2,2,3)` with zero Case-1 or `w' 0 = δ` assumptions. -/
theorem no_3pt_row3_12 (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀)
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w') :
    ¬ R 3 (w' 1) (w' 2) := by
  intro hr12
  have hb := first_row3_pair_bounds hR hT ha₀ hr hmin
  have h12_3 : edgeLevel3 R (w' 1) (w' 2) = 3 := (edgeLevel3_eq_three_iff hR).2 hr12
  have h01_eq_02 : edgeLevel3 R (w' 0) (w' 1) = edgeLevel3 R (w' 0) (w' 2) := by
    have hiff : ∀ r : Fin 3, R (r.val + 1) (w' 0) (w' 1) ↔ R (r.val + 1) (w' 0) (w' 2) := by
      intro r
      constructor
      · intro h
        exact Proofs.N61.presented_row_trans hR r.isLt h
          (Proofs.N61.presented_row_down hR r.isLt (by decide) (by omega) hr12)
      · intro h
        fin_cases r
        · exact (rowOneLaws_N hR (by decide)).between h
            (hw'_mono (by decide : (0 : Fin 3) < 1)).le (hw'_mono (by decide : (1 : Fin 3) < 2)).le
        · exact R3FirstLaws.row_succ_respects (i := 1) hR one_pos (by decide) (by decide)
            (hw'_mono (by decide : (0 : Fin 3) < 1)).le h
            (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr12)
        · exact R3FirstLaws.row_succ_respects (i := 2) hR (by decide) (by decide) (by decide)
            (hw'_mono (by decide : (0 : Fin 3) < 1)).le h
            (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr12)
    unfold edgeLevel3
    simp only [hiff ⟨2, by decide⟩, hiff ⟨1, by decide⟩, hiff ⟨0, by decide⟩]
  have hle : edgeLevel3 R (w' 0) (w' 1) ≤ 3 := edgeLevel3_le_three R (w' 0) (w' 1)
  have hnot3 : edgeLevel3 R (w' 0) (w' 1) ≠ 3 := by
    intro h3
    obtain ⟨⟨u, hu_sat, hu_lt⟩, hneg⟩ := leastNonPosWall_pureBlock_has_neg_edge hR hmin hT'
    obtain ⟨i, j, r, hij, hfalse, _⟩ := hneg u hu_sat hu_lt
    have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw'_real i) j)) r
    simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte] at hEq
    have hrow : R (r.val + 1) (w' i) (w' j) := by
      rw [edgeLevel3_iff_rows hR r]
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
      · change r.val + 1 ≤ edgeLevel3 R (w' 0) (w' 1); rw [h3]; exact r.isLt
      · change r.val + 1 ≤ edgeLevel3 R (w' 0) (w' 2); rw [← h01_eq_02, h3]; exact r.isLt
      · change r.val + 1 ≤ edgeLevel3 R (w' 1) (w' 2); rw [h12_3]; exact r.isLt
    have htrue : (T' i j).2 r = true := by rw [← hEq, decide_eq_true_eq]; exact hrow
    simp [htrue] at hfalse
  interval_cases h01 : edgeLevel3 R (w' 0) (w' 1)
  · obtain ⟨x, hx_mono, _, hx_top, hx01, hx02, hx12⟩ := witness_0_0_3 hR hT ha₀ hr hmin
    exact elim_3pt_by_witness hR hT' hw'_mono hw'_real hx_mono (hx_top.trans_lt hb.2.2.2.1)
      (by omega) (by omega) (by omega)
  · obtain ⟨x, hx_mono, _, hx_top, hx01, hx02, hx12⟩ := witness_1_1_3 hR hT ha₀ hr hmin
    exact elim_3pt_by_witness hR hT' hw'_mono hw'_real hx_mono (hx_top.trans_lt hb.2.2.2.1)
      (by omega) (by omega) (by omega)
  · obtain ⟨x, hx_mono, _, hx_top, hx01, hx02, hx12⟩ := witness_2_2_3 hR hT ha₀ hr hmin
    exact elim_3pt_by_witness hR hT' hw'_mono hw'_real hx_mono (hx_top.trans_lt hb.2.2.2.1)
      (by omega) (by omega) (by omega)
  · exact absurd rfl hnot3

/-- **Main 3-point residual theorem (`threePoint_reduced_to_8_profiles`):**
Unconditionally (no Case-1 or `w' 0 = δ` assumption), for any `IsLeastNonPosWall R 3 H₀`
and any 3-point minimal signed table `(2, T', w')` with a strict `R 3`-edge witnessing
`IsSignedMinOf R 3 2 T' H₀`, the edge-level triple `(ℓ(0,1), ℓ(0,2), ℓ(1,2))` lies in the
8-element set `ResidualProfile3` (and in its 7-element subset excluding `(3,1,0)` when
`Order.IsSuccLimit H₀`). -/
theorem threePoint_reduced_to_8_profiles (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀)
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w')
    (hhas3 : ∃ i j : Fin 3, i < j ∧ R 3 (w' i) (w' j)) :
    ResidualProfile3
      (edgeLevel3 R (w' 0) (w' 1))
      (edgeLevel3 R (w' 0) (w' 2))
      (edgeLevel3 R (w' 1) (w' 2)) := by
  have hb := first_row3_pair_bounds hR hT ha₀ hr hmin
  have hnot12 : ¬ R 3 (w' 1) (w' 2) := no_3pt_row3_12 hR hT ha₀ hr hmin hT' hw'_mono hw'_real
  have hl12_lt : edgeLevel3 R (w' 1) (w' 2) < 3 := by
    have hle := edgeLevel3_le_three R (w' 1) (w' 2)
    have hne : edgeLevel3 R (w' 1) (w' 2) ≠ 3 := fun h => hnot12 ((edgeLevel3_eq_three_iff hR).1 h)
    omega
  obtain ⟨i, j, hij, hr3⟩ := hhas3
  have h3_01_or_02 : edgeLevel3 R (w' 0) (w' 1) = 3 ∨ edgeLevel3 R (w' 0) (w' 2) = 3 := by
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    · exact Or.inl ((edgeLevel3_eq_three_iff hR).2 hr3)
    · exact Or.inr ((edgeLevel3_eq_three_iff hR).2 hr3)
    · exact absurd hr3 hnot12
  have h01_le := edgeLevel3_le_three R (w' 0) (w' 1)
  have h02_le := edgeLevel3_le_three R (w' 0) (w' 2)
  rcases h3_01_or_02 with h01_3 | h02_3
  · have h12_le_02 : edgeLevel3 R (w' 1) (w' 2) ≤ edgeLevel3 R (w' 0) (w' 2) := by
      rcases Nat.eq_zero_or_pos (edgeLevel3 R (w' 1) (w' 2)) with h0 | hpos
      · omega
      · let r : Fin 3 := ⟨edgeLevel3 R (w' 1) (w' 2) - 1, by omega⟩
        have hr12 : R (r.val + 1) (w' 1) (w' 2) := (edgeLevel3_iff_rows hR r).2 (by simp [r]; omega)
        have hr01 : R (r.val + 1) (w' 0) (w' 1) :=
          Proofs.N61.presented_row_down hR r.isLt (by decide) (by omega)
            ((edgeLevel3_eq_three_iff hR).1 h01_3)
        have hr02 : R (r.val + 1) (w' 0) (w' 2) :=
          Proofs.N61.presented_row_trans hR r.isLt hr01 hr12
        have hge := (edgeLevel3_iff_rows hR r).1 hr02
        simp [r] at hge; omega
    interval_cases h02 : edgeLevel3 R (w' 0) (w' 2) <;>
      interval_cases h12 : edgeLevel3 R (w' 1) (w' 2)
    · exfalso
      obtain ⟨x, hx_mono, _, hx_top, hx01, hx02, hx12⟩ := witness_3_0_0 hR hT ha₀ hr hmin
      exact elim_3pt_by_witness hR hT' hw'_mono hw'_real hx_mono (hx_top.trans_lt hb.2.2.2.1)
        (by omega) (by omega) (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h01_3, rfl, rfl⟩))))
    · exact absurd (no_3pt_3_1_1 hR hmin hT' hw'_mono hw'_real h01_3 h02 h12) id
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h01_3, rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h01_3, rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h01_3, rfl, rfl⟩))))))
    · exact Or.inr (Or.inl ⟨h01_3, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h01_3, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h01_3, rfl, rfl⟩)))
  · have hr02 : R 3 (w' 0) (w' 2) := (edgeLevel3_eq_three_iff hR).1 h02_3
    have h01_ge1 : 1 ≤ edgeLevel3 R (w' 0) (w' 1) := by
      have h1 : R 1 (w' 0) (w' 1) := (rowOneLaws_N hR (by decide)).between
        (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr02)
        (hw'_mono (by decide : (0 : Fin 3) < 1)).le (hw'_mono (by decide : (1 : Fin 3) < 2)).le
      exact (edgeLevel3_iff_rows hR ⟨0, by decide⟩).1 h1
    interval_cases h01 : edgeLevel3 R (w' 0) (w' 1) <;>
      interval_cases h12 : edgeLevel3 R (w' 1) (w' 2)
    · exfalso
      obtain ⟨x, hx_mono, _, hx_top, hx01, hx02, hx12⟩ := witness_1_3_0 hR hT ha₀ hr hmin
      exact elim_3pt_by_witness hR hT' hw'_mono hw'_real hx_mono (hx_top.trans_lt hb.2.2.2.1)
        (by omega) (by omega) (by omega)
    · exfalso
      have h1_12 : R 1 (w' 1) (w' 2) := ((edgeLevel3_eq_one_iff hR).1 h12).1
      have h2_01 : R 2 (w' 0) (w' 1) :=
        R3FirstLaws.row_succ_respects (i := 1) hR one_pos (by decide) (by decide)
          (hw'_mono (by decide : (0 : Fin 3) < 1)).le
          (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr02) h1_12
      exact ((edgeLevel3_eq_one_iff hR).1 h01).2 h2_01
    · exfalso
      have h2_12 : R 2 (w' 1) (w' 2) := ((edgeLevel3_eq_two_iff hR).1 h12).1
      have h3_01 : R 3 (w' 0) (w' 1) :=
        R3FirstLaws.row_succ_respects (i := 2) hR (by decide) (by decide) (by decide)
          (hw'_mono (by decide : (0 : Fin 3) < 1)).le hr02 h2_12
      have := (edgeLevel3_eq_three_iff hR).2 h3_01; omega
    · exact Or.inl ⟨rfl, h02_3, rfl⟩
    · exfalso
      obtain ⟨x, hx_mono, _, hx_top, hx01, hx02, hx12⟩ := witness_2_3_1 hR hT ha₀ hr hmin
      exact elim_3pt_by_witness hR hT' hw'_mono hw'_real hx_mono (hx_top.trans_lt hb.2.2.2.1)
        (by omega) (by omega) (by omega)
    · exfalso
      have h2_12 : R 2 (w' 1) (w' 2) := ((edgeLevel3_eq_two_iff hR).1 h12).1
      have h3_01 : R 3 (w' 0) (w' 1) :=
        R3FirstLaws.row_succ_respects (i := 2) hR (by decide) (by decide) (by decide)
          (hw'_mono (by decide : (0 : Fin 3) < 1)).le hr02 h2_12
      have := (edgeLevel3_eq_three_iff hR).2 h3_01; omega
    · exact Or.inr (Or.inl ⟨rfl, h02_3, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h02_3, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h02_3, rfl⟩)))

end ThreePointElimination

/-! ### 4. Unconditional 4-Point Pure-Block Profile Elimination (15 → 8 Profiles) -/

section FourPointElimination

variable {R : Rows}

/-- Helper: boundary edges of a 4-point pure-block table starting at `w' 0 = prevWallSup R H₀`
all have `edgeLevel3 = 1`. -/
theorem fourPt_pureBlock_bdry_eq_one (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {w' : Fin 4 → O} (hw'_mono : StrictMono w')
    (hw'_row1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀) :
    ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1 := by
  have hlim : IsLimitOfHardWalls R (prevWallSup R H₀) :=
    leastNonPosWall_sup_isLimitOfHardWalls hR (by decide) hmin
  have hmin1 : Min1 (R 1) (prevWallSup R H₀) := by
    intro u hu hr1
    obtain ⟨W, huW, hWδ, hWW⟩ := hlim.2 u hu
    exact hWW u huW.le (prevWallSup R H₀) hWδ hr1
  intro j hj
  rw [edgeLevel3_eq_one_iff hR, hw'0]
  refine ⟨hw'_row1 j, min1_not_rows_ge_two_N hR (by decide) hmin1 le_rfl (by decide) ?_⟩
  rw [← hw'0]
  exact hw'_mono (show (0 : Fin 4) < j by change 0 < j.val; exact hj)

/-- Helper: if a 4-point pure-block table `(3, T', w')` has interior profile matching some
explicit 3-point witness `0 < x 0 < x 1 < x 2 ≤ T + 1`, then `lift_3pt_to_4pt_pureBlock`
yields a contradiction. -/
private theorem elim_4pt_by_3pt_witness (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀)
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hw'_row1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀)
    {x : Fin 3 → O} (hx_mono : StrictMono x) (hx_pos : 0 < x 0) (hx_top : x 2 ≤ T + 1)
    (h12 : edgeLevel3 R (x 0) (x 1) = edgeLevel3 R (w' 1) (w' 2))
    (h13 : edgeLevel3 R (x 0) (x 2) = edgeLevel3 R (w' 1) (w' 3))
    (h23 : edgeLevel3 R (x 1) (x 2) = edgeLevel3 R (w' 2) (w' 3)) : False := by
  have hbdry_w := fourPt_pureBlock_bdry_eq_one hR hmin hw'_mono hw'_row1 hw'0
  obtain ⟨hu_mono, hu3_lt, hbdry_u, hint_u⟩ :=
    lift_3pt_to_4pt_pureBlock hR hT ha₀ hr hmin hx_mono hx_pos hx_top
  set u : Fin 4 → O := fun i =>
    if hi : i.val = 0 then T * ω else T * ω + x ⟨i.val - 1, by omega⟩
  have hu_real : RealizesTbl R 3 3 T' u := by
    rw [← hw'_real]
    refine (realizesTbl_iff_edgeLevel3 hR hw'_mono hu_mono).2 fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    · change edgeLevel3 R (u 0) (u 1) = edgeLevel3 R (w' 0) (w' 1)
      rw [hbdry_u 1 (by decide), hbdry_w 1 (by decide)]
    · change edgeLevel3 R (u 0) (u 2) = edgeLevel3 R (w' 0) (w' 2)
      rw [hbdry_u 2 (by decide), hbdry_w 2 (by decide)]
    · change edgeLevel3 R (u 0) (u 3) = edgeLevel3 R (w' 0) (w' 3)
      rw [hbdry_u 3 (by decide), hbdry_w 3 (by decide)]
    · exact (hint_u 0 1 (by decide)).trans h12
    · exact (hint_u 0 2 (by decide)).trans h13
    · exact (hint_u 1 2 (by decide)).trans h23
  exact hu3_lt.not_ge (hT'.2 u hu_real)

/-- **Unconditional elimination of `(3, 1, 1)` in 4-point pure-block signed tables:**
root-rebases `u 0 ↦ root (R 1) (u 0)` and successor-truncates `u 3 ↦ u 2 + 1`. -/
theorem no_4pt_pureBlock_3_1_1 (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀)
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hw'_row1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀)
    (h12 : edgeLevel3 R (w' 1) (w' 2) = 3)
    (h13 : edgeLevel3 R (w' 1) (w' 3) = 1)
    (h23 : edgeLevel3 R (w' 2) (w' 3) = 1) : False := by
  have hbdry_w := fourPt_pureBlock_bdry_eq_one hR hmin hw'_mono hw'_row1 hw'0
  obtain ⟨⟨u, hu_sat, hu_lt⟩, _⟩ := leastNonPosWall_pureBlock_has_neg_edge hR hmin hT'
  have hpos_eq : ∀ (i j : Fin 4) (r : Fin 3),
      Walls3GlobalBoundBarrier.posPart T' i j r = true ↔ R (r.val + 1) (w' i) (w' j) := by
    intro i j r
    have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw'_real i) j)) r
    simp only [Walls3GlobalBoundBarrier.posPart]
    rw [← hEq]
    simp [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt]
  have hu1_03 : R 1 (u 0) (u 3) :=
    hu_sat.2 0 3 ⟨0, by decide⟩ ((hpos_eq 0 3 ⟨0, by decide⟩).2
      ((edgeLevel3_eq_one_iff hR).1 (hbdry_w 3 (by decide))).1)
  have hu3_12 : R 3 (u 1) (u 2) :=
    hu_sat.2 1 2 ⟨2, by decide⟩ ((hpos_eq 1 2 ⟨2, by decide⟩).2 ((edgeLevel3_eq_three_iff hR).1 h12))
  have hu1_23 : R 1 (u 2) (u 3) :=
    hu_sat.2 2 3 ⟨0, by decide⟩ ((hpos_eq 2 3 ⟨0, by decide⟩).2 ((edgeLevel3_eq_one_iff hR).1 h23).1)
  have hL := rowOneLaws_N hR (by decide : 1 ≤ 3)
  let r₀ : O := root (R 1) (u 0)
  have hr₀_mem : R 1 r₀ (u 0) := root_mem hL (u 0)
  have hr₀_min : Min1 (R 1) r₀ := root_min hL (u 0)
  have hr₀_le : r₀ ≤ u 0 := Proofs.N61.presented_row_le hR (by decide) hr₀_mem
  have hr₀_u3 : R 1 r₀ (u 3) := Proofs.N61.presented_row_trans hR (by decide) hr₀_mem hu1_03
  have hu21_le : u 2 + 1 ≤ u 3 := Order.succ_le_of_lt (hu_sat.1 (by decide : (2 : Fin 4) < 3))
  have hv1_23 : R 1 (u 2) (u 2 + 1) :=
    hL.between hu1_23 (Order.lt_succ (u 2)).le hu21_le
  have hv1_13 : R 1 (u 1) (u 2 + 1) :=
    Proofs.N61.presented_row_trans hR (by decide)
      (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hu3_12) hv1_23
  let v : Fin 4 → O := ![r₀, u 1, u 2, u 2 + 1]
  have hv_mono : StrictMono v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp [v]
    · exact hr₀_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 1))
    · exact hr₀_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 2))
    · exact hr₀_le.trans_lt ((hu_sat.1 (by decide : (0 : Fin 4) < 2)).trans (Order.lt_succ (u 2)))
    · exact hu_sat.1 (by decide : (1 : Fin 4) < 2)
    · exact (hu_sat.1 (by decide : (1 : Fin 4) < 2)).trans (Order.lt_succ (u 2))
    · exact Order.lt_succ (u 2)
  have hv_real : RealizesTbl R 3 3 T' v := by
    rw [← hw'_real]
    refine (realizesTbl_iff_edgeLevel3 hR hw'_mono hv_mono).2 fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> dsimp [v]
    · change edgeLevel3 R r₀ (u 1) = edgeLevel3 R (w' 0) (w' 1)
      rw [hbdry_w 1 (by decide), edgeLevel3_eq_one_iff hR]
      exact ⟨hL.between hr₀_u3 (hr₀_le.trans (hu_sat.1 (by decide : (0 : Fin 4) < 1)).le)
          (hu_sat.1 (by decide : (1 : Fin 4) < 3)).le,
        min1_not_rows_ge_two_N hR (by decide) hr₀_min le_rfl (by decide)
          (hr₀_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 1)))⟩
    · change edgeLevel3 R r₀ (u 2) = edgeLevel3 R (w' 0) (w' 2)
      rw [hbdry_w 2 (by decide), edgeLevel3_eq_one_iff hR]
      exact ⟨hL.between hr₀_u3 (hr₀_le.trans (hu_sat.1 (by decide : (0 : Fin 4) < 2)).le)
          (hu_sat.1 (by decide : (2 : Fin 4) < 3)).le,
        min1_not_rows_ge_two_N hR (by decide) hr₀_min le_rfl (by decide)
          (hr₀_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 2)))⟩
    · change edgeLevel3 R r₀ (u 2 + 1) = edgeLevel3 R (w' 0) (w' 3)
      rw [hbdry_w 3 (by decide), edgeLevel3_eq_one_iff hR]
      exact ⟨hL.between hr₀_u3
          (hr₀_le.trans ((hu_sat.1 (by decide : (0 : Fin 4) < 2)).le.trans (Order.lt_succ (u 2)).le))
          hu21_le,
        min1_not_rows_ge_two_N hR (by decide) hr₀_min le_rfl (by decide)
          (hr₀_le.trans_lt ((hu_sat.1 (by decide : (0 : Fin 4) < 2)).trans (Order.lt_succ (u 2))))⟩
    · change edgeLevel3 R (u 1) (u 2) = edgeLevel3 R (w' 1) (w' 2)
      rw [h12, edgeLevel3_eq_three_iff hR]; exact hu3_12
    · change edgeLevel3 R (u 1) (u 2 + 1) = edgeLevel3 R (w' 1) (w' 3)
      rw [h13, edgeLevel3_eq_one_iff hR]
      exact ⟨hv1_13, not_rows_ge_two_succ_right_N hR le_rfl (by decide)
        ((hu_sat.1 (by decide : (1 : Fin 4) < 2)).trans (Order.lt_succ (u 2)))⟩
    · rw [h23, edgeLevel3_eq_one_iff hR]
      exact ⟨hv1_23, not_rows_ge_two_succ_right_N hR le_rfl (by decide) (Order.lt_succ (u 2))⟩
  have hle : H₀ ≤ u 2 + 1 := by simpa [v] using hT'.2 v hv_real
  exact (hu21_le.trans_lt hu_lt).not_ge hle

/-- **Successor-endpoint obstruction for `(3, 1, 0)` in 4-point pure-block signed tables:**
forces `H₀ = y + 1` with `R 1 (w' 2) y` and `¬ R 1 (w' 2) (y + 1)` (hence impossible whenever
`Order.IsSuccLimit H₀`). -/
theorem fourPt_pureBlock_3_1_0_forces_succ_top (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀)
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w') (hw'_last : w' 3 = H₀)
    (hw'_row1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀)
    (_h12 : edgeLevel3 R (w' 1) (w' 2) = 3)
    (h13 : edgeLevel3 R (w' 1) (w' 3) = 1)
    (h23 : edgeLevel3 R (w' 2) (w' 3) = 0) :
    ∃ y : O, H₀ = y + 1 ∧ w' 2 ≤ y ∧ R 1 (w' 2) y ∧ ¬ R 1 (w' 2) (y + 1) := by
  have hbdry_w := fourPt_pureBlock_bdry_eq_one hR hmin hw'_mono hw'_row1 hw'0
  have h23_not : ¬ R 1 (w' 2) (w' 3) := (edgeLevel3_eq_zero_iff hR).1 h23
  have h13_1 : R 1 (w' 1) (w' 3) := ((edgeLevel3_eq_one_iff hR).1 h13).1
  have h03_1 : R 1 (w' 0) (w' 3) := ((edgeLevel3_eq_one_iff hR).1 (hbdry_w 3 (by decide))).1
  obtain ⟨y, hw2y, hy1_le, h1_wy, hnot_wy1⟩ :=
    exists_succ_first_not_rowOne hR (by decide) (hw'_mono (by decide : (2 : Fin 4) < 3)) h23_not
  have hL := rowOneLaws_N hR (by decide : 1 ≤ 3)
  have h0y1_1 : R 1 (w' 0) (y + 1) :=
    hL.between h03_1
      ((hw'_mono (by decide : (0 : Fin 4) < 2)).le.trans (hw2y.trans (Order.lt_succ y).le)) hy1_le
  have h0y1_not2 : ¬ R 2 (w' 0) (y + 1) :=
    not_rows_ge_two_succ_right_N hR le_rfl (by decide)
      ((hw'_mono (by decide : (0 : Fin 4) < 2)).trans_le (hw2y.trans (Order.lt_succ y).le))
  have h1y1_1 : R 1 (w' 1) (y + 1) :=
    hL.between h13_1
      ((hw'_mono (by decide : (1 : Fin 4) < 2)).le.trans (hw2y.trans (Order.lt_succ y).le)) hy1_le
  have h1y1_not2 : ¬ R 2 (w' 1) (y + 1) :=
    not_rows_ge_two_succ_right_N hR le_rfl (by decide)
      ((hw'_mono (by decide : (1 : Fin 4) < 2)).trans_le (hw2y.trans (Order.lt_succ y).le))
  let v : Fin 4 → O := ![w' 0, w' 1, w' 2, y + 1]
  have hv_mono : StrictMono v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp [v]
    · exact hw'_mono (by decide : (0 : Fin 4) < 1)
    · exact hw'_mono (by decide : (0 : Fin 4) < 2)
    · exact (hw'_mono (by decide : (0 : Fin 4) < 2)).trans_le (hw2y.trans (Order.lt_succ y).le)
    · exact hw'_mono (by decide : (1 : Fin 4) < 2)
    · exact (hw'_mono (by decide : (1 : Fin 4) < 2)).trans_le (hw2y.trans (Order.lt_succ y).le)
    · exact hw2y.trans_lt (Order.lt_succ y)
  have hv_real : RealizesTbl R 3 3 T' v := by
    rw [← hw'_real]
    refine (realizesTbl_iff_edgeLevel3 hR hw'_mono hv_mono).2 fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> dsimp [v]
    · change edgeLevel3 R (w' 0) (y + 1) = edgeLevel3 R (w' 0) (w' 3)
      rw [hbdry_w 3 (by decide)]; exact (edgeLevel3_eq_one_iff hR).2 ⟨h0y1_1, h0y1_not2⟩
    · change edgeLevel3 R (w' 1) (y + 1) = edgeLevel3 R (w' 1) (w' 3)
      rw [h13]; exact (edgeLevel3_eq_one_iff hR).2 ⟨h1y1_1, h1y1_not2⟩
    · rw [h23]; exact (edgeLevel3_eq_zero_iff hR).2 hnot_wy1
  have hH0_le : H₀ ≤ y + 1 := by simpa [v] using hT'.2 v hv_real
  have hEq : H₀ = y + 1 := le_antisymm hH0_le (hw'_last ▸ hy1_le)
  exact ⟨y, hEq, hw2y, h1_wy, hnot_wy1⟩

/-- **Unconditional elimination of ALL right-anchored `R 3` 4-point pure-block tables (`¬ R 3 (w' 2) (w' 3)`):**
eliminates `(0,0,3)`, `(1,1,3)`, and `(2,2,3)` via `T * ω`-block lifting. -/
theorem no_4pt_pureBlock_row3_23 (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀)
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hw'_row1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀) :
    ¬ R 3 (w' 2) (w' 3) := by
  intro hr23
  have hbdry_w := fourPt_pureBlock_bdry_eq_one hR hmin hw'_mono hw'_row1 hw'0
  have h23_3 : edgeLevel3 R (w' 2) (w' 3) = 3 := (edgeLevel3_eq_three_iff hR).2 hr23
  have h12_eq_13 : edgeLevel3 R (w' 1) (w' 2) = edgeLevel3 R (w' 1) (w' 3) := by
    have hiff : ∀ r : Fin 3, R (r.val + 1) (w' 1) (w' 2) ↔ R (r.val + 1) (w' 1) (w' 3) := by
      intro r
      constructor
      · intro h
        exact Proofs.N61.presented_row_trans hR r.isLt h
          (Proofs.N61.presented_row_down hR r.isLt (by decide) (by omega) hr23)
      · intro h
        fin_cases r
        · exact (rowOneLaws_N hR (by decide)).between h
            (hw'_mono (by decide : (1 : Fin 4) < 2)).le (hw'_mono (by decide : (2 : Fin 4) < 3)).le
        · exact R3FirstLaws.row_succ_respects (i := 1) hR one_pos (by decide) (by decide)
            (hw'_mono (by decide : (1 : Fin 4) < 2)).le h
            (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr23)
        · exact R3FirstLaws.row_succ_respects (i := 2) hR (by decide) (by decide) (by decide)
            (hw'_mono (by decide : (1 : Fin 4) < 2)).le h
            (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr23)
    unfold edgeLevel3
    simp only [hiff ⟨2, by decide⟩, hiff ⟨1, by decide⟩, hiff ⟨0, by decide⟩]
  have hnot3 : edgeLevel3 R (w' 1) (w' 2) ≠ 3 := by
    intro h3
    obtain ⟨⟨u, hu_sat, hu_lt⟩, _⟩ := leastNonPosWall_pureBlock_has_neg_edge hR hmin hT'
    have hpos_eq : ∀ (i j : Fin 4) (r : Fin 3),
        Walls3GlobalBoundBarrier.posPart T' i j r = true ↔ R (r.val + 1) (w' i) (w' j) := by
      intro i j r
      have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw'_real i) j)) r
      simp only [Walls3GlobalBoundBarrier.posPart]
      rw [← hEq]
      simp [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt]
    have hL := rowOneLaws_N hR (by decide : 1 ≤ 3)
    let r₀ : O := root (R 1) (u 0)
    have hr₀_mem : R 1 r₀ (u 0) := root_mem hL (u 0)
    have hr₀_min : Min1 (R 1) r₀ := root_min hL (u 0)
    have hr₀_le : r₀ ≤ u 0 := Proofs.N61.presented_row_le hR (by decide) hr₀_mem
    have hu1_03 : R 1 (u 0) (u 3) :=
      hu_sat.2 0 3 ⟨0, by decide⟩ ((hpos_eq 0 3 ⟨0, by decide⟩).2
        ((edgeLevel3_eq_one_iff hR).1 (hbdry_w 3 (by decide))).1)
    have hr₀_u3 : R 1 r₀ (u 3) := Proofs.N61.presented_row_trans hR (by decide) hr₀_mem hu1_03
    have hu3_12 : R 3 (u 1) (u 2) :=
      hu_sat.2 1 2 ⟨2, by decide⟩ ((hpos_eq 1 2 ⟨2, by decide⟩).2 ((edgeLevel3_eq_three_iff hR).1 h3))
    have hu3_23 : R 3 (u 2) (u 3) :=
      hu_sat.2 2 3 ⟨2, by decide⟩ ((hpos_eq 2 3 ⟨2, by decide⟩).2 hr23)
    have hu3_13 : R 3 (u 1) (u 3) :=
      Proofs.N61.presented_row_trans hR (by decide) hu3_12 hu3_23
    let v : Fin 4 → O := ![r₀, u 1, u 2, u 3]
    have hv_mono : StrictMono v := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> dsimp [v]
      · exact hr₀_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 1))
      · exact hr₀_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 2))
      · exact hr₀_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 3))
      · exact hu_sat.1 (by decide : (1 : Fin 4) < 2)
      · exact hu_sat.1 (by decide : (1 : Fin 4) < 3)
      · exact hu_sat.1 (by decide : (2 : Fin 4) < 3)
    have hv_real : RealizesTbl R 3 3 T' v := by
      rw [← hw'_real]
      refine (realizesTbl_iff_edgeLevel3 hR hw'_mono hv_mono).2 fun i j hij => ?_
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> dsimp [v]
      · change edgeLevel3 R r₀ (u 1) = edgeLevel3 R (w' 0) (w' 1)
        rw [hbdry_w 1 (by decide), edgeLevel3_eq_one_iff hR]
        exact ⟨hL.between hr₀_u3 (hr₀_le.trans (hu_sat.1 (by decide : (0 : Fin 4) < 1)).le)
            (hu_sat.1 (by decide : (1 : Fin 4) < 3)).le,
          min1_not_rows_ge_two_N hR (by decide) hr₀_min le_rfl (by decide)
            (hr₀_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 1)))⟩
      · change edgeLevel3 R r₀ (u 2) = edgeLevel3 R (w' 0) (w' 2)
        rw [hbdry_w 2 (by decide), edgeLevel3_eq_one_iff hR]
        exact ⟨hL.between hr₀_u3 (hr₀_le.trans (hu_sat.1 (by decide : (0 : Fin 4) < 2)).le)
            (hu_sat.1 (by decide : (2 : Fin 4) < 3)).le,
          min1_not_rows_ge_two_N hR (by decide) hr₀_min le_rfl (by decide)
            (hr₀_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 2)))⟩
      · change edgeLevel3 R r₀ (u 3) = edgeLevel3 R (w' 0) (w' 3)
        rw [hbdry_w 3 (by decide), edgeLevel3_eq_one_iff hR]
        exact ⟨hr₀_u3, min1_not_rows_ge_two_N hR (by decide) hr₀_min le_rfl (by decide)
            (hr₀_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 3)))⟩
      · change edgeLevel3 R (u 1) (u 2) = edgeLevel3 R (w' 1) (w' 2)
        rw [h3, edgeLevel3_eq_three_iff hR]; exact hu3_12
      · change edgeLevel3 R (u 1) (u 3) = edgeLevel3 R (w' 1) (w' 3)
        rw [← h12_eq_13, h3, edgeLevel3_eq_three_iff hR]; exact hu3_13
      · rw [h23_3, edgeLevel3_eq_three_iff hR]; exact hu3_23
    have hle : H₀ ≤ u 3 := by simpa [v] using hT'.2 v hv_real
    exact hu_lt.not_ge hle
  have hle := edgeLevel3_le_three R (w' 1) (w' 2)
  interval_cases h12 : edgeLevel3 R (w' 1) (w' 2)
  · obtain ⟨x, hx_mono, hx_pos, hx_top, hx01, hx02, hx12⟩ := witness_0_0_3 hR hT ha₀ hr hmin
    exact elim_4pt_by_3pt_witness hR hT ha₀ hr hmin hT' hw'_mono hw'_real hw'_row1 hw'0
      hx_mono hx_pos hx_top (by omega) (by omega) (by omega)
  · obtain ⟨x, hx_mono, hx_pos, hx_top, hx01, hx02, hx12⟩ := witness_1_1_3 hR hT ha₀ hr hmin
    exact elim_4pt_by_3pt_witness hR hT ha₀ hr hmin hT' hw'_mono hw'_real hw'_row1 hw'0
      hx_mono hx_pos hx_top (by omega) (by omega) (by omega)
  · obtain ⟨x, hx_mono, hx_pos, hx_top, hx01, hx02, hx12⟩ := witness_2_2_3 hR hT ha₀ hr hmin
    exact elim_4pt_by_3pt_witness hR hT ha₀ hr hmin hT' hw'_mono hw'_real hw'_row1 hw'0
      hx_mono hx_pos hx_top (by omega) (by omega) (by omega)
  · exact absurd rfl hnot3

/-- **Main 4-point pure-block residual theorem (`fourPoint_pureBlock_reduced_to_8_profiles`):**
Unconditionally, for any `IsLeastNonPosWall R 3 H₀` and any 4-point pure-block minimal signed
table `(3, T', w')` starting at `w' 0 = prevWallSup R H₀` with a strict `R 3`-edge, the interior
edge-level triple `(ℓ(1,2), ℓ(1,3), ℓ(2,3))` lies in the exact same 8-element set
`ResidualProfile3` (reducing the 15 surviving profiles to 8, and to 7 when `Order.IsSuccLimit H₀`). -/
theorem fourPoint_pureBlock_reduced_to_8_profiles (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀)
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hw'_row1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀)
    (hhas3 : ∃ i j : Fin 4, i < j ∧ R 3 (w' i) (w' j)) :
    ResidualProfile3
      (edgeLevel3 R (w' 1) (w' 2))
      (edgeLevel3 R (w' 1) (w' 3))
      (edgeLevel3 R (w' 2) (w' 3)) := by
  have hbdry_w := fourPt_pureBlock_bdry_eq_one hR hmin hw'_mono hw'_row1 hw'0
  have hnot23 : ¬ R 3 (w' 2) (w' 3) :=
    no_4pt_pureBlock_row3_23 hR hT ha₀ hr hmin hT' hw'_mono hw'_real hw'_row1 hw'0
  have hl23_lt : edgeLevel3 R (w' 2) (w' 3) < 3 := by
    have hle := edgeLevel3_le_three R (w' 2) (w' 3)
    have hne : edgeLevel3 R (w' 2) (w' 3) ≠ 3 := fun h => hnot23 ((edgeLevel3_eq_three_iff hR).1 h)
    omega
  obtain ⟨i, j, hij, hr3⟩ := hhas3
  have h3_12_or_13 : edgeLevel3 R (w' 1) (w' 2) = 3 ∨ edgeLevel3 R (w' 1) (w' 3) = 3 := by
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    · exfalso
      have h3 : edgeLevel3 R (w' 0) (w' 1) = 3 := (edgeLevel3_eq_three_iff hR).2 hr3
      rw [hbdry_w 1 (by decide)] at h3; omega
    · exfalso
      have h3 : edgeLevel3 R (w' 0) (w' 2) = 3 := (edgeLevel3_eq_three_iff hR).2 hr3
      rw [hbdry_w 2 (by decide)] at h3; omega
    · exfalso
      have h3 : edgeLevel3 R (w' 0) (w' 3) = 3 := (edgeLevel3_eq_three_iff hR).2 hr3
      rw [hbdry_w 3 (by decide)] at h3; omega
    · exact Or.inl ((edgeLevel3_eq_three_iff hR).2 hr3)
    · exact Or.inr ((edgeLevel3_eq_three_iff hR).2 hr3)
    · exact absurd hr3 hnot23
  have h12_le := edgeLevel3_le_three R (w' 1) (w' 2)
  have h13_le := edgeLevel3_le_three R (w' 1) (w' 3)
  rcases h3_12_or_13 with h12_3 | h13_3
  · have h23_le_13 : edgeLevel3 R (w' 2) (w' 3) ≤ edgeLevel3 R (w' 1) (w' 3) := by
      rcases Nat.eq_zero_or_pos (edgeLevel3 R (w' 2) (w' 3)) with h0 | hpos
      · omega
      · let r : Fin 3 := ⟨edgeLevel3 R (w' 2) (w' 3) - 1, by omega⟩
        have hr23 : R (r.val + 1) (w' 2) (w' 3) := (edgeLevel3_iff_rows hR r).2 (by simp [r]; omega)
        have hr12 : R (r.val + 1) (w' 1) (w' 2) :=
          Proofs.N61.presented_row_down hR r.isLt (by decide) (by omega)
            ((edgeLevel3_eq_three_iff hR).1 h12_3)
        have hr13 : R (r.val + 1) (w' 1) (w' 3) :=
          Proofs.N61.presented_row_trans hR r.isLt hr12 hr23
        have hge := (edgeLevel3_iff_rows hR r).1 hr13
        simp [r] at hge; omega
    interval_cases h13 : edgeLevel3 R (w' 1) (w' 3) <;>
      interval_cases h23 : edgeLevel3 R (w' 2) (w' 3)
    · exfalso
      obtain ⟨x, hx_mono, hx_pos, hx_top, hx01, hx02, hx12⟩ := witness_3_0_0 hR hT ha₀ hr hmin
      exact elim_4pt_by_3pt_witness hR hT ha₀ hr hmin hT' hw'_mono hw'_real hw'_row1 hw'0
        hx_mono hx_pos hx_top (by omega) (by omega) (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h12_3, rfl, rfl⟩))))
    · exact absurd (no_4pt_pureBlock_3_1_1 hR hmin hT' hw'_mono hw'_real hw'_row1 hw'0 h12_3 h13 h23) id
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h12_3, rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h12_3, rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h12_3, rfl, rfl⟩))))))
    · exact Or.inr (Or.inl ⟨h12_3, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h12_3, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h12_3, rfl, rfl⟩)))
  · have hr13 : R 3 (w' 1) (w' 3) := (edgeLevel3_eq_three_iff hR).1 h13_3
    have h12_ge1 : 1 ≤ edgeLevel3 R (w' 1) (w' 2) := by
      have h1 : R 1 (w' 1) (w' 2) := (rowOneLaws_N hR (by decide)).between
        (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr13)
        (hw'_mono (by decide : (1 : Fin 4) < 2)).le (hw'_mono (by decide : (2 : Fin 4) < 3)).le
      exact (edgeLevel3_iff_rows hR ⟨0, by decide⟩).1 h1
    interval_cases h12 : edgeLevel3 R (w' 1) (w' 2) <;>
      interval_cases h23 : edgeLevel3 R (w' 2) (w' 3)
    · exfalso
      obtain ⟨x, hx_mono, hx_pos, hx_top, hx01, hx02, hx12⟩ := witness_1_3_0 hR hT ha₀ hr hmin
      exact elim_4pt_by_3pt_witness hR hT ha₀ hr hmin hT' hw'_mono hw'_real hw'_row1 hw'0
        hx_mono hx_pos hx_top (by omega) (by omega) (by omega)
    · exfalso
      have h1_23 : R 1 (w' 2) (w' 3) := ((edgeLevel3_eq_one_iff hR).1 h23).1
      have h2_12 : R 2 (w' 1) (w' 2) :=
        R3FirstLaws.row_succ_respects (i := 1) hR one_pos (by decide) (by decide)
          (hw'_mono (by decide : (1 : Fin 4) < 2)).le
          (Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr13) h1_23
      exact ((edgeLevel3_eq_one_iff hR).1 h12).2 h2_12
    · exfalso
      have h2_23 : R 2 (w' 2) (w' 3) := ((edgeLevel3_eq_two_iff hR).1 h23).1
      have h3_12 : R 3 (w' 1) (w' 2) :=
        R3FirstLaws.row_succ_respects (i := 2) hR (by decide) (by decide) (by decide)
          (hw'_mono (by decide : (1 : Fin 4) < 2)).le hr13 h2_23
      have := (edgeLevel3_eq_three_iff hR).2 h3_12; omega
    · exact Or.inl ⟨rfl, h13_3, rfl⟩
    · exfalso
      obtain ⟨x, hx_mono, hx_pos, hx_top, hx01, hx02, hx12⟩ := witness_2_3_1 hR hT ha₀ hr hmin
      exact elim_4pt_by_3pt_witness hR hT ha₀ hr hmin hT' hw'_mono hw'_real hw'_row1 hw'0
        hx_mono hx_pos hx_top (by omega) (by omega) (by omega)
    · exfalso
      have h2_23 : R 2 (w' 2) (w' 3) := ((edgeLevel3_eq_two_iff hR).1 h23).1
      have h3_12 : R 3 (w' 1) (w' 2) :=
        R3FirstLaws.row_succ_respects (i := 2) hR (by decide) (by decide) (by decide)
          (hw'_mono (by decide : (1 : Fin 4) < 2)).le hr13 h2_23
      have := (edgeLevel3_eq_three_iff hR).2 h3_12; omega
    · exact Or.inr (Or.inl ⟨rfl, h13_3, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h13_3, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h13_3, rfl⟩)))

end FourPointElimination

/-! ### 5. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def c1 : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def c2 : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def cW : NONote := ⟨ONote.oadd c1.val 1 ONote.zero, by decide⟩
private def cW_1 : NONote := ⟨ONote.oadd c1.val 1 c1.val, by decide⟩
private def cW_2 : NONote := ⟨ONote.oadd c1.val 1 c2.val, by decide⟩
private def cW2 : NONote := ⟨ONote.oadd c2.val 1 ONote.zero, by decide⟩
private def cW2_2 : NONote := ⟨ONote.oadd c2.val 1 c2.val, by decide⟩
private def cW2_3 : NONote := ⟨ONote.oadd c2.val 1 (ONote.oadd ONote.zero 3 ONote.zero), by decide⟩
private def cWW : NONote := ⟨ONote.oadd cW.val 1 ONote.zero, by decide⟩
private def cWW_W1 : NONote := ⟨ONote.oadd cW.val 1 cW_1.val, by decide⟩
private def cWW_W2 : NONote := ⟨ONote.oadd cW.val 1 cW_2.val, by decide⟩

/-- `< ε₀` verification of `exists_succ_first_not_rowOne`: at `ω`, `ω²`, and `ω^ω`, the first
ordinal `z > α` with `¬ R₁(α, z)` is the successor `endpoint(α) + 1`. -/
theorem r1calc_first_not_rowOne_succ :
    endpoint cW.val = cW_1.val ∧
    intervalCheck cW cW_1 = true ∧
    intervalCheck cW cW_2 = false ∧
    endpoint cW2.val = cW2_2.val ∧
    intervalCheck cW2 cW2_2 = true ∧
    intervalCheck cW2 cW2_3 = false ∧
    endpoint cWW.val = cWW_W1.val ∧
    intervalCheck cWW cWW_W1 = true ∧
    intervalCheck cWW cWW_W2 = false := by decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3ProfileElimination

#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.edgeLevel3_iff_rows
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.not_rows_ge_two_succ_right_N
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.rowOne_limit_right
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.exists_succ_first_not_rowOne
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.first_row3_pair_bounds
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.lift_3pt_to_4pt_pureBlock
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.witness_0_0_3
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.witness_1_1_3
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.witness_2_2_3
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.witness_1_3_0
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.witness_2_3_1
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.witness_3_0_0
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.no_3pt_3_1_1
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.threePt_3_1_0_forces_succ_top
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.no_3pt_row3_12
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.threePoint_reduced_to_8_profiles
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.no_4pt_pureBlock_3_1_1
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.fourPt_pureBlock_3_1_0_forces_succ_top
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.no_4pt_pureBlock_row3_23
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.fourPoint_pureBlock_reduced_to_8_profiles
#print axioms LogicUnity.CrossRepo.Walls3ProfileElimination.r1calc_first_not_rowOne_succ
