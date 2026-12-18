import LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
import LogicUnity.CrossRepo.RnCarlsonRecurrence
import R1Calculator.Correctness

/-!
# WALLS3: Hard-Wall Table Shift, Two-Point Exclusion, Pure-Block Suffix Reduction, and General Jump-Demand Barrier Lifting

Target: `ROADMAP.md` Queue target `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (all sorry-free, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Full signed-table hard-wall shift invariance (`shift_iff_N_all`, `realizesTbl_shift_hardWall`,
   `satPos_shift_hardWall`):**
   In any pure `presents (· ≤ level) false rows` (`level ≥ 1`), shifting by any hard wall `W`
   preserves `rows k` for all `1 ≤ k ≤ level` on all pairs `(a, b)` (including `0` and `b < a`),
   hence preserves `RealizesTbl` and `SatPos` identically.
2. **All 1-point and 2-point signed minima are positive (`signedMin_one_point_mem_posMinSet`,
   `signedMin_two_points_mem_posMinSet`):**
   Unconditionally for every `level ≥ 1`, every element of `SignedMinSet rows level` witnessed
   by a 1-point (`m = 0`) or 2-point (`m = 1`) signed table already lies in `PosMinSet rows level`
   (`= canonicalRange level`).
3. **Pure-block suffix reduction for any least counterexample (`leastNonPosWall_exists_pureBlock_table`,
   `leastNonPosWall_pureBlock_size_ge_three`, `leastNonPosWall_pureBlock_has_neg_edge`):**
   For any `IsLeastNonPosWall rows level H₀` with `δ := prevWallSup rows H₀`, stripping all
   points `< δ` from any minimal signed table `(m, T, w)` yields a minimal signed table
   `(m', T', w')` witnessing `IsSignedMinOf rows level m' T' H₀` whose points all lie in `[δ, H₀]`
   with `∀ i, rows 1 δ (w' i)`, size `m' + 1 ≥ 3` (`2 ≤ m'`), and at least one essential negative
   edge inside `[δ, H₀]` (with zero negative row-1 edges from `0` whenever `w' 0 = δ`).
4. **General positive jump-demand barrier lifting (`jumpPosDemand`, `jumpPosDemand_start_ge_mul_omega`,
   `jumpPosDemand_certifies_of_sat_le`, `posMinSet_le_next_wall_mul_omega`,
   `jumpPosDemand_certifies_of_shift`):**
   For any positive hard wall `B > 0` with `IsPosMinOf rows level m D B`, the `(m + 3)`-point
   positive demand `jumpPosDemand hl D` forces `B * ω ≤ w 0` on every satisfying tuple `w`.
   If `H_B` is the next hard wall above `B * ω` and `jumpPosDemand hl D` is satisfied with top
   `≤ H_B`, then `H_B` is its exact least top (`H_B ∈ PosMinSet rows level`) and every hard wall
   `≤ H_B * ω` lies in `PosMinSet rows level` (assuming all hard walls `≤ B * ω` do).
5. **Concrete `WALLS3` (`level = 3`) and `R₂` (`level = 2`) instantiations:**
   Instantiates at the first proper row-3 target `T` (4-point `walls3JumpDemand` forcing `T * ω ≤ w 0`,
   lifting the `WALLS3` barrier from `T * ω` to `H₁ * ω` whenever `walls3JumpDemand` is satisfied `≤ H₁`)
   and unconditionally discharges the local shift hypothesis at `level = 2` via `RnKappaRecursion.min1_shift_iff`.
6. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.Walls3PureBlockReduction

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open R3FirstReduct (RowTargetsAbove)
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Full Signed-Table Hard-Wall Shift Invariance -/

section HardWallShift

variable {rows : Rows} {level : ℕ}

private lemma rows_le_pres (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_pres (hR : presents (· ≤ level) false rows)
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma hardWall_not_rows_pres (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := fun h =>
  hH u hu y hy (Proofs.N61.presented_row_down hR hl hkl hk1 h)

theorem hardWall_zero (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    HardWall rows 0 :=
  signedMinSet_subset_hardWall hR hl (zero_mem_signedMinSet rows level)

theorem hardWall_one (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    HardWall rows 1 := by
  have h := signedMinSet_subset_hardWall hR hl
    (add_one_mem_signedMinSet (zero_mem_signedMinSet rows level))
  simpa using h

/-- For any hard wall `W`, shifting by `W` preserves `rows k` on *all* pairs `(a, b)`
(including `a = 0` and `b < a`). -/
theorem shift_iff_N_all (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {W : O} (hW : HardWall rows W) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) (a b : O) :
    rows k (W + a) (W + b) ↔ rows k a b := by
  rcases le_or_gt a b with hab | hba
  · exact shift_iff_N hR hl hW b a hab k hk1 hkl
  · refine iff_of_false ?_ ?_
    · intro h
      have hle := rows_le_pres hR hkl h
      exact hba.not_ge ((add_le_add_iff_left W).1 hle)
    · intro h
      exact hba.not_ge (rows_le_pres hR hkl h)

/-- Shifting a tuple by any hard wall `W` preserves its entire signed `level`-table `RealizesTbl`. -/
theorem realizesTbl_shift_hardWall (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {W : O} (hW : HardWall rows W) {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O} :
    RealizesTbl rows level m T (fun i => W + w i) ↔ RealizesTbl rows level m T w := by
  have hEq : tblN rows level (m + 1) (ext0 (fun i => W + w i)) =
      tblN rows level (m + 1) (ext0 w) := by
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (add_le_add_iff_left W)
    · funext r
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (shift_iff_N_all hR hl hW (by omega) r.isLt (w i) (w j))
  simp only [RealizesTbl, hEq]

/-- Shifting a tuple by any hard wall `W` preserves satisfaction of any positive demand `D`. -/
theorem satPos_shift_hardWall (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {W : O} (hW : HardWall rows W) {m : ℕ} {D : PosDemand level m} {w : Fin (m + 1) → O} :
    SatPos rows level m D (fun i => W + w i) ↔ SatPos rows level m D w := by
  constructor
  · rintro ⟨hmono, hpos⟩
    refine ⟨fun i j hij => (add_lt_add_iff_left W).1 (hmono hij), fun i j r hr => ?_⟩
    exact (shift_iff_N_all hR hl hW (by omega) r.isLt (w i) (w j)).1 (hpos i j r hr)
  · rintro ⟨hmono, hpos⟩
    refine ⟨fun i j hij => (add_lt_add_iff_left W).2 (hmono hij), fun i j r hr => ?_⟩
    exact (shift_iff_N_all hR hl hW (by omega) r.isLt (w i) (w j)).2 (hpos i j r hr)

end HardWallShift

/-! ### 2. Every 1-Point and 2-Point Signed Minimum Is Positive -/

section SmallSignedMinima

variable {rows : Rows} {level : ℕ}

/-- `0` lies in `PosMinSet rows level` (witnessed by the 1-point empty positive demand). -/
theorem zero_mem_posMinSet (rows : Rows) (level : ℕ) : (0 : O) ∈ PosMinSet rows level := by
  let D : PosDemand level 0 := fun _ _ _ => false
  refine ⟨0, D, ⟨fun _ => 0, ⟨fun i j hij => absurd hij (by omega), fun _ _ _ h => by cases h⟩, rfl⟩, ?_⟩
  intro w _
  exact zero_le

/-- `1` lies in `PosMinSet rows level` (witnessed by the 2-point empty positive demand). -/
theorem one_mem_posMinSet (rows : Rows) (level : ℕ) : (1 : O) ∈ PosMinSet rows level := by
  let D : PosDemand level 1 := fun _ _ _ => false
  let w0 : Fin 2 → O := fun i => (i.val : O)
  have hw0 : StrictMono w0 := fun i j hij => by
    change (i.val : O) < (j.val : O)
    exact_mod_cast hij
  refine ⟨1, D, ⟨w0, ⟨hw0, fun _ _ _ h => by cases h⟩, by simp [w0]⟩, ?_⟩
  intro w ⟨hw, _⟩
  have h01 : w ⟨0, by omega⟩ < w ⟨1, by omega⟩ := hw (show (⟨0, by omega⟩ : Fin 2) < ⟨1, by omega⟩ by decide)
  exact Order.one_le_iff_pos.2 ((zero_le (a := w ⟨0, by omega⟩)).trans_lt h01)

/-- Every 1-point signed minimum (`m = 0`) equals `0` and lies in `PosMinSet rows level`. -/
theorem signedMin_one_point_mem_posMinSet
    (hR : presents (· ≤ level) false rows)
    {T : TblN level 1} {H : O} (hT : IsSignedMinOf rows level 0 T H) :
    H = 0 ∧ H ∈ PosMinSet rows level := by
  obtain ⟨⟨w, _, hw_real, hw_last⟩, hmin⟩ := hT
  have h0_real : RealizesTbl rows level 0 T (fun _ => 0) := by
    rw [← hw_real]
    funext i j
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi; subst hj
    refine Prod.ext (by simp [tblN, ext0, RnFiniteDiagramCap.assign]) ?_
    funext r
    have h1 := rows_refl_pres hR (by omega) r.isLt 0
    have h2 := rows_refl_pres hR (by omega) r.isLt (w 0)
    simp [tblN, ext0, RnFiniteDiagramCap.assign, h1, h2]
  have hle : H ≤ 0 := hmin (fun _ => 0) h0_real
  have hEq : H = 0 := le_antisymm hle zero_le
  exact ⟨hEq, hEq ▸ zero_mem_posMinSet rows level⟩

/-- The canonical 2-point valid `r`-pattern requiring `x₀ ≤_k x₁` for all `k ≤ r`. -/
private def pairCode (r : ℕ) : ℕ :=
  encodeMatrix r 2 (fun _ i j => decide (i ≤ j))

private theorem pairCode_size (r : ℕ) : size (pairCode r) = 2 :=
  size_encodeMatrix _ _ _

private theorem pairCode_rel (r k : ℕ) (hk : k ≤ r) {i j : ℕ} (hi : i < 2) (hj : j < 2) :
    rel (pairCode r) k i j ↔ i ≤ j := by
  cases k with
  | zero =>
    simp [rel]
  | succ k =>
    unfold pairCode
    rw [rel_encodeMatrix _ _ _ (by omega) hk hi hj]
    simp

private theorem pairCode_pattern (r : ℕ) : pattern r (pairCode r) := by
  refine ⟨by rw [pairCode_size]; omega, ?_⟩
  intro k hk x hx y hy z hz
  rw [pairCode_size] at hx hy hz
  refine ⟨(pairCode_rel r (k + 1) (by omega) hx hx).2 le_rfl,
    fun h => (pairCode_rel r k (by omega) hx hy).2 ((pairCode_rel r (k + 1) (by omega) hx hy).1 h),
    fun hxy hyz => (pairCode_rel r (k + 1) (by omega) hx hz).2
      (((pairCode_rel r (k + 1) (by omega) hx hy).1 hxy).trans
        ((pairCode_rel r (k + 1) (by omega) hy hz).1 hyz)),
    fun hxy _ _ => (pairCode_rel r (k + 1) (by omega) hx hy).2
      ((pairCode_rel r k (by omega) hx hy).1 hxy)⟩

/-- Helper: characterize `tblN` agreement for two strictly increasing 2-point tuples. -/
private lemma realizesTbl_two_iff (hR : presents (· ≤ level) false rows)
    {w u : Fin 2 → O} (hw : StrictMono w) (hu : StrictMono u) :
    tblN rows level 2 (ext0 u) = tblN rows level 2 (ext0 w) ↔
      ∀ r : Fin level, rows (r.val + 1) (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) ↔
        rows (r.val + 1) (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) := by
  constructor
  · intro hEq r
    have h := congrFun (congrArg Prod.snd (congrFun (congrFun hEq ⟨0, by omega⟩) ⟨1, by omega⟩)) r
    simp only [tblN, ext0, RnFiniteDiagramCap.assign, decide_eq_decide] at h
    exact h
  · intro hiff
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu.le_iff_le.trans hw.le_iff_le.symm)
    · funext r
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      refine decide_eq_decide.2 ?_
      fin_cases i <;> fin_cases j
      · exact iff_of_true (rows_refl_pres hR (by omega) r.isLt _) (rows_refl_pres hR (by omega) r.isLt _)
      · exact hiff r
      · refine iff_of_false (fun h => ?_) (fun h => ?_)
        · exact (hu (show (⟨0, by omega⟩ : Fin 2) < ⟨1, by omega⟩ by decide)).not_ge
            (rows_le_pres hR r.isLt h)
        · exact (hw (show (⟨0, by omega⟩ : Fin 2) < ⟨1, by omega⟩ by decide)).not_ge
            (rows_le_pres hR r.isLt h)
      · exact iff_of_true (rows_refl_pres hR (by omega) r.isLt _) (rows_refl_pres hR (by omega) r.isLt _)

/-- **Two-point exclusion (`signedMin_two_points_mem_posMinSet`):**
Unconditionally for every `level ≥ 1` and every pure `presents (· ≤ level) false rows`,
every 2-point signed minimum (`m = 1`) already lies in `PosMinSet rows level` (= `canonicalRange level`). -/
theorem signedMin_two_points_mem_posMinSet
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {T : TblN level 2} {H : O} (hT : IsSignedMinOf rows level 1 T H) :
    H ∈ PosMinSet rows level := by
  obtain ⟨⟨w, hw_mono, hw_real, hw_last⟩, hmin⟩ := hT
  have h01_fin : (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ := by decide
  have hw01 : w ⟨0, by decide⟩ < w ⟨1, by decide⟩ := hw_mono h01_fin
  by_cases h1 : rows 1 (w ⟨0, by decide⟩) (w ⟨1, by decide⟩)
  · -- Find the greatest `r ∈ {1, ..., level}` such that `rows r (w 0) (w 1)`.
    let S : Set ℕ := { r : ℕ | r ≤ level ∧ 1 ≤ r ∧ rows r (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) }
    have hS_fin : S.Finite := (Set.finite_le_nat level).subset (fun r hr => hr.1)
    have hS_ne : S.Nonempty := ⟨1, hl, le_rfl, h1⟩
    let r : ℕ := sSup S
    have hr_mem : r ∈ S := Nat.sSup_mem hS_ne (Set.Finite.bddAbove hS_fin)
    have hr_le : r ≤ level := hr_mem.1
    have hr_ge : 1 ≤ r := hr_mem.2.1
    have hr_row : rows r (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) := hr_mem.2.2
    have hr_max : ∀ k, r < k → k ≤ level → ¬ rows k (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) := by
      intro k hkr hkl hkrow
      have hkS : k ∈ S := ⟨hkl, by omega, hkrow⟩
      exact hkr.not_ge (le_csSup (Set.Finite.bddAbove hS_fin) hkS)
    by_cases htop : r = level
    · -- No negative edges on `0 < 1`: `Walls3GlobalBoundBarrier.posPart T` has the exact same least top `H`.
      refine ⟨1, Walls3GlobalBoundBarrier.posPart T, ⟨w, ⟨hw_mono, fun i j q hq => ?_⟩, hw_last⟩, ?_⟩
      · have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw_real i) j)) q
        simp only [Walls3GlobalBoundBarrier.posPart] at hq
        rw [← hEq] at hq
        simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
          decide_eq_true_eq] at hq
        exact hq
      · intro u ⟨hu_mono, hu_pos⟩
        have hu_real : RealizesTbl rows level 1 T u := by
          rw [← hw_real]
          refine (realizesTbl_two_iff hR hw_mono hu_mono).2 fun q => ?_
          have hqw : rows (q.val + 1) (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) :=
            Proofs.N61.presented_row_down hR (show q.val + 1 ≤ level from q.isLt) hr_le
              (by omega) hr_row
          have hqT : Walls3GlobalBoundBarrier.posPart T ⟨0, by decide⟩ ⟨1, by decide⟩ q = true := by
            have hEq := congrFun (congrArg Prod.snd
              (congrFun (congrFun hw_real ⟨0, by decide⟩) ⟨1, by decide⟩)) q
            simp only [Walls3GlobalBoundBarrier.posPart]
            rw [← hEq]
            simp only [tblN, ext0, RnFiniteDiagramCap.assign, decide_eq_true_eq]
            exact hqw
          exact iff_of_true (hu_pos ⟨0, by decide⟩ ⟨1, by decide⟩ q hqT) hqw
        exact hmin u hu_real
    · -- `1 ≤ r < level`: `canonicalValue r (pairCode r)` realizes `T` and equals `H`.
      have hr_lt : r < level := lt_of_le_of_ne hr_le htop
      let c := pairCode r
      have hc : pattern r c := pairCode_pattern r
      have hc_size : size c = 2 := pairCode_size r
      have hspec := canonicalValue_spec hc
      have hlt_core : canonicalValue r c < coreBoundN r := canonicalValue_lt_coreBoundN hc
      obtain ⟨g, hg_cov, hg_top⟩ := hspec.1
      let u : Fin 2 → O := fun i => g ⟨i.val, by rw [hc_size]; exact i.isLt⟩
      have hu_mono : StrictMono u := fun i j hij =>
        hg_cov.1 (show (⟨i.val, _⟩ : Fin (size c)) < ⟨j.val, _⟩ from hij)
      have hu1_eq : u ⟨1, by decide⟩ = canonicalValue r c := by
        have hle1 : u ⟨1, by decide⟩ ≤ canonicalValue r c := hg_top.2 ⟨_, rfl⟩
        obtain ⟨⟨j, hj⟩, hj_eq⟩ := hg_top.1
        have hj2 : j < 2 := by rw [hc_size] at hj; exact hj
        have hle2 : canonicalValue r c ≤ u ⟨1, by decide⟩ := by
          rw [← hj_eq]
          exact hg_cov.1.monotone (show (⟨j, hj⟩ : Fin (size c)) ≤ ⟨1, by rw [hc_size]; omega⟩ by
            change j ≤ 1; omega)
        exact le_antisymm hle1 hle2
      have hA_r : ∀ k, 1 ≤ k → k ≤ r → (· ≤ level) k := fun k _ hkr => hkr.trans hr_le
      have hu_real : RealizesTbl rows level 1 T u := by
        rw [← hw_real]
        refine (realizesTbl_two_iff hR hw_mono hu_mono).2 fun q => ?_
        by_cases hqr : q.val + 1 ≤ r
        · have hcanon : canon (fun _ => True) false (q.val + 1) (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) :=
            hg_cov.2 (q.val + 1) hqr ⟨0, by rw [hc_size]; decide⟩ ⟨1, by rw [hc_size]; decide⟩
              ((pairCode_rel r (q.val + 1) hqr (by simp) (by simp)).2 (by simp))
          have hrow_u : rows (q.val + 1) (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) :=
            ((all_row_coreAgreement_N hR hr_ge hA_r (u ⟨1, by decide⟩)
              (hu1_eq.le.trans hlt_core.le) (q.val + 1) hqr (u ⟨0, by decide⟩)).2).2 hcanon
          have hrow_w : rows (q.val + 1) (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) :=
            Proofs.N61.presented_row_down hR (show q.val + 1 ≤ level from q.isLt) hr_le hqr hr_row
          exact iff_of_true hrow_u hrow_w
        · have hgt : r < q.val + 1 := by omega
          have hnot_u : ¬ rows (q.val + 1) (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) := by
            intro hru
            have hlt_u : u ⟨0, by decide⟩ < u ⟨1, by decide⟩ := hu_mono h01_fin
            have hcore := no_proper_higher_row_le_coreBoundN hR hr_ge hA_r (q.val + 1)
              (by omega) q.isLt (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) hlt_u hru
            exact hlt_core.not_gt (hu1_eq ▸ hcore)
          have hnot_w : ¬ rows (q.val + 1) (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) :=
            hr_max (q.val + 1) hgt q.isLt
          exact iff_of_false hnot_u hnot_w
      have hH_le : H ≤ canonicalValue r c := by
        have h := hmin u hu_real
        change H ≤ u ⟨1, by decide⟩ at h
        rwa [hu1_eq] at h
      -- Conversely, `w` covers `c` below `coreBoundN r`, so `canonicalValue r c ≤ H`.
      have hw1_lt : w ⟨1, by decide⟩ < coreBoundN r := (hw_last ▸ hH_le).trans_lt hlt_core
      let wf : Fin (size c) → O := fun k => w ⟨k.val, k.isLt.trans_eq hc_size⟩
      have hwf_cov : covers (canon (fun _ => True) false) r c wf := by
        refine ⟨fun i j hij => hw_mono (show (⟨i.val, _⟩ : Fin 2) < ⟨j.val, _⟩ from hij), ?_⟩
        intro k hk i j hij
        have hi2 : i.val < 2 := i.isLt.trans_eq hc_size
        have hj2 : j.val < 2 := j.isLt.trans_eq hc_size
        have hle_ij : i.val ≤ j.val := (pairCode_rel r k hk hi2 hj2).1 hij
        have hrow_w : rows k (wf i) (wf j) := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · rw [hR.1]
            exact hw_mono.monotone (show (⟨i.val, hi2⟩ : Fin 2) ≤ ⟨j.val, hj2⟩ from hle_ij)
          · rcases lt_or_eq_of_le hle_ij with hlt_ij | heq_ij
            · have hi0 : i.val = 0 := by omega
              have hj1 : j.val = 1 := by omega
              have hwi : wf i = w ⟨0, by decide⟩ := by simp [wf, hi0]
              have hwj : wf j = w ⟨1, by decide⟩ := by simp [wf, hj1]
              rw [hwi, hwj]
              exact Proofs.N61.presented_row_down hR (hk.trans hr_le) hr_le hk hr_row
            · have hEq : wf i = wf j := by simp [wf, heq_ij]
              rw [hEq]
              exact rows_refl_pres hR hkpos (hk.trans hr_le) _
        have hwfj_le : wf j ≤ coreBoundN r :=
          (hw_mono.monotone (show (⟨j.val, hj2⟩ : Fin 2) ≤ ⟨1, by decide⟩ by change j.val ≤ 1; omega)).trans
            hw1_lt.le
        exact ((all_row_coreAgreement_N hR hr_ge hA_r (wf j) hwfj_le k hk (wf i)).2).1 hrow_w
      have hwf_top : IsGreatest (Set.range wf) H := by
        refine ⟨⟨⟨1, by rw [hc_size]; decide⟩, hw_last⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        have hi2 : i.val < 2 := i.isLt.trans_eq hc_size
        exact hw_last ▸ hw_mono.monotone (show (⟨i.val, hi2⟩ : Fin 2) ≤ ⟨1, by decide⟩ by
          change i.val ≤ 1; omega)
      have hH_ge : canonicalValue r c ≤ H := hspec.2 ⟨wf, hwf_cov, hwf_top⟩
      have hH_eq : H = canonicalValue r c := le_antisymm hH_le hH_ge
      rw [posMinSet_eq_canonicalRange hl hR, hH_eq]
      exact canonicalRange_subset_of_le hr_ge hr_le ⟨c, hc, rfl⟩
  · -- `¬ rows 1 (w 0) (w 1)`: `(0, 1)` realizes `T`, so `H = 1 ∈ PosMinSet`.
    let u : Fin 2 → O := fun i => (i.val : O)
    have hu_mono : StrictMono u := fun i j hij => by
      change (i.val : O) < (j.val : O); exact_mod_cast hij
    have hu_real : RealizesTbl rows level 1 T u := by
      rw [← hw_real]
      refine (realizesTbl_two_iff hR hw_mono hu_mono).2 fun r => ?_
      refine iff_of_false ?_ ?_
      · exact hardWall_not_rows_pres hR hl (hardWall_zero hR hl) (by omega) r.isLt
          (by simp [u]) (by simp [u])
      · intro hrw
        exact h1 (Proofs.N61.presented_row_down hR hl r.isLt (by omega) hrw)
    have hH_le : H ≤ 1 := by simpa [u] using hmin u hu_real
    have hH_ge : 1 ≤ H := Order.one_le_iff_pos.2 ((zero_le (a := w ⟨0, by decide⟩)).trans_lt (hw_last ▸ hw01))
    have hH_eq : H = 1 := le_antisymm hH_le hH_ge
    exact hH_eq ▸ one_mem_posMinSet rows level

end SmallSignedMinima


/-! ### 3. Pure-Block Suffix Reduction for Any Least Counterexample -/

section PureBlockReduction

variable {rows : Rows} {level : ℕ}

/-- Every ordinal `y` in `[prevWallSup rows H₀, H₀]` receives a row-1 edge from
`prevWallSup rows H₀` (same cofinal-wall reflection proof as `leastNonPosWall_rowOne_from_sup`). -/
theorem leastNonPosWall_rowOne_from_sup_le
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ y : O} (hmin : IsLeastNonPosWall rows level H₀)
    (hδy : prevWallSup rows H₀ ≤ y) (hyH : y ≤ H₀) :
    rows 1 (prevWallSup rows H₀) y := by
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  have hcof : ∀ β < prevWallSup rows H₀,
      ∃ W ∈ SignedMinSet rows level, β < W ∧ W < prevWallSup rows H₀ := by
    intro β hβ
    obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
    exact ⟨W, hardWall_subset_signedMinSet hR hl hWW, hβW, hWδ⟩
  have hno : ∀ W ∈ SignedMinSet rows level, W < y → W < prevWallSup rows H₀ := by
    intro W hWS hWy
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hl hmin hge (hWy.trans_le hyH)
      (signedMinSet_subset_hardWall hR hl hWS)
  exact reflect_of_cofinal_signedMin hR hl hlim.1 hδy hcof hno

/-- Helper: if `δ` is additively principal (`Ordinal.IsPrincipal (· + ·) δ`), `W < δ`,
and `x < H₀` with `δ < H₀`, then `W + x < H₀`. -/
private theorem add_lt_of_principal_lt {δ W x H₀ : O}
    (hδ : Ordinal.IsPrincipal (· + ·) δ) (hW : W < δ) (hδH : δ < H₀) (hx : x < H₀) :
    W + x < H₀ := by
  rcases lt_or_ge x δ with hxδ | hδx
  · exact (hδ hW hxδ).trans hδH
  · have hWδ : W + δ = δ :=
      (Ordinal.isPrincipal_add_iff_add_left_eq_self.1 hδ) W hW
    calc W + x = W + (δ + (x - δ)) := by rw [Ordinal.add_sub_cancel_of_le hδx]
      _ = (W + δ) + (x - δ) := (add_assoc W δ (x - δ)).symm
      _ = δ + (x - δ) := by rw [hWδ]
      _ = x := Ordinal.add_sub_cancel_of_le hδx
      _ < H₀ := hx

/-- Helper: if `w` is strictly increasing and `u` has the exact same `tblN`, then `u` is
strictly increasing. -/
private lemma strictMono_of_tblN_eq {m : ℕ} {w u : Fin (m + 1) → O}
    (hw : StrictMono w) (heq : tblN rows level (m + 1) (ext0 u) = tblN rows level (m + 1) (ext0 w)) :
    StrictMono u := by
  intro i j hij
  have hle_eq := congrArg Prod.fst (congrFun (congrFun heq i) j)
  have hge_eq := congrArg Prod.fst (congrFun (congrFun heq j) i)
  simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
    decide_eq_decide] at hle_eq hge_eq
  have hle : u i ≤ u j := hle_eq.2 (hw hij).le
  have hnot : ¬ u j ≤ u i := fun h => (hw hij).not_ge (hge_eq.1 h)
  exact lt_of_le_not_ge hle hnot

/-- **Pure-block suffix reduction:**
For any least non-positive hard wall `H₀` with `δ := prevWallSup rows H₀`, stripping all
points `< δ` from any minimal signed table witnessing `H₀ ∈ SignedMinSet rows level`
produces a minimal signed table `(m', T')` witnessing `IsSignedMinOf rows level m' T' H₀`
whose realizing tuple `w'` lies entirely in `[δ, H₀]` with `rows 1 δ (w' i)` for every `i`. -/
theorem leastNonPosWall_exists_pureBlock_table
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    ∃ (m' : ℕ) (T' : TblN level (m' + 1)) (w' : Fin (m' + 1) → O),
      IsSignedMinOf rows level m' T' H₀ ∧
      StrictMono w' ∧
      RealizesTbl rows level m' T' w' ∧
      w' (Fin.last m') = H₀ ∧
      (∀ i : Fin (m' + 1), prevWallSup rows H₀ ≤ w' i) ∧
      (∀ i : Fin (m' + 1), rows 1 (prevWallSup rows H₀) (w' i)) := by
  classical
  set δ := prevWallSup rows H₀
  have hlim : IsLimitOfHardWalls rows δ := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  have hδ_prin : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hl hmin
  obtain ⟨m, T, hTmin⟩ := hardWall_subset_signedMinSet hR hl hmin.1
  obtain ⟨w, hw_mono, hw_real, hw_last⟩ := hTmin.1
  have hex : ∃ k : ℕ, ∃ hk : k < m + 1, δ ≤ w ⟨k, hk⟩ :=
    ⟨m, Nat.lt_succ_self m, hw_last ▸ hδ_lt.le⟩
  let p : ℕ := Nat.find hex
  obtain ⟨hp_lt, hp_ge⟩ := Nat.find_spec hex
  have hp_min : ∀ k < p, ∀ hk : k < m + 1, w ⟨k, hk⟩ < δ := by
    intro k hk hk'
    by_contra hge
    push Not at hge
    exact Nat.find_min hex hk ⟨hk', hge⟩
  let m' : ℕ := m - p
  have hpm' : p + m' = m := by omega
  let emb : Fin (m' + 1) → Fin (m + 1) := fun j => ⟨p + j.val, by omega⟩
  let w' : Fin (m' + 1) → O := fun j => w (emb j)
  let T' : TblN level (m' + 1) := tblN rows level (m' + 1) (ext0 w')
  have hw'_mono : StrictMono w' := fun i j hij =>
    hw_mono (show emb i < emb j by simp [emb]; exact hij)
  have hw'_real : RealizesTbl rows level m' T' w' := rfl
  have hw'_last : w' (Fin.last m') = H₀ := by
    have hemb : emb (Fin.last m') = Fin.last m := by
      ext; simp [emb, hpm']
    simp [w', hemb, hw_last]
  have hw'_ge : ∀ i : Fin (m' + 1), δ ≤ w' i := fun i =>
    hp_ge.trans (hw_mono.monotone (show (⟨p, hp_lt⟩ : Fin (m + 1)) ≤ emb i by
      change p ≤ p + i.val; omega))
  have hw'_le : ∀ i : Fin (m' + 1), w' i ≤ H₀ := fun i =>
    hw'_last ▸ hw'_mono.monotone (Fin.le_last i)
  have hw'_row1 : ∀ i : Fin (m' + 1), rows 1 δ (w' i) := fun i =>
    leastNonPosWall_rowOne_from_sup_le hR hl hmin (hw'_ge i) (hw'_le i)
  have hT'_min : IsSignedMinOf rows level m' T' H₀ := by
    refine ⟨⟨w', hw'_mono, hw'_real, hw'_last⟩, ?_⟩
    intro u hu_real
    have hu_mono : StrictMono u := strictMono_of_tblN_eq hw'_mono hu_real
    have hu_iff : ∀ (i j : Fin (m' + 1)) (r : Fin level),
        rows (r.val + 1) (u i) (u j) ↔ rows (r.val + 1) (w' i) (w' j) := by
      intro i j r
      have h := congrFun (congrArg Prod.snd (congrFun (congrFun hu_real i) j)) r
      simp only [T', tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
        decide_eq_decide] at h
      exact h
    by_cases hp0 : p = 0
    · -- `p = 0`: no prefix points were stripped; transport `u` directly to `T`.
      have hm'_eq : m' = m := by omega
      let u0 : Fin (m + 1) → O := fun i => u ⟨i.val, by omega⟩
      have hu0_mono : StrictMono u0 := fun i j hij =>
        hu_mono (show (⟨i.val, by omega⟩ : Fin (m' + 1)) < ⟨j.val, by omega⟩ from hij)
      have hu0_real : RealizesTbl rows level m T u0 := by
        rw [← hw_real]
        funext i j
        refine Prod.ext ?_ ?_
        · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
          exact decide_eq_decide.2 (hu0_mono.le_iff_le.trans hw_mono.le_iff_le.symm)
        · funext r
          simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
          refine decide_eq_decide.2 ?_
          have hi : emb ⟨i.val, by omega⟩ = i := by ext; simp [emb, hp0]
          have hj : emb ⟨j.val, by omega⟩ = j := by ext; simp [emb, hp0]
          simpa [u0, w', hi, hj] using hu_iff ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r
      have hle := hTmin.2 u0 hu0_real
      have hlast : u0 (Fin.last m) = u (Fin.last m') := by
        dsimp [u0]; congr 1; ext; simp [hm'_eq]
      rwa [hlast] at hle
    · -- `0 < p`: splice `w 0 .. w (p - 1)` below a hard wall `W < δ`
      -- with `(W + 1) + u 0 .. (W + 1) + u m'` (using hard wall `W + 1 < δ`).
      have ha_lt : w ⟨p - 1, by omega⟩ < δ := hp_min (p - 1) (by omega) (by omega)
      obtain ⟨W, haW, hWδ, hWW⟩ := hlim.2 (w ⟨p - 1, by omega⟩) ha_lt
      obtain ⟨W', hWW', hW'δ, _⟩ := hlim.2 W hWδ
      have hW1_lt : W + 1 < δ := (Order.succ_le_of_lt hWW').trans_lt hW'δ
      have hW1_wall : HardWall rows (W + 1) :=
        signedMinSet_subset_hardWall hR hl
          (add_one_mem_signedMinSet (hardWall_subset_signedMinSet hR hl hWW))
      let v : Fin (m + 1) → O := fun i =>
        if hi : i.val < p then w i else (W + 1) + u ⟨i.val - p, by omega⟩
      have hv_lt_W : ∀ i : Fin (m + 1), i.val < p → w i < W := fun i hi =>
        (hw_mono.monotone (show i ≤ ⟨p - 1, by omega⟩ by
          change i.val ≤ p - 1; omega)).trans_lt haW
      have hv_mono : StrictMono v := by
        intro i j hij
        by_cases hi : i.val < p <;> by_cases hj : j.val < p
        · simp only [v, hi, hj, ↓reduceDIte]
          exact hw_mono hij
        · simp only [v, hi, hj, ↓reduceDIte]
          calc w i < W := hv_lt_W i hi
            _ < W + 1 := Order.lt_succ W
            _ ≤ (W + 1) + u ⟨j.val - p, by omega⟩ := le_self_add
        · exfalso; have : i.val < j.val := hij; omega
        · simp only [v, hi, hj, ↓reduceDIte]
          exact (add_lt_add_iff_left (W + 1)).2
            (hu_mono (show (⟨i.val - p, by omega⟩ : Fin (m' + 1)) < ⟨j.val - p, by omega⟩ by
              change i.val - p < j.val - p; change i.val < j.val at hij; omega))
      have hv_real : RealizesTbl rows level m T v := by
        rw [← hw_real]
        funext i j
        refine Prod.ext ?_ ?_
        · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
          exact decide_eq_decide.2 (hv_mono.le_iff_le.trans hw_mono.le_iff_le.symm)
        · funext r
          simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
          refine decide_eq_decide.2 ?_
          by_cases hi : i.val < p <;> by_cases hj : j.val < p
          · simp only [v, hi, hj, ↓reduceDIte]
          · simp only [v, hi, hj, ↓reduceDIte]
            have hv_gt : W < (W + 1) + u ⟨j.val - p, by omega⟩ :=
              (Order.lt_succ W).trans_le le_self_add
            have hv_neg : ¬ rows (r.val + 1) (w i) ((W + 1) + u ⟨j.val - p, by omega⟩) :=
              hardWall_not_rows_pres hR hl hWW (by omega) r.isLt (hv_lt_W i hi).le hv_gt
            have hw_gt : W < w j :=
              hWδ.trans_le (hp_ge.trans (hw_mono.monotone (show (⟨p, hp_lt⟩ : Fin (m + 1)) ≤ j by
                change p ≤ j.val; omega)))
            have hw_neg : ¬ rows (r.val + 1) (w i) (w j) :=
              hardWall_not_rows_pres hR hl hWW (by omega) r.isLt (hv_lt_W i hi).le hw_gt
            exact iff_of_false hv_neg hw_neg
          · simp only [v, hi, hj, ↓reduceDIte]
            have hji : j < i := by change j.val < i.val; omega
            have hv_neg : ¬ rows (r.val + 1) ((W + 1) + u ⟨i.val - p, by omega⟩) (w j) := by
              intro hr
              have hle := rows_le_pres hR r.isLt hr
              exact not_lt_of_ge hle ((hv_lt_W j hj).trans ((Order.lt_succ W).trans_le le_self_add))
            have hw_neg : ¬ rows (r.val + 1) (w i) (w j) := by
              intro hr
              exact not_lt_of_ge (rows_le_pres hR r.isLt hr) (hw_mono hji)
            exact iff_of_false hv_neg hw_neg
          · simp only [v, hi, hj, ↓reduceDIte]
            rw [shift_iff_N_all hR hl hW1_wall (by omega) r.isLt]
            have hi' : emb ⟨i.val - p, by omega⟩ = i := by ext; simp [emb]; omega
            have hj' : emb ⟨j.val - p, by omega⟩ = j := by ext; simp [emb]; omega
            simpa [w', hi', hj'] using hu_iff ⟨i.val - p, by omega⟩ ⟨j.val - p, by omega⟩ r
      have hH₀_le_v : H₀ ≤ (W + 1) + u (Fin.last m') := by
        have hm_not : ¬ m < p := by omega
        have h := hTmin.2 v hv_real
        have hvlast : v (Fin.last m) = (W + 1) + u (Fin.last m') := by
          dsimp only [v]
          rw [dif_neg (by simpa using hm_not)]
          rfl
        rwa [hvlast] at h
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hH₀_le_v (add_lt_of_principal_lt hδ_prin hW1_lt hδ_lt hlt)
  exact ⟨m', T', w', hT'_min, hw'_mono, hw'_real, hw'_last, hw'_ge, hw'_row1⟩

/-- Any minimal signed table for a least non-positive hard wall has at least `3` points (`2 ≤ m'`). -/
theorem leastNonPosWall_pureBlock_size_ge_three
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m' : ℕ} {T' : TblN level (m' + 1)}
    (hT' : IsSignedMinOf rows level m' T' H₀) :
    2 ≤ m' := by
  by_contra hlt
  push Not at hlt
  have hpos : H₀ ∈ PosMinSet rows level := by
    interval_cases m'
    · exact (signedMin_one_point_mem_posMinSet hR hT').2
    · exact signedMin_two_points_mem_posMinSet hR hl hT'
  exact hmin.2.1 hpos

/-- For any minimal signed table `(m', T')` of a least non-positive hard wall `H₀`,
its positive projection `Walls3GlobalBoundBarrier.posPart T'` admits a strictly lower
satisfying tuple `u` (`u (Fin.last m') < H₀`), and every such `u` violates at least one
negative edge `(T' i j).2 r = false` with `i < j`. -/
theorem leastNonPosWall_pureBlock_has_neg_edge
    (hR : presents (· ≤ level) false rows)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m' : ℕ} {T' : TblN level (m' + 1)}
    (hT' : IsSignedMinOf rows level m' T' H₀) :
    (∃ u : Fin (m' + 1) → O,
      SatPos rows level m' (Walls3GlobalBoundBarrier.posPart T') u ∧
      u (Fin.last m') < H₀) ∧
    (∀ u : Fin (m' + 1) → O,
      SatPos rows level m' (Walls3GlobalBoundBarrier.posPart T') u →
      u (Fin.last m') < H₀ →
      ∃ (i j : Fin (m' + 1)) (r : Fin level),
        i < j ∧ (T' i j).2 r = false ∧ rows (r.val + 1) (u i) (u j)) := by
  let D' : PosDemand level m' := Walls3GlobalBoundBarrier.posPart T'
  obtain ⟨w, hw_mono, hw_real, hw_last⟩ := hT'.1
  have hw_sat : SatPos rows level m' D' w := by
    refine ⟨hw_mono, fun i j r hr => ?_⟩
    have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw_real i) j)) r
    simp only [D', Walls3GlobalBoundBarrier.posPart] at hr
    rw [← hEq] at hr
    simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
      decide_eq_true_eq] at hr
    exact hr
  constructor
  · by_contra hno
    push Not at hno
    have hD'_min : IsPosMinOf rows level m' D' H₀ :=
      ⟨⟨w, hw_sat, hw_last⟩, fun u hu => hno u hu⟩
    exact hmin.2.1 ⟨m', D', hD'_min⟩
  · intro u hu_sat hu_lt
    have hu_not_real : ¬ RealizesTbl rows level m' T' u := fun hreal =>
      not_lt_of_ge (hT'.2 u hreal) hu_lt
    have hex : ∃ (i j : Fin (m' + 1)) (r : Fin level),
        ¬ (rows (r.val + 1) (u i) (u j) ↔ (T' i j).2 r = true) := by
      by_contra hall
      push Not at hall
      apply hu_not_real
      rw [← hw_real]
      funext i j
      refine Prod.ext ?_ ?_
      · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
        exact decide_eq_decide.2 (hu_sat.1.le_iff_le.trans hw_mono.le_iff_le.symm)
      · funext r
        have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw_real i) j)) r
        simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte] at hEq ⊢
        rw [hEq]
        exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_eq]; exact hall i j r)
    obtain ⟨i, j, r, hne⟩ := hex
    have hfalse : (T' i j).2 r = false := by
      cases hTij : (T' i j).2 r with
      | false => rfl
      | true =>
        exfalso
        exact hne (iff_of_true (hu_sat.2 i j r hTij) hTij)
    have hrow : rows (r.val + 1) (u i) (u j) := by
      by_contra hnr
      exact hne (iff_of_false hnr (by simp [hfalse]))
    have hle : i ≤ j := hu_sat.1.le_iff_le.1 (rows_le_pres hR r.isLt hrow)
    have hne_ij : i ≠ j := by
      intro hij
      subst hij
      have hrefl : rows (r.val + 1) (w i) (w i) := rows_refl_pres hR (by omega) r.isLt (w i)
      have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw_real i) i)) r
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, ↓reduceDIte] at hEq
      have htrue : (T' i i).2 r = true := by rw [← hEq, decide_eq_true_eq]; exact hrefl
      simp [htrue] at hfalse
    exact ⟨i, j, r, lt_of_le_of_ne hle hne_ij, hfalse, hrow⟩

/-- If a pure-block minimal table `(m', T', w')` starts at `w' 0 = prevWallSup rows H₀`,
then it has zero negative row-1 edges leaving index `0`. -/
theorem leastNonPosWall_pureBlock_start_eq_sup_no_neg_row1
    (hl : 1 ≤ level)
    {H₀ : O}
    {m' : ℕ} {T' : TblN level (m' + 1)} {w' : Fin (m' + 1) → O}
    (hw'_real : RealizesTbl rows level m' T' w')
    (hw'_row1 : ∀ i : Fin (m' + 1), rows 1 (prevWallSup rows H₀) (w' i))
    (hw'0 : w' ⟨0, Nat.zero_lt_succ m'⟩ = prevWallSup rows H₀) :
    ∀ j : Fin (m' + 1), (T' ⟨0, Nat.zero_lt_succ m'⟩ j).2 ⟨0, hl⟩ = true := by
  intro j
  have hEq := congrFun (congrArg Prod.snd
    (congrFun (congrFun hw'_real ⟨0, Nat.zero_lt_succ m'⟩) j)) ⟨0, hl⟩
  simp only [tblN, ext0, RnFiniteDiagramCap.assign, j.isLt, ↓reduceDIte] at hEq
  rw [← hEq, decide_eq_true_eq]
  have h0 : w' 0 = prevWallSup rows H₀ := hw'0
  simpa [h0] using hw'_row1 j

end PureBlockReduction

/-! ### 4. General Positive Jump-Demand Barrier Lifting -/

section JumpDemandLifting

variable {rows : Rows} {level : ℕ}

private lemma mul_omega_eq_iSup_local {H : O} (hH0 : 0 < H) :
    H * ω = ⨆ n : ℕ, H * (n : O) := by
  have hN := Ordinal.isNormal_mul_right hH0
  rw [← Ordinal.iSup_natCast]
  exact hN.map_iSup ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩

/-- Given an `(m + 1)`-point positive demand `D` whose least top is `B`, the `(m + 3)`-point
positive jump demand `jumpPosDemand D` requires:
- a row-1 jump `rows 1 (w 0) (w (m + 2))` from the bottom point `0` to the top point `m + 2`, and
- a copy of `D` on the interior points `w 1 < ... < w (m + 1)`. -/
def jumpPosDemand {m : ℕ} (D : PosDemand level m) : PosDemand level (m + 2) :=
  fun i j r =>
    if r.val = 0 ∧ i.val = 0 ∧ j.val = m + 2 then true
    else if hi : 0 < i.val ∧ i.val < m + 2 then
      if hj : 0 < j.val ∧ j.val < m + 2 then
        D ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ r
      else false
    else false

/-- Every tuple satisfying `jumpPosDemand D` starts at or above `B * ω`, unconditionally
for every `level ≥ 1`. -/
theorem jumpPosDemand_start_ge_mul_omega
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {B : O} (hB0 : 0 < B) (hBW : HardWall rows B)
    {m : ℕ} {D : PosDemand level m} (hD : IsPosMinOf rows level m D B)
    {w : Fin (m + 3) → O} (hw : SatPos rows level (m + 2) (jumpPosDemand D) w) :
    B * ω ≤ w ⟨0, Nat.zero_lt_succ (m + 2)⟩ := by
  have hstep : ∀ n : ℕ, B * (n : O) ≤ w ⟨0, Nat.zero_lt_succ (m + 2)⟩ := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      by_contra hlt
      push Not at hlt
      have hBnW : HardWall rows (B * (n : O)) := hardWall_mul_nat hR hl hBW n
      have hBn1W : HardWall rows (B * ((n + 1 : ℕ) : O)) := hardWall_mul_nat hR hl hBW (n + 1)
      have hreq_top : jumpPosDemand D ⟨0, Nat.zero_lt_succ (m + 2)⟩ (Fin.last (m + 2)) ⟨0, hl⟩ = true := by
        simp [jumpPosDemand]
      have hrow1 : rows 1 (w ⟨0, Nat.zero_lt_succ (m + 2)⟩) (w (Fin.last (m + 2))) :=
        hw.2 ⟨0, Nat.zero_lt_succ (m + 2)⟩ (Fin.last (m + 2)) ⟨0, hl⟩ hreq_top
      have hw_top_le : w (Fin.last (m + 2)) ≤ B * ((n + 1 : ℕ) : O) := by
        by_contra hgt
        push Not at hgt
        exact hardWall_not_rows_pres hR hl hBn1W le_rfl hl hlt.le hgt hrow1
      let u : Fin (m + 1) → O := fun k => w ⟨k.val + 1, by omega⟩ - B * (n : O)
      have hu_add : ∀ k : Fin (m + 1), B * (n : O) + u k = w ⟨k.val + 1, by omega⟩ := fun k =>
        Ordinal.add_sub_cancel_of_le (ih.trans (hw.1 (show (⟨0, Nat.zero_lt_succ (m + 2)⟩ : Fin (m + 3)) <
          ⟨k.val + 1, by omega⟩ by change 0 < k.val + 1; omega)).le)
      have hu_mono : StrictMono u := by
        intro i j hij
        have hlt_add : B * (n : O) + u i < B * (n : O) + u j := by
          rw [hu_add i, hu_add j]
          exact hw.1 (show (⟨i.val + 1, by omega⟩ : Fin (m + 3)) < ⟨j.val + 1, by omega⟩ by
            change i.val + 1 < j.val + 1; exact Nat.add_lt_add_right hij 1)
        exact (add_lt_add_iff_left (B * (n : O))).1 hlt_add
      have hu_sat : SatPos rows level m D u := by
        refine ⟨hu_mono, fun i' j' r hDij => ?_⟩
        have hreq_mid : jumpPosDemand D ⟨i'.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩ r = true := by
          have hi1 : 0 < i'.val + 1 ∧ i'.val + 1 < m + 2 := by omega
          have hj1 : 0 < j'.val + 1 ∧ j'.val + 1 < m + 2 := by omega
          have hne : ¬ (r.val = 0 ∧ i'.val + 1 = 0 ∧ j'.val + 1 = m + 2) := by omega
          simp only [jumpPosDemand, hne, ↓reduceIte, hi1, hj1]
          simpa using hDij
        have hw_edge : rows (r.val + 1) (w ⟨i'.val + 1, by omega⟩) (w ⟨j'.val + 1, by omega⟩) :=
          hw.2 ⟨i'.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩ r hreq_mid
        rw [← hu_add i', ← hu_add j'] at hw_edge
        exact (shift_iff_N_all hR hl hBnW (by omega) r.isLt (u i') (u j')).1 hw_edge
      have hB_le : B ≤ u (Fin.last m) := hD.2 u hu_sat
      have hmul_eq : B * ((n + 1 : ℕ) : O) = B * (n : O) + B := by
        rw [Nat.cast_succ, mul_add, mul_one]
      have hlast_add : B * (n : O) + u (Fin.last m) = w ⟨m + 1, by omega⟩ := hu_add (Fin.last m)
      have hcontra : B * ((n + 1 : ℕ) : O) ≤ w ⟨m + 1, by omega⟩ := by
        rw [hmul_eq, ← hlast_add]
        exact (add_le_add_iff_left (B * (n : O))).2 hB_le
      have hlt_top : w ⟨m + 1, by omega⟩ < w (Fin.last (m + 2)) :=
        hw.1 (show (⟨m + 1, by omega⟩ : Fin (m + 3)) < Fin.last (m + 2) by
          change m + 1 < m + 2; omega)
      exact not_lt_of_ge hcontra (hlt_top.trans_le hw_top_le)
  rw [mul_omega_eq_iSup_local hB0]
  exact ciSup_le hstep

/-- For any positive hard wall `B`, `B * ω` is a limit of hard walls (`B * n`, `n : ℕ`). -/
theorem isLimitOfHardWalls_mul_omega
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {B : O} (hB0 : 0 < B) (hBW : HardWall rows B) :
    IsLimitOfHardWalls rows (B * ω) := by
  refine ⟨mul_pos hB0 Ordinal.omega0_pos, fun β hβ => ?_⟩
  rw [mul_omega_eq_iSup_local hB0] at hβ
  obtain ⟨n, hβn⟩ := Ordinal.lt_iSup_iff.1 hβ
  refine ⟨B * (n : O), hβn, ?_, hardWall_mul_nat hR hl hBW n⟩
  exact (Ordinal.isNormal_mul_right hB0).strictMono (Ordinal.natCast_lt_omega0 n)

/-- For any positive hard wall `B`, `B * ω` is row-1 minimal (`Min1`). -/
theorem min1_mul_omega
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {B : O} (hB0 : 0 < B) (hBW : HardWall rows B) :
    Min1 (rows 1) (B * ω) := by
  have hlim := isLimitOfHardWalls_mul_omega hR hl hB0 hBW
  intro u hu hrow
  obtain ⟨W, huW, hW_lt, hWW⟩ := hlim.2 u hu
  exact hardWall_not_rows_pres hR hl hWW le_rfl hl huW.le hW_lt hrow

/-- If `H_B` is the least hard wall strictly above `B * ω`, then `rows 1 (B * ω) H_B`. -/
theorem rowOne_mul_omega_next_wall
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {B H_B : O} (hB0 : 0 < B) (hBW : HardWall rows B)
    (hHB_gt : B * ω < H_B)
    (hHB_least : ∀ H, B * ω < H → HardWall rows H → H_B ≤ H) :
    rows 1 (B * ω) H_B := by
  have hlim := isLimitOfHardWalls_mul_omega hR hl hB0 hBW
  have hcof : ∀ β < B * ω, ∃ W ∈ SignedMinSet rows level, β < W ∧ W < B * ω := by
    intro β hβ
    obtain ⟨W, hβW, hW_lt, hWW⟩ := hlim.2 β hβ
    exact ⟨W, hardWall_subset_signedMinSet hR hl hWW, hβW, hW_lt⟩
  have hno : ∀ W ∈ SignedMinSet rows level, W < H_B → W < B * ω := by
    intro W hWS hWH
    by_contra hge
    push Not at hge
    have hWW : HardWall rows W := signedMinSet_subset_hardWall hR hl hWS
    rcases lt_or_eq_of_le hge with hgt | rfl
    · exact not_lt_of_ge (hHB_least W hgt hWW) hWH
    · exact not_hardWall_mul_omega hR hl hBW hB0 hWW
  exact reflect_of_cofinal_signedMin hR hl hlim.1 hHB_gt.le hcof hno

/-- **Shift-free certification criterion for `jumpPosDemand`:**
If `H_B` is the least hard wall above `B * ω` and `jumpPosDemand D` is satisfied by *any*
tuple `v` with top `≤ H_B`, then `H_B` is automatically its exact least top
(`IsPosMinOf rows level (m + 2) (jumpPosDemand D) H_B`, hence `H_B ∈ PosMinSet rows level`). -/
theorem jumpPosDemand_certifies_of_sat_le
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {B H_B : O} (hB0 : 0 < B) (hBW : HardWall rows B)
    {m : ℕ} {D : PosDemand level m} (hD : IsPosMinOf rows level m D B)
    (hHB_least : ∀ H, B * ω < H → HardWall rows H → H_B ≤ H)
    {v : Fin (m + 3) → O} (hv : SatPos rows level (m + 2) (jumpPosDemand D) v)
    (hv_le : v (Fin.last (m + 2)) ≤ H_B) :
    IsPosMinOf rows level (m + 2) (jumpPosDemand D) H_B ∧
      v (Fin.last (m + 2)) = H_B := by
  let S : Set O := { α | ∃ w : Fin (m + 3) → O,
    SatPos rows level (m + 2) (jumpPosDemand D) w ∧ w (Fin.last (m + 2)) = α }
  have hS_ne : S.Nonempty := ⟨v (Fin.last (m + 2)), v, hv, rfl⟩
  let H_min : O := sInf S
  have hHmin_mem : H_min ∈ S := csInf_mem hS_ne
  have hHmin_pos : IsPosMinOf rows level (m + 2) (jumpPosDemand D) H_min := by
    refine ⟨hHmin_mem, fun w hw => csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨w, hw, rfl⟩⟩
  have hHmin_wall : HardWall rows H_min :=
    signedMinSet_subset_hardWall hR hl
      (posMinSet_subset_signedMinSet rows level ⟨m + 2, jumpPosDemand D, hHmin_pos⟩)
  obtain ⟨w_min, hw_min, hw_min_last⟩ := hHmin_mem
  have hHmin_gt : B * ω < H_min := by
    calc B * ω ≤ w_min ⟨0, Nat.zero_lt_succ (m + 2)⟩ :=
          jumpPosDemand_start_ge_mul_omega hR hl hB0 hBW hD hw_min
      _ < w_min (Fin.last (m + 2)) :=
          hw_min.1 (show (⟨0, Nat.zero_lt_succ (m + 2)⟩ : Fin (m + 3)) < Fin.last (m + 2) by
            change 0 < m + 2; omega)
      _ = H_min := hw_min_last
  have hHB_le_Hmin : H_B ≤ H_min := hHB_least H_min hHmin_gt hHmin_wall
  have hHmin_le_v : H_min ≤ v (Fin.last (m + 2)) := hHmin_pos.2 v hv
  have hHmin_eq : H_min = H_B := le_antisymm (hHmin_le_v.trans hv_le) hHB_le_Hmin
  have hv_eq : v (Fin.last (m + 2)) = H_B :=
    le_antisymm hv_le (hHmin_eq ▸ hHmin_le_v)
  exact ⟨hHmin_eq ▸ hHmin_pos, hv_eq⟩

/-- **Barrier-lifting propagation (`B * ω` → `H_B * ω`):**
Once every hard wall `≤ B * ω` is in `PosMinSet rows level` and the next hard wall `H_B > B * ω`
is in `PosMinSet rows level`, every hard wall `H ≤ H_B * ω` is in `PosMinSet rows level`. -/
theorem posMinSet_le_next_wall_mul_omega
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {B H_B : O} (hHB_gt : B * ω < H_B)
    (hHB_least : ∀ H, B * ω < H → HardWall rows H → H_B ≤ H)
    (hHB_pos : H_B ∈ PosMinSet rows level)
    (hbelow : ∀ H ≤ B * ω, HardWall rows H → H ∈ PosMinSet rows level) :
    ∀ H ≤ H_B * ω, HardWall rows H → H ∈ PosMinSet rows level := by
  have hHB_wall : HardWall rows H_B :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level hHB_pos)
  have hHB0 : 0 < H_B := (zero_le : 0 ≤ B * ω).trans_lt hHB_gt
  have hle_HB : ∀ H ≤ H_B, HardWall rows H → H ∈ PosMinSet rows level := by
    intro H hH_le hHW
    rcases le_or_gt H (B * ω) with hle | hgt
    · exact hbelow H hle hHW
    · have hEq : H = H_B := le_antisymm hH_le (hHB_least H hgt hHW)
      exact hEq ▸ hHB_pos
  have hle_mul_nat : ∀ n : ℕ, ∀ H ≤ H_B * (n : O), HardWall rows H → H ∈ PosMinSet rows level := by
    intro n
    induction n with
    | zero =>
      intro H hH0 _
      have hEq : H = 0 := le_antisymm (by simpa using hH0) zero_le
      exact hEq ▸ zero_mem_posMinSet rows level
    | succ n ih =>
      intro H hH_le hHW
      rcases le_or_gt H (H_B * (n : O)) with hle | hgt
      · exact ih H hle hHW
      · have hmul_eq : H_B * ((n + 1 : ℕ) : O) = H_B * (n : O) + H_B := by
          rw [Nat.cast_succ, mul_add, mul_one]
        rw [hmul_eq] at hH_le
        let r : O := H - H_B * (n : O)
        have hHr : H_B * (n : O) + r = H := Ordinal.add_sub_cancel_of_le hgt.le
        have hr_le : r ≤ H_B := by
          have : H_B * (n : O) + r ≤ H_B * (n : O) + H_B := hHr.symm ▸ hH_le
          exact (add_le_add_iff_left (H_B * (n : O))).1 this
        have hHnW : HardWall rows (H_B * (n : O)) := hardWall_mul_nat hR hl hHB_wall n
        have hrW : HardWall rows r := (wall_add_iff_of_wall_N hR hl hHnW r).1 (hHr ▸ hHW)
        have hr_pos : r ∈ PosMinSet rows level := hle_HB r hr_le hrW
        have hHn_pos : H_B * (n : O) ∈ PosMinSet rows level := posMinSet_mul_nat hR hl hHB_pos n
        rw [← hHr]
        exact posMinSet_add_of_mem hR hl hHn_pos hr_pos
  intro H hH_le hHW
  have hH_lt : H < H_B * ω := lt_of_le_of_ne hH_le (fun hEq =>
    not_hardWall_mul_omega hR hl hHB_wall hHB0 (hEq ▸ hHW))
  rw [mul_omega_eq_iSup_local hHB0] at hH_lt
  obtain ⟨n, hHn⟩ := Ordinal.lt_iSup_iff.1 hH_lt
  exact hle_mul_nat n H hHn.le hHW

/-- **Shift-conditional witness theorem for `jumpPosDemand`:**
Assuming the local positive-offset shift isomorphism holds at `B * ω` (for `1 ≤ k ≤ level`)
and the gap condition `B * ω + (1 + B) < H_B` holds, the explicit tuple
`v := (B * ω, B * ω + (1 + w_B 0), ..., B * ω + (1 + w_B m), H_B)` satisfies `jumpPosDemand D`
with top `H_B`, certifying `IsPosMinOf rows level (m + 2) (jumpPosDemand D) H_B`
(hence `H_B ∈ PosMinSet rows level`). -/
theorem jumpPosDemand_certifies_of_shift
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {B H_B : O} (hB0 : 0 < B) (hBW : HardWall rows B)
    {m : ℕ} {D : PosDemand level m} (hD : IsPosMinOf rows level m D B)
    (hHB_gt : B * ω < H_B)
    (hHB_least : ∀ H, B * ω < H → HardWall rows H → H_B ≤ H)
    (hShift : ∀ a b : O, 0 < a → a ≤ b → ∀ k : ℕ, 1 ≤ k → k ≤ level →
      (rows k (B * ω + a) (B * ω + b) ↔ rows k a b))
    (hGap : B * ω + (1 + B) < H_B) :
    IsPosMinOf rows level (m + 2) (jumpPosDemand D) H_B := by
  obtain ⟨w_B, hwB_sat, hwB_last⟩ := hD.1
  have hrow1 : rows 1 (B * ω) H_B :=
    rowOne_mul_omega_next_wall hR hl hB0 hBW hHB_gt hHB_least
  let v : Fin (m + 3) → O := fun i =>
    if h0 : i.val = 0 then B * ω
    else if hm : i.val = m + 2 then H_B
    else B * ω + (1 + w_B ⟨i.val - 1, by omega⟩)
  have hv0 : ∀ (i : Fin (m + 3)), i.val = 0 → v i = B * ω := fun i h0 => by
    dsimp only [v]; rw [dif_pos h0]
  have hvtop : ∀ (i : Fin (m + 3)), i.val = m + 2 → v i = H_B := fun i hm => by
    have h0 : i.val ≠ 0 := by omega
    dsimp only [v]; rw [dif_neg h0, dif_pos hm]
  have hvmid : ∀ (i : Fin (m + 3)) (h0 : i.val ≠ 0) (hm : i.val ≠ m + 2),
      v i = B * ω + (1 + w_B ⟨i.val - 1, by omega⟩) := by
    intro i h0 hm
    dsimp only [v]; rw [dif_neg h0, dif_neg hm]
  have hv_mono : StrictMono v := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    by_cases hi0 : i.val = 0
    · rw [hv0 i hi0]
      by_cases hjm : j.val = m + 2
      · rw [hvtop j hjm]
        exact hHB_gt
      · have hj0 : j.val ≠ 0 := by omega
        rw [hvmid j hj0 hjm]
        exact lt_add_of_pos_right (B * ω) (lt_of_lt_of_le zero_lt_one le_self_add)
    · have him : i.val ≠ m + 2 := by omega
      rw [hvmid i hi0 him]
      by_cases hjm : j.val = m + 2
      · rw [hvtop j hjm]
        have hle_B : w_B ⟨i.val - 1, by omega⟩ ≤ B :=
          hwB_last ▸ hwB_sat.1.monotone (Fin.le_last ⟨i.val - 1, by omega⟩)
        exact ((add_le_add_iff_left (B * ω)).2 ((add_le_add_iff_left 1).2 hle_B)).trans_lt hGap
      · have hj0 : j.val ≠ 0 := by omega
        rw [hvmid j hj0 hjm]
        have hlt_w : w_B ⟨i.val - 1, by omega⟩ < w_B ⟨j.val - 1, by omega⟩ :=
          hwB_sat.1 (show (⟨i.val - 1, by omega⟩ : Fin (m + 1)) < ⟨j.val - 1, by omega⟩ by
            change i.val - 1 < j.val - 1; omega)
        exact (add_lt_add_iff_left (B * ω)).2 ((add_lt_add_iff_left 1).2 hlt_w)
  have hv_sat : SatPos rows level (m + 2) (jumpPosDemand D) v := by
    refine ⟨hv_mono, fun i j r hreq => ?_⟩
    by_cases htop : r.val = 0 ∧ i.val = 0 ∧ j.val = m + 2
    · rcases htop with ⟨hr0, hi0, hjm⟩
      rw [hv0 i hi0, hvtop j hjm, hr0]
      exact hrow1
    · simp only [jumpPosDemand, htop, ↓reduceIte] at hreq
      split_ifs at hreq with hi hj
      · have hi0 : i.val ≠ 0 := by omega
        have him : i.val ≠ m + 2 := by omega
        have hj0 : j.val ≠ 0 := by omega
        have hjm : j.val ≠ m + 2 := by omega
        rw [hvmid i hi0 him, hvmid j hj0 hjm]
        have hw_edge : rows (r.val + 1) (w_B ⟨i.val - 1, by omega⟩) (w_B ⟨j.val - 1, by omega⟩) :=
          hwB_sat.2 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ r hreq
        have hle_w : w_B ⟨i.val - 1, by omega⟩ ≤ w_B ⟨j.val - 1, by omega⟩ :=
          rows_le_pres hR r.isLt hw_edge
        have hpos : 0 < 1 + w_B ⟨i.val - 1, by omega⟩ := lt_of_lt_of_le zero_lt_one le_self_add
        have hle1 : 1 + w_B ⟨i.val - 1, by omega⟩ ≤ 1 + w_B ⟨j.val - 1, by omega⟩ :=
          (add_le_add_iff_left 1).2 hle_w
        rw [hShift (1 + w_B ⟨i.val - 1, by omega⟩) (1 + w_B ⟨j.val - 1, by omega⟩)
          hpos hle1 (r.val + 1) (by omega) r.isLt]
        exact (shift_iff_N_all hR hl (hardWall_one hR hl) (by omega) r.isLt
          (w_B ⟨i.val - 1, by omega⟩) (w_B ⟨j.val - 1, by omega⟩)).2 hw_edge
  exact (jumpPosDemand_certifies_of_sat_le hR hl hB0 hBW hD hHB_least hv_sat
    (hvtop (Fin.last (m + 2)) rfl).le).1

end JumpDemandLifting

/-! ### 5. Concrete Instantiations: Unconditional `level = 2` and `WALLS3` (`level = 3`) -/

section ConcreteInstantiations

/-- **Unconditional `level = 2` instantiation of `jumpPosDemand_certifies_of_shift`:**
At `level = 2`, the local positive-offset shift isomorphism at `B * ω` is already proved
globally by `RnCarlsonRecurrence.min1_shift_iff` (using `min1_mul_omega`), so only the
gap condition `B * ω + (1 + B) < H_B` is needed to certify `H_B ∈ PosMinSet rows 2`. -/
theorem jumpPosDemand_certifies_level2
    {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {B H_B : O} (hB0 : 0 < B) (hBW : HardWall rows B)
    {m : ℕ} {D : PosDemand 2 m} (hD : IsPosMinOf rows 2 m D B)
    (hHB_gt : B * ω < H_B)
    (hHB_least : ∀ H, B * ω < H → HardWall rows H → H_B ≤ H)
    (hGap : B * ω + (1 + B) < H_B) :
    IsPosMinOf rows 2 (m + 2) (jumpPosDemand D) H_B := by
  have hmin1 : Min1 (rows 1) (B * ω) := min1_mul_omega hR (by decide) hB0 hBW
  refine jumpPosDemand_certifies_of_shift hR (by decide) hB0 hBW hD hHB_gt hHB_least ?_ hGap
  intro a b ha hab k hk1 hk2
  have hsh := RnCarlsonRecurrence.min1_shift_iff hR hmin1 ha hab
  interval_cases k
  · exact hsh.1
  · exact hsh.2

/-- The 2-point positive demand at `level = 3` requiring a single proper row-3 edge `R 3 x₀ x₁`. -/
def walls3FirstRow3Demand : PosDemand 3 1 :=
  fun i j r => decide (r.val = 2 ∧ i.val = 0 ∧ j.val = 1)

/-- The first proper row-3 target `T` is the exact least top of `walls3FirstRow3Demand`. -/
theorem walls3FirstRow3Demand_isPosMin
    {R : Rows} {T a : O}
    (hT : RowTargetsAbove R 3 T)
    (ha : a < T) (hr : R 3 a T) :
    IsPosMinOf R 3 1 walls3FirstRow3Demand T := by
  let w : Fin 2 → O := fun i => if i.val = 0 then a else T
  have hw_mono : StrictMono w := by
    intro i j hij
    have hi0 : i.val = 0 := by omega
    have hj1 : j.val = 1 := by omega
    dsimp [w]
    rw [if_pos hi0, if_neg (by omega : j.val ≠ 0)]
    exact ha
  have hw_sat : SatPos R 3 1 walls3FirstRow3Demand w := by
    refine ⟨hw_mono, fun i j r hreq => ?_⟩
    simp only [walls3FirstRow3Demand, decide_eq_true_eq] at hreq
    rcases hreq with ⟨hr2, hi0, hj1⟩
    dsimp [w]
    rw [hr2, if_pos hi0, if_neg (by omega : j.val ≠ 0)]
    exact hr
  refine ⟨⟨w, hw_sat, by simp [w]⟩, ?_⟩
  intro u hu
  have hreq : walls3FirstRow3Demand ⟨0, by decide⟩ (Fin.last 1) ⟨2, by decide⟩ = true := by
    decide
  have hrow : R 3 (u ⟨0, by decide⟩) (u (Fin.last 1)) :=
    hu.2 ⟨0, by decide⟩ (Fin.last 1) ⟨2, by decide⟩ hreq
  have hu01 : u ⟨0, by decide⟩ < u (Fin.last 1) := hu.1 (by decide)
  exact hT (u ⟨0, by decide⟩) (u (Fin.last 1)) hu01 hrow

/-- The 4-point positive jump demand for `WALLS3` (`(x₀, x₁, x₂, x₃)` with `R 1 x₀ x₃`
and `R 3 x₁ x₂`). -/
def walls3JumpDemand : PosDemand 3 3 :=
  jumpPosDemand walls3FirstRow3Demand

/-- Every 4-tuple satisfying `walls3JumpDemand` starts at or above `T * ω`. -/
theorem walls3JumpDemand_start_ge_mul_omega
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T)
    (ha : a < T) (hr : R 3 a T)
    {w : Fin 4 → O} (hw : SatPos R 3 3 walls3JumpDemand w) :
    T * ω ≤ w ⟨0, by decide⟩ := by
  have hT0 : 0 < T := (zero_le : 0 ≤ a).trans_lt ha
  have hD : IsPosMinOf R 3 1 walls3FirstRow3Demand T := walls3FirstRow3Demand_isPosMin hT ha hr
  have hTW : HardWall R T :=
    signedMinSet_subset_hardWall hR (by decide) (posMinSet_subset_signedMinSet R 3 ⟨1, _, hD⟩)
  exact jumpPosDemand_start_ge_mul_omega hR (by decide) hT0 hTW hD hw

/-- **Shift-free `WALLS3` barrier lift (`T * ω` → `H_T * ω`):**
If `H_T` is the next hard wall above `T * ω` and `walls3JumpDemand` is satisfied with top
`≤ H_T`, then `H_T` is its exact least top (`H_T ∈ PosMinSet R 3`) and every hard wall
`H ≤ H_T * ω` belongs to `PosMinSet R 3` (lifting the `T * ω` barrier of `walls3_le_mul_omega`). -/
theorem walls3_lift_past_mul_omega_of_sat_le
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a H_T : O} (hT : RowTargetsAbove R 3 T)
    (ha : a < T) (hr : R 3 a T)
    (hHT_gt : T * ω < H_T)
    (hHT_least : ∀ H, T * ω < H → HardWall R H → H_T ≤ H)
    {v : Fin 4 → O} (hv : SatPos R 3 3 walls3JumpDemand v)
    (hv_le : v (Fin.last 3) ≤ H_T) :
    IsPosMinOf R 3 3 walls3JumpDemand H_T ∧
      (∀ H ≤ H_T * ω, HardWall R H → H ∈ PosMinSet R 3) := by
  have hT0 : 0 < T := (zero_le : 0 ≤ a).trans_lt ha
  have hD : IsPosMinOf R 3 1 walls3FirstRow3Demand T := walls3FirstRow3Demand_isPosMin hT ha hr
  have hTW : HardWall R T :=
    signedMinSet_subset_hardWall hR (by decide) (posMinSet_subset_signedMinSet R 3 ⟨1, _, hD⟩)
  have hcert := (jumpPosDemand_certifies_of_sat_le hR (by decide) hT0 hTW hD hHT_least hv hv_le).1
  have hprop := posMinSet_le_next_wall_mul_omega hR (by decide) hHT_gt hHT_least
    ⟨3, walls3JumpDemand, hcert⟩ (fun H hH hHW => walls3_le_mul_omega hR hT ha hr hH hHW)
  exact ⟨hcert, hprop⟩

/-- **Shift-conditional `WALLS3` barrier lift (`T * ω` → `H_T * ω`):**
Under the local positive-offset shift isomorphism at `T * ω` (for rows `1, 2, 3`) and the
gap condition `T * ω + (1 + T) < H_T`, `walls3JumpDemand` certifies `H_T ∈ PosMinSet R 3`
and lifts the positive-definability barrier to `H_T * ω`. -/
theorem walls3_lift_past_mul_omega_of_shift
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a H_T : O} (hT : RowTargetsAbove R 3 T)
    (ha : a < T) (hr : R 3 a T)
    (hHT_gt : T * ω < H_T)
    (hHT_least : ∀ H, T * ω < H → HardWall R H → H_T ≤ H)
    (hShift : ∀ x y : O, 0 < x → x ≤ y → ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      (R k (T * ω + x) (T * ω + y) ↔ R k x y))
    (hGap : T * ω + (1 + T) < H_T) :
    IsPosMinOf R 3 3 walls3JumpDemand H_T ∧
      (∀ H ≤ H_T * ω, HardWall R H → H ∈ PosMinSet R 3) := by
  have hT0 : 0 < T := (zero_le : 0 ≤ a).trans_lt ha
  have hD : IsPosMinOf R 3 1 walls3FirstRow3Demand T := walls3FirstRow3Demand_isPosMin hT ha hr
  have hTW : HardWall R T :=
    signedMinSet_subset_hardWall hR (by decide) (posMinSet_subset_signedMinSet R 3 ⟨1, _, hD⟩)
  have hcert :=
    jumpPosDemand_certifies_of_shift hR (by decide) hT0 hTW hD hHT_gt hHT_least hShift hGap
  have hprop := posMinSet_le_next_wall_mul_omega hR (by decide) hHT_gt hHT_least
    ⟨3, walls3JumpDemand, hcert⟩ (fun H hH hHW => walls3_le_mul_omega hR hT ha hr hH hHW)
  exact ⟨hcert, hprop⟩

end ConcreteInstantiations

/-! ### 6. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nOmega2 : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmega2Plus1 : NONote := ⟨ONote.oadd nTwo.val 1 nOne.val, by decide⟩
private def nOmega2Plus2 : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩

/-- In `R₁` (`≤₁`), `ω²` is a limit of hard walls `(ω + 1) · n` and is itself not a hard wall;
its `R₁`-endpoint is `ω² + 2` (the next hard wall above `ω²`), `ω² ≤₁ ω² + 2` holds
(`intervalCheck`), while `ω² + 1 ≤₁ ω² + 2` fails and `ω² + 2` is a hard wall
(`endpoint (ω² + 2) = ω² + 2`). -/
theorem r1calc_omega2_endpoint : endpoint nOmega2.val = nOmega2Plus2.val := by decide
theorem r1calc_omega2_interval : intervalCheck nOmega2 nOmega2Plus2 = true := by decide
theorem r1calc_omega2Plus1_interval : intervalCheck nOmega2Plus1 nOmega2Plus2 = false := by decide
theorem r1calc_omega2Plus2_wall : endpoint nOmega2Plus2.val = nOmega2Plus2.val := by decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3PureBlockReduction

#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.shift_iff_N_all
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.realizesTbl_shift_hardWall
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.satPos_shift_hardWall
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.signedMin_one_point_mem_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.signedMin_two_points_mem_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.leastNonPosWall_exists_pureBlock_table
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.leastNonPosWall_pureBlock_size_ge_three
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.leastNonPosWall_pureBlock_has_neg_edge
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.leastNonPosWall_pureBlock_start_eq_sup_no_neg_row1
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.jumpPosDemand_start_ge_mul_omega
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.jumpPosDemand_certifies_of_sat_le
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.posMinSet_le_next_wall_mul_omega
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.jumpPosDemand_certifies_of_shift
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.jumpPosDemand_certifies_level2
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.walls3JumpDemand_start_ge_mul_omega
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.walls3_lift_past_mul_omega_of_sat_le
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.walls3_lift_past_mul_omega_of_shift
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.r1calc_omega2_endpoint
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.r1calc_omega2_interval
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.r1calc_omega2Plus1_interval
#print axioms LogicUnity.CrossRepo.Walls3PureBlockReduction.r1calc_omega2Plus2_wall
