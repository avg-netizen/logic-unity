-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3PureBlockReduction; 493 of 1187 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

/-! # Walls3PureBlockReduction

21 of the 50 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3PureBlockReduction:
`O`, `hardWall_zero`, `hardWall_one`, `shift_iff_N_all`, `leastNonPosWall_rowOne_from_sup_le`,
`leastNonPosWall_exists_pureBlock_table`, `leastNonPosWall_pureBlock_size_ge_three`.
-/

namespace LogicUnity.CrossRepo.Walls3PureBlockReduction

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode Walls3GlobalBoundBarrier

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root)

open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

open scoped Ordinal

abbrev O := Ordinal.{0}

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

end PureBlockReduction

end LogicUnity.CrossRepo.Walls3PureBlockReduction
