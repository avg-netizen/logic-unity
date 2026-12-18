import LogicUnity.CrossRepo.Walls3PureBlockReduction
import LogicUnity.CrossRepo.Walls3Min1ShiftBarrier
import R1Calculator.Correctness

/-!
# WALLS3: Arbitrary-Size Minimum-Cardinality Signed-Table Connectedness, Bottom `R_1`-Domination, Pure-`R_1` Suffix Stripping, and Exact `w 0 = δ ↔ H₀ - δ < δ` Dichotomy

Target: `ROADMAP.md` Queue 2 — `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (all sorry-free, zero `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only; compiles directly against repo HEAD):

1. **General `R_1`-cut suffix stripping (`leastNonPosWall_cut_suffix_signedMin`):**
   In any pure `presents (· ≤ level) false rows` (`1 ≤ level`), at any
   `IsLeastNonPosWall rows level H₀` and any `IsSignedMinOf rows level m T H₀` witnessed by `w`,
   if `0 < p ≤ m` is an `R_1`-cut (`∀ i < p, ∀ j ≥ p, ¬ rows 1 (w i) (w j)`), then the suffix
   `(m - p, T_suf, w_suf)` on `p..m` already witnesses `IsSignedMinOf rows level (m - p) T_suf H₀`.
   This strictly generalizes `Walls3PureBlockReduction.leastNonPosWall_exists_pureBlock_table`
   (which only stripped points strictly below `prevWallSup rows H₀`) to arbitrary `R_1`-cuts
   inside `[prevWallSup rows H₀, H₀]`.
2. **Minimum-cardinality anatomy & global bottom `R_1`-domination (`IsMinCardSignedMinOf`,
   `minCardSignedMin_pureBlock`, `minCardSignedMin_no_rowOne_cut`,
   `minCardSignedMin_rowOne_from_bottom`, `minCardSignedMin_bottom_isSuccLimit`):**
   Every minimum-cardinality signed table `(m, T, w)` witnessing `IsLeastNonPosWall rows level H₀`
   (`1 ≤ level`) satisfies:
   - `2 ≤ m` (size ≥ 3),
   - `∀ i, prevWallSup rows H₀ ≤ w i ∧ rows 1 (prevWallSup rows H₀) (w i)` and
     `∀ i, root (rows 1) (w i) = prevWallSup rows H₀`,
   - no `R_1`-cut (`∀ p > 0, ∃ i < p, rows 1 (w i) (w p)`),
   - global bottom `R_1`-domination (`∀ i, rows 1 (w 0) (w i)`),
   - `Order.IsSuccLimit (w 0)` and `∀ i > 0, ¬ Min1 (rows 1) (w i)`.
3. **Unconditional pure-`R_1` bottom stripping (`strip_pureRowOne_bottom_of_rowOne_top_and_rowTwo`):**
   For any `2 ≤ level` and *any* `IsSignedMinOf rows level (m + 1) T H` (not restricted to
   `IsLeastNonPosWall`), if `w 0` has pure `R_1`-boundary (`∀ j > 0, rows 1 (w 0) (w j) ∧
   ¬ rows 2 (w 0) (w j)`), `rows 1 (w 1) (w (m + 1))`, and `∃ j > 1, rows 2 (w 1) (w j)`,
   then stripping `w 0` preserves `IsSignedMinOf`.
4. **Exact `w 0 = δ ↔ H₀ - δ < δ` dichotomy (`minCardSignedMin_bottom_eq_sup_iff`,
   `minCardSignedMin_caseA_strict_bottom_and_rowTwo`, `minCardSignedMin_caseB_anatomy`):**
   For any `2 ≤ level`, any `IsLeastNonPosWall rows level H₀` with `δ := prevWallSup rows H₀`
   and `r := H₀ - δ`, and any `IsMinCardSignedMinOf rows level m T H₀` witnessed by `w`:
   - `w 0 = δ ↔ r < δ`, equivalently `δ < w 0 ↔ δ + H₀ = H₀`.
   - In Case A (`δ + H₀ = H₀`): `δ < w 0` strictly AND `∃ j > 0, rows 2 (w 0) (w j)` (so `w 0`
     is never `Min1`).
   - In Case B (`r < δ`, so `H₀ = δ + r` with `r ∈ PosMinSet`): `w 0 = δ`, `w 0` has pure
     `R_1`-boundary, `rows 1 (w 1) H₀ → ∀ j > 1, ¬ rows 2 (w 1) (w j)`, and the `(m - 1)`-table
     suffix `T_suf` on `1..m` has least top `H_suf` with `H_suf ≤ r ≤ 1 + H_suf` — with exact
     equality `H_suf = r` (so `IsSignedMinOf rows level (m - 1) T_suf r`) whenever `ω ≤ r` or
     `∃ j > 1, rows 1 (w 1) (w j)`.
5. **`R1Calculator` `< ε₀` verification (`by decide`)** illustrating both remainder regimes
   (`r < ω` at `ω²` vs `ω ≤ r` at `ω^ω`).
-/

namespace LogicUnity.CrossRepo.Walls3MinCardAnatomy

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking (not_rowTwo_of_min1)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3PureBlockReduction
open LogicUnity.CrossRepo.Walls3Min1ShiftBarrier
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Pure-`R_n` & `Min1` Shift Helpers -/

section Helpers

variable {rows : Rows} {level : ℕ}

private lemma rows_le_p (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_p (hR : presents (· ≤ level) false rows)
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma rows_trans_p (hR : presents (· ≤ level) false rows)
    {k : ℕ} (hkl : k ≤ level) {a b c : O} (h1 : rows k a b) (h2 : rows k b c) : rows k a c :=
  Proofs.N61.presented_row_trans hR hkl h1 h2

private lemma rows_down_p (hR : presents (· ≤ level) false rows)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ level) {a b : O} (h : rows j a b) : rows i a b :=
  Proofs.N61.presented_row_down hR (hij.trans hj) hj hij h

private lemma rows_between1_p (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (hac : rows 1 a c) : rows 1 a b :=
  Proofs.N61.rowOne_between hR hl hab hbc hac

private lemma hardWall_not_rows_p (hR : presents (· ≤ level) false rows) (_hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := fun h =>
  hH u hu y hy (rows_down_p hR hk1 hkl h)

/-- Full-pair version of `min1_shift_iff_N` for all positive `a, b > 0` (including `b < a`). -/
theorem min1_shift_iff_N_all (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ : O} (hκ : Min1 (rows 1) κ) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    {a b : O} (ha : 0 < a) (_hb : 0 < b) :
    rows k (κ + a) (κ + b) ↔ rows k a b := by
  rcases le_or_gt a b with hab | hba
  · exact min1_shift_iff_N hR hl hκ b a ha hab k hk1 hkl
  · refine iff_of_false ?_ ?_
    · intro h
      have hle := rows_le_p hR hkl h
      exact hba.not_ge ((add_le_add_iff_left κ).1 hle)
    · intro h
      exact hba.not_ge (rows_le_p hR hkl h)

/-- If `w` is strictly increasing and `u` has the same `tblN`, then `u` is strictly increasing. -/
theorem strictMono_of_realizesTbl_eq {m : ℕ} {w u : Fin (m + 1) → O}
    (hw : StrictMono w)
    (heq : tblN rows level (m + 1) (ext0 u) = tblN rows level (m + 1) (ext0 w)) :
    StrictMono u := by
  intro i j hij
  have hle_eq := congrArg Prod.fst (congrFun (congrFun heq i) j)
  have hge_eq := congrArg Prod.fst (congrFun (congrFun heq j) i)
  simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
    decide_eq_decide] at hle_eq hge_eq
  have hle : u i ≤ u j := hle_eq.2 (hw hij).le
  have hnot : ¬ u j ≤ u i := fun h => (hw hij).not_ge (hge_eq.1 h)
  exact lt_of_le_not_ge hle hnot

/-- Characterization of `tblN` agreement for two strictly increasing tuples. -/
theorem tblN_eq_iff_of_strictMono {m : ℕ} {w u : Fin (m + 1) → O}
    (hw : StrictMono w) (hu : StrictMono u) :
    tblN rows level (m + 1) (ext0 u) = tblN rows level (m + 1) (ext0 w) ↔
      ∀ (i j : Fin (m + 1)) (r : Fin level),
        rows (r.val + 1) (u i) (u j) ↔ rows (r.val + 1) (w i) (w j) := by
  constructor
  · intro heq i j r
    have h := congrFun (congrArg Prod.snd (congrFun (congrFun heq i) j)) r
    simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
      decide_eq_decide] at h
    exact h
  · intro hiff
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu.le_iff_le.trans hw.le_iff_le.symm)
    · funext r
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hiff i j r)

private lemma add_lt_of_principal_lt {δ W x H₀ : O}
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

/-- Every realizable signed table `(m, T)` has a least top ordinal `H`, which lies in
`SignedMinSet rows level` and is bounded above by the top of any witness. -/
theorem exists_signedMinOf_of_realizable {m : ℕ} {T : TblN level (m + 1)}
    {w : Fin (m + 1) → O} (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w) :
    ∃ H : O, H ≤ w (Fin.last m) ∧ IsSignedMinOf rows level m T H := by
  let S : Set O := { x : O | ∃ u : Fin (m + 1) → O,
    StrictMono u ∧ RealizesTbl rows level m T u ∧ u (Fin.last m) = x }
  have hSne : S.Nonempty := ⟨w (Fin.last m), w, hw_mono, hw_real, rfl⟩
  let H : O := WellFounded.min wellFounded_lt S hSne
  have hHmem : H ∈ S := WellFounded.min_mem wellFounded_lt S hSne
  have hHle : H ≤ w (Fin.last m) :=
    not_lt.1 (WellFounded.not_lt_min wellFounded_lt S (⟨w, hw_mono, hw_real, rfl⟩ : w (Fin.last m) ∈ S))
  refine ⟨H, hHle, hHmem, ?_⟩
  intro u hu_real
  have hu_mono : StrictMono u := strictMono_of_realizesTbl_eq hw_mono (hu_real.trans hw_real.symm)
  exact not_lt.1 (WellFounded.not_lt_min wellFounded_lt S ⟨u, hu_mono, hu_real, rfl⟩)

end Helpers

/-! ### 2. General `R_1`-Cut Suffix Stripping at `IsLeastNonPosWall` -/

section CutStripping

variable {rows : Rows} {level : ℕ}

/-- **General `R_1`-cut suffix stripping (`leastNonPosWall_cut_suffix_signedMin`):**
In any pure `presents (· ≤ level) false rows` (`1 ≤ level`), at any
`IsLeastNonPosWall rows level H₀` and any signed minimal table `(m, T, w)` witnessing `H₀`,
if `0 < p ≤ m` is an `R_1`-cut (`∀ i < p, ∀ j ≥ p, ¬ rows 1 (w i) (w j)`), then the
`(m - p + 1)`-point suffix `T_suf` on `p..m` already witnesses
`IsSignedMinOf rows level (m - p) T_suf H₀`. -/
theorem leastNonPosWall_cut_suffix_signedMin
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hT : IsSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀)
    {p : ℕ} (hp_pos : 0 < p) (hp_le : p ≤ m)
    (hcut : ∀ (i j : Fin (m + 1)), i.val < p → p ≤ j.val → ¬ rows 1 (w i) (w j)) :
    let m' : ℕ := m - p
    let w_suf : Fin (m' + 1) → O := fun j => w ⟨p + j.val, by omega⟩
    let T_suf : TblN level (m' + 1) := tblN rows level (m' + 1) (ext0 w_suf)
    IsSignedMinOf rows level m' T_suf H₀ := by
  set δ := prevWallSup rows H₀
  have hlim : IsLimitOfHardWalls rows δ := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  have hδ_prin : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hl hmin
  -- Prefix table on `0 .. p - 1`
  let m_pre : ℕ := p - 1
  let w_pre : Fin (m_pre + 1) → O := fun i => w ⟨i.val, by omega⟩
  let T_pre : TblN level (m_pre + 1) := tblN rows level (m_pre + 1) (ext0 w_pre)
  have hw_pre_mono : StrictMono w_pre := fun i j hij =>
    hw_mono (show (⟨i.val, by omega⟩ : Fin (m + 1)) < ⟨j.val, by omega⟩ from hij)
  -- Least top `H_pre` of `T_pre` is a hard wall strictly below `H₀`, hence `< δ`.
  obtain ⟨H_pre, hH_pre_le, hH_pre_min⟩ :=
    exists_signedMinOf_of_realizable (rows := rows) (level := level) hw_pre_mono rfl
  have hH_pre_lt_H₀ : H_pre < H₀ := by
    refine hH_pre_le.trans_lt ?_
    rw [← hw_last]
    exact hw_mono (show (⟨m_pre, by omega⟩ : Fin (m + 1)) < Fin.last m by
      change p - 1 < m; omega)
  have hH_pre_wall : HardWall rows H_pre :=
    signedMinSet_subset_hardWall hR hl ⟨m_pre, T_pre, hH_pre_min⟩
  have hH_pre_lt_δ : H_pre < δ := by
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hl hmin hge hH_pre_lt_H₀ hH_pre_wall
  obtain ⟨u_pre, hu_pre_mono, hu_pre_real, hu_pre_last⟩ := hH_pre_min.1
  -- Pick hard walls `W` and `W + 1` in `(H_pre, δ)`.
  obtain ⟨W, hH_pre_W, hW_δ, hWW⟩ := hlim.2 H_pre hH_pre_lt_δ
  obtain ⟨W', hW_W', hW'_δ, _⟩ := hlim.2 W hW_δ
  have hW1_lt_δ : W + 1 < δ := (Order.succ_le_of_lt hW_W').trans_lt hW'_δ
  have hW1_wall : HardWall rows (W + 1) :=
    signedMinSet_subset_hardWall hR hl
      (add_one_mem_signedMinSet (hardWall_subset_signedMinSet hR hl hWW))
  have hu_pre_lt_W : ∀ i : Fin (m_pre + 1), u_pre i < W := fun i =>
    (hu_pre_last ▸ hu_pre_mono.monotone (Fin.le_last i)).trans_lt hH_pre_W
  -- Suffix table on `p .. m`
  dsimp only
  set m' : ℕ := m - p
  set w_suf : Fin (m' + 1) → O := fun j => w ⟨p + j.val, by omega⟩
  set T_suf : TblN level (m' + 1) := tblN rows level (m' + 1) (ext0 w_suf)
  have hw_suf_mono : StrictMono w_suf := fun i j hij =>
    hw_mono (show (⟨p + i.val, by omega⟩ : Fin (m + 1)) < ⟨p + j.val, by omega⟩ by
      change p + i.val < p + j.val; exact Nat.add_lt_add_left hij p)
  have hw_suf_last : w_suf (Fin.last m') = H₀ := by
    convert hw_last using 2
    ext; simp [m']; omega
  refine ⟨⟨w_suf, hw_suf_mono, rfl, hw_suf_last⟩, ?_⟩
  intro u_suf hu_suf_real
  have hu_suf_mono : StrictMono u_suf := strictMono_of_realizesTbl_eq hw_suf_mono hu_suf_real
  have hu_pre_iff := (tblN_eq_iff_of_strictMono hw_pre_mono hu_pre_mono).1 hu_pre_real
  have hu_suf_iff := (tblN_eq_iff_of_strictMono hw_suf_mono hu_suf_mono).1 hu_suf_real
  -- Splice `u_pre` below `W` with `(W + 1) + u_suf` above `W + 1`.
  let v : Fin (m + 1) → O := fun i =>
    if hi : i.val < p then u_pre ⟨i.val, by omega⟩
    else (W + 1) + u_suf ⟨i.val - p, by omega⟩
  have hv_mono : StrictMono v := by
    intro i j hij
    by_cases hi : i.val < p <;> by_cases hj : j.val < p
    · simp only [v, hi, hj, ↓reduceDIte]
      exact hu_pre_mono (show (⟨i.val, by omega⟩ : Fin (m_pre + 1)) < ⟨j.val, by omega⟩ from hij)
    · simp only [v, hi, hj, ↓reduceDIte]
      calc u_pre ⟨i.val, by omega⟩ < W := hu_pre_lt_W _
        _ < W + 1 := Order.lt_succ W
        _ ≤ (W + 1) + u_suf ⟨j.val - p, by omega⟩ := le_self_add
    · exfalso; have : i.val < j.val := hij; omega
    · simp only [v, hi, hj, ↓reduceDIte]
      exact (add_lt_add_iff_left (W + 1)).2
        (hu_suf_mono (show (⟨i.val - p, by omega⟩ : Fin (m' + 1)) < ⟨j.val - p, by omega⟩ by
          change i.val - p < j.val - p; change i.val < j.val at hij; omega))
  have hv_real : RealizesTbl rows level m T v := by
    rw [← hw_real]
    refine (tblN_eq_iff_of_strictMono hw_mono hv_mono).2 fun i j r => ?_
    by_cases hi : i.val < p <;> by_cases hj : j.val < p
    · simp only [v, hi, hj, ↓reduceDIte]
      exact hu_pre_iff ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r
    · simp only [v, hi, hj, ↓reduceDIte]
      have hv_gt : W < (W + 1) + u_suf ⟨j.val - p, by omega⟩ :=
        (Order.lt_succ W).trans_le le_self_add
      have hv_neg : ¬ rows (r.val + 1) (u_pre ⟨i.val, by omega⟩)
          ((W + 1) + u_suf ⟨j.val - p, by omega⟩) :=
        hardWall_not_rows_p hR hl hWW (by omega) r.isLt (hu_pre_lt_W _).le hv_gt
      have hw_neg : ¬ rows (r.val + 1) (w i) (w j) := fun hr =>
        hcut i j hi (not_lt.1 hj) (rows_down_p hR (by omega) r.isLt hr)
      exact iff_of_false hv_neg hw_neg
    · simp only [v, hi, hj, ↓reduceDIte]
      have hji : j < i := by change j.val < i.val; omega
      have hv_neg : ¬ rows (r.val + 1) ((W + 1) + u_suf ⟨i.val - p, by omega⟩)
          (u_pre ⟨j.val, by omega⟩) := fun hr =>
        not_lt_of_ge (rows_le_p hR r.isLt hr)
          ((hu_pre_lt_W _).trans ((Order.lt_succ W).trans_le le_self_add))
      have hw_neg : ¬ rows (r.val + 1) (w i) (w j) := fun hr =>
        not_lt_of_ge (rows_le_p hR r.isLt hr) (hw_mono hji)
      exact iff_of_false hv_neg hw_neg
    · simp only [v, hi, hj, ↓reduceDIte]
      rw [shift_iff_N_all hR hl hW1_wall (by omega) r.isLt]
      have hi' : (⟨p + (i.val - p), by omega⟩ : Fin (m + 1)) = i := by ext; simp; omega
      have hj' : (⟨p + (j.val - p), by omega⟩ : Fin (m + 1)) = j := by ext; simp; omega
      simpa [w_suf, hi', hj'] using hu_suf_iff ⟨i.val - p, by omega⟩ ⟨j.val - p, by omega⟩ r
  have hH₀_le : H₀ ≤ (W + 1) + u_suf (Fin.last m') := by
    have h := hT.2 v hv_real
    have hm_not : ¬ (Fin.last m).val < p := by simp; omega
    have hv_last : v (Fin.last m) = (W + 1) + u_suf (Fin.last m') := by
      dsimp only [v]
      rw [dif_neg hm_not]
      rfl
    rwa [hv_last] at h
  by_contra hlt
  push Not at hlt
  exact (add_lt_of_principal_lt hδ_prin hW1_lt_δ hδ_lt hlt).not_ge hH₀_le

end CutStripping

/-! ### 3. Minimum-Cardinality Signed Tables & Bottom `R_1`-Domination -/

section MinCardAnatomy

variable {rows : Rows} {level : ℕ}

/-- `(m, T)` is a minimum-cardinality signed minimal table for `H` at `level`:
it witnesses `IsSignedMinOf rows level m T H`, and no strictly smaller table does. -/
def IsMinCardSignedMinOf (rows : Rows) (level m : ℕ) (T : TblN level (m + 1)) (H : O) : Prop :=
  IsSignedMinOf rows level m T H ∧
  ∀ m' < m, ∀ T' : TblN level (m' + 1), ¬ IsSignedMinOf rows level m' T' H

/-- Every hard wall `H` admits a minimum-cardinality signed minimal table. -/
theorem exists_minCardSignedMinOf_of_hardWall
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : HardWall rows H) :
    ∃ (m : ℕ) (T : TblN level (m + 1)), IsMinCardSignedMinOf rows level m T H := by
  have hex : ∃ m : ℕ, ∃ T : TblN level (m + 1), IsSignedMinOf rows level m T H :=
    hardWall_subset_signedMinSet hR hl hH
  let m : ℕ := Nat.find hex
  obtain ⟨T, hT⟩ := Nat.find_spec hex
  refine ⟨m, T, hT, fun m' hm' T' hT' => Nat.find_min hex hm' ⟨T', hT'⟩⟩

/-- Any minimum-cardinality signed table for `IsLeastNonPosWall rows level H₀` has size ≥ 3
(`2 ≤ m`), unconditionally for every `level ≥ 1`. -/
theorem minCardSignedMin_size_ge_three
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} (hMC : IsMinCardSignedMinOf rows level m T H₀) :
    2 ≤ m := by
  match m with
  | 0 => exact absurd (signedMin_one_point_mem_posMinSet hR hMC.1).2 hmin.2.1
  | 1 => exact absurd (signedMin_two_points_mem_posMinSet hR hl hMC.1) hmin.2.1
  | _ + 2 => omega

/-- **Automatic pure-block confinement & uniform root:**
Every minimum-cardinality signed table `(m, T, w)` witnessing `IsLeastNonPosWall rows level H₀`
lies entirely in `[prevWallSup rows H₀, H₀]`, receives `rows 1` from `prevWallSup rows H₀` at
every point, and has `root (rows 1) (w i) = prevWallSup rows H₀` for every `i`. -/
theorem minCardSignedMin_pureBlock
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    (∀ i : Fin (m + 1), prevWallSup rows H₀ ≤ w i) ∧
    (∀ i : Fin (m + 1), rows 1 (prevWallSup rows H₀) (w i)) ∧
    (∀ i : Fin (m + 1), root (rows 1) (w i) = prevWallSup rows H₀) := by
  set δ := prevWallSup rows H₀
  have hlim : IsLimitOfHardWalls rows δ := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl hmin
  have hge : ∀ i : Fin (m + 1), δ ≤ w i := by
    by_contra hnot
    push Not at hnot
    have hex : ∃ k : ℕ, ∃ hk : k < m + 1, δ ≤ w ⟨k, hk⟩ :=
      ⟨m, Nat.lt_succ_self m, hw_last ▸ hδ_lt.le⟩
    let p : ℕ := Nat.find hex
    obtain ⟨hp_lt, hp_ge⟩ := Nat.find_spec hex
    have hp_pos : 0 < p := by
      rcases Nat.eq_zero_or_pos p with hp0 | hpos
      · exfalso
        obtain ⟨i, hi⟩ := hnot
        have h0eq : (⟨p, hp_lt⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hp0
        have h0ge : δ ≤ w ⟨0, Nat.zero_lt_succ m⟩ := h0eq ▸ hp_ge
        exact hi.not_ge (h0ge.trans (hw_mono.monotone (Fin.zero_le i)))
      · exact hpos
    have hcut : ∀ (i j : Fin (m + 1)), i.val < p → p ≤ j.val → ¬ rows 1 (w i) (w j) := by
      intro i j hi hj h1
      have hwi_lt : w i < δ := by
        by_contra hgei
        push Not at hgei
        exact Nat.find_min hex hi ⟨i.isLt, hgei⟩
      have hwj_ge : δ ≤ w j :=
        hp_ge.trans (hw_mono.monotone (show (⟨p, hp_lt⟩ : Fin (m + 1)) ≤ j from hj))
      obtain ⟨W, hwi_W, hW_δ, hWW⟩ := hlim.2 (w i) hwi_lt
      exact hWW (w i) hwi_W.le (w j) (hW_δ.trans_le hwj_ge) h1
    have hsuf := leastNonPosWall_cut_suffix_signedMin hR hl hmin hMC.1 hw_mono hw_real hw_last
      hp_pos (by omega) hcut
    exact hMC.2 (m - p) (by omega) _ hsuf
  have hrow1 : ∀ i : Fin (m + 1), rows 1 δ (w i) := fun i =>
    leastNonPosWall_rowOne_from_sup_le hR hl hmin (hge i) (hw_last ▸ hw_mono.monotone (Fin.le_last i))
  have hroot : ∀ i : Fin (m + 1), root (rows 1) (w i) = δ := by
    intro i
    have hL := rowOneLaws_N hR hl
    have hr_mem : rows 1 (root (rows 1) (w i)) (w i) := root_mem hL (w i)
    have hr_min1 : Min1 (rows 1) (root (rows 1) (w i)) :=
      RnKappaIndex.root_min hL (w i)
    rcases lt_trichotomy (root (rows 1) (w i)) δ with hlt | heq | hgt
    · exact absurd (rows_between1_p hR hl hlt.le (hge i) hr_mem) (hδ_min1 _ hlt)
    · exact heq
    · exact absurd (rows_between1_p hR hl hgt.le (rows_le_p hR hl hr_mem) (hrow1 i)) (hr_min1 δ hgt)
  exact ⟨hge, hrow1, hroot⟩

/-- **No `R_1`-cut theorem (`minCardSignedMin_no_rowOne_cut`):**
In any minimum-cardinality signed table `(m, T, w)` witnessing `IsLeastNonPosWall rows level H₀`
(`1 ≤ level`), every non-bottom index `p > 0` receives a `rows 1`-edge from some earlier index
`i < p`. -/
theorem minCardSignedMin_no_rowOne_cut
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀)
    {p : Fin (m + 1)} (hp : 0 < p.val) :
    ∃ i : Fin (m + 1), i < p ∧ rows 1 (w i) (w p) := by
  by_contra hno
  push Not at hno
  have hcut : ∀ (i j : Fin (m + 1)), i.val < p.val → p.val ≤ j.val → ¬ rows 1 (w i) (w j) := by
    intro i j hi hj h1
    have hip : i < p := hi
    have hpj : p ≤ j := hj
    exact hno i hip (rows_between1_p hR hl (hw_mono hip).le (hw_mono.monotone hpj) h1)
  have hsuf := leastNonPosWall_cut_suffix_signedMin hR hl hmin hMC.1 hw_mono hw_real hw_last
    hp (by omega) hcut
  exact hMC.2 (m - p.val) (by omega) _ hsuf

/-- **Global bottom `R_1`-domination (`minCardSignedMin_rowOne_from_bottom`):**
In any minimum-cardinality signed table `(m, T, w)` witnessing `IsLeastNonPosWall rows level H₀`
(`1 ≤ level`), the bottom point `w 0` reaches *every* point `w i` by `rows 1`
(in particular `rows 1 (w 0) H₀`, so zero `rows 1`-edges from `w 0` are negative). -/
theorem minCardSignedMin_rowOne_from_bottom
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    ∀ i : Fin (m + 1), rows 1 (w ⟨0, Nat.zero_lt_succ m⟩) (w i) := by
  intro i
  induction hval : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hval
      rw [hi0]
      exact rows_refl_p hR le_rfl hl _
    · have hp : 0 < i.val := hval ▸ hn
      obtain ⟨j, hji, hj1⟩ :=
        minCardSignedMin_no_rowOne_cut hR hl hmin hMC hw_mono hw_real hw_last hp
      have hj0 : rows 1 (w ⟨0, Nat.zero_lt_succ m⟩) (w j) :=
        ih j.val (hval ▸ hji) j rfl
      exact rows_trans_p hR hl hj0 hj1

/-- Consequently, in any minimum-cardinality signed table witnessing `IsLeastNonPosWall`:
the bottom point `w 0` is a limit ordinal, and no non-bottom point `w i` (`i > 0`) is `Min1`. -/
theorem minCardSignedMin_bottom_isSuccLimit
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    Order.IsSuccLimit (w ⟨0, Nat.zero_lt_succ m⟩) ∧
    (∀ i : Fin (m + 1), 0 < i.val → ¬ Min1 (rows 1) (w i)) := by
  have hm2 : 2 ≤ m := minCardSignedMin_size_ge_three hR hl hmin hMC
  have hdom := minCardSignedMin_rowOne_from_bottom hR hl hmin hMC hw_mono hw_real hw_last
  have h01 : w ⟨0, Nat.zero_lt_succ m⟩ < w ⟨1, by omega⟩ :=
    hw_mono (show (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one)
  have hlim0 : Order.IsSuccLimit (w ⟨0, Nat.zero_lt_succ m⟩) :=
    Proofs.N61.strict_row_source_isLimit hR one_pos hl h01 (hdom ⟨1, by omega⟩)
  refine ⟨hlim0, fun i hi hmin1 => ?_⟩
  have h0i : w ⟨0, Nat.zero_lt_succ m⟩ < w i :=
    hw_mono (show (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) < i from hi)
  exact hmin1 (w ⟨0, Nat.zero_lt_succ m⟩) h0i (hdom i)

end MinCardAnatomy

/-! ### 4. Unconditional Pure-`R_1` Bottom Stripping (`level ≥ 2`) -/

section PureRowOneStripping

variable {rows : Rows} {level : ℕ}

/-- **Unconditional pure-`R_1` bottom stripping (`strip_pureRowOne_bottom_of_rowOne_top_and_rowTwo`):**
For any `2 ≤ level`, any `presents (· ≤ level) false rows`, and *any*
`IsSignedMinOf rows level (m + 1) T H` (without assuming `IsLeastNonPosWall`), if:
1. `w 0` has pure `R_1`-boundary (`∀ j, rows 1 (w 0) (w j.succ) ∧ ¬ rows 2 (w 0) (w j.succ)`),
2. `w 1` reaches the top `w (Fin.last (m + 1))` by `rows 1`, and
3. `w 1` has at least one strict `rows 2`-edge (`∃ j > 0, rows 2 (w 1) (w j.succ)`),
then the `(m + 1)`-point suffix `T_suf` on `1..m+1` already satisfies
`IsSignedMinOf rows level m T_suf H`. -/
theorem strip_pureRowOne_bottom_of_rowOne_top_and_rowTwo
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {m : ℕ} {T : TblN level (m + 2)} {w : Fin (m + 2) → O} {H : O}
    (hT : IsSignedMinOf rows level (m + 1) T H)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level (m + 1) T w)
    (hw_last : w (Fin.last (m + 1)) = H)
    (hbdry : ∀ j : Fin (m + 1),
      rows 1 (w 0) (w j.succ) ∧ ¬ rows 2 (w 0) (w j.succ))
    (h1_top : rows 1 (w (0 : Fin (m + 1)).succ) (w (Fin.last (m + 1))))
    (h1_row2 : ∃ j : Fin (m + 1), 0 < j.val ∧
      rows 2 (w (0 : Fin (m + 1)).succ) (w j.succ)) :
    let w_suf : Fin (m + 1) → O := fun j => w j.succ
    let T_suf : TblN level (m + 1) := tblN rows level (m + 1) (ext0 w_suf)
    IsSignedMinOf rows level m T_suf H := by
  have hl1 : 1 ≤ level := by omega
  dsimp only
  set w_suf : Fin (m + 1) → O := fun j => w j.succ
  set T_suf : TblN level (m + 1) := tblN rows level (m + 1) (ext0 w_suf)
  have hw_suf_mono : StrictMono w_suf := fun i j hij =>
    hw_mono (Fin.succ_lt_succ_iff.2 hij)
  have hw_suf_last : w_suf (Fin.last m) = H := by
    simpa [w_suf, Fin.succ_last] using hw_last
  refine ⟨⟨w_suf, hw_suf_mono, rfl, hw_suf_last⟩, ?_⟩
  intro u hu_real
  have hu_mono : StrictMono u := strictMono_of_realizesTbl_eq hw_suf_mono hu_real
  have hu_iff := (tblN_eq_iff_of_strictMono hw_suf_mono hu_mono).1 hu_real
  -- `u 0` reaches `u (Fin.last m)` by `rows 1` and has a strict `rows 2`-edge.
  have hu1_top : rows 1 (u 0) (u (Fin.last m)) := by
    have h := (hu_iff 0 (Fin.last m) ⟨0, by omega⟩).2
    simpa [w_suf, Fin.succ_last] using h h1_top
  obtain ⟨j2, hj2_pos, hj2_row2⟩ := h1_row2
  have hu2_j2 : rows 2 (u 0) (u j2) := by
    have h := (hu_iff 0 j2 ⟨1, by omega⟩).2
    simpa [w_suf] using h hj2_row2
  have hu0_lt_j2 : u 0 < u j2 := hu_mono (show (0 : Fin (m + 1)) < j2 from hj2_pos)
  -- Hence `u 0` is not `Min1`, so `r := root (rows 1) (u 0) < u 0` strictly.
  have hL := rowOneLaws_N hR hl1
  let r0 : O := root (rows 1) (u 0)
  have hr0_mem : rows 1 r0 (u 0) := root_mem hL (u 0)
  have hr0_min1 : Min1 (rows 1) r0 := RnKappaIndex.root_min hL (u 0)
  have hr0_le : r0 ≤ u 0 := rows_le_p hR hl1 hr0_mem
  have hr0_lt : r0 < u 0 := lt_of_le_of_ne hr0_le fun heq =>
    not_rowTwo_of_min1 hR hl1 hl2 (heq ▸ hr0_min1) hu0_lt_j2 hu2_j2
  have hr0_top : rows 1 r0 (u (Fin.last m)) := rows_trans_p hR hl1 hr0_mem hu1_top
  -- Prepend `r0` to `u` via `Fin.cons`.
  let v : Fin (m + 2) → O := Fin.cons r0 u
  have hv_mono : StrictMono v := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' => simpa [v] using hr0_lt.trans_le (hu_mono.monotone (Fin.zero_le j'))
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' => simpa [v] using hu_mono (Fin.succ_lt_succ_iff.1 hij)
  have hv_real : RealizesTbl rows level (m + 1) T v := by
    rw [← hw_real]
    refine (tblN_eq_iff_of_strictMono hw_mono hv_mono).2 fun i j q => ?_
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [v, Fin.cons_zero]
      exact iff_of_true (rows_refl_p hR (by omega) q.isLt _) (rows_refl_p hR (by omega) q.isLt _)
    · simp only [v, Fin.cons_zero, Fin.cons_succ]
      rcases Nat.eq_zero_or_pos q.val with hq0 | hqpos
      · have hq1 : q.val + 1 = 1 := by omega
        rw [hq1]
        have hL1 : rows 1 r0 (u j') :=
          rows_between1_p hR hl1 (hr0_le.trans (hu_mono.monotone (Fin.zero_le j')))
            (hu_mono.monotone (Fin.le_last j')) hr0_top
        exact iff_of_true hL1 (hbdry j').1
      · have hq2 : 2 ≤ q.val + 1 := by omega
        have hL0 : ¬ rows (q.val + 1) r0 (u j') :=
          min1_not_rows_ge_two_N hR hl1 hr0_min1 hq2 q.isLt
            (hr0_lt.trans_le (hu_mono.monotone (Fin.zero_le j')))
        have hR0 : ¬ rows (q.val + 1) (w 0) (w j'.succ) := fun hr =>
          (hbdry j').2 (rows_down_p hR hq2 q.isLt hr)
        exact iff_of_false hL0 hR0
    · simp only [v, Fin.cons_zero, Fin.cons_succ]
      have hL0 : ¬ rows (q.val + 1) (u i') r0 := fun hr =>
        not_lt_of_ge (rows_le_p hR q.isLt hr) (hr0_lt.trans_le (hu_mono.monotone (Fin.zero_le i')))
      have hR0 : ¬ rows (q.val + 1) (w i'.succ) (w 0) := fun hr =>
        not_lt_of_ge (rows_le_p hR q.isLt hr) (hw_mono (Fin.succ_pos i'))
      exact iff_of_false hL0 hR0
    · simp only [v, Fin.cons_succ]
      exact hu_iff i' j' q
  have hle := hT.2 v hv_real
  simpa [v, Fin.succ_last] using hle

/-- Corollary for minimum-cardinality tables: if `w 0` has pure `R_1`-boundary and
`rows 1 (w 1) H`, then `w 1` has no strict `rows 2`-edge to any later point. -/
theorem minCardSignedMin_no_rowOne_top_and_rowTwo_of_pureRowOne_bottom
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {m : ℕ} {T : TblN level (m + 2)} {w : Fin (m + 2) → O} {H : O}
    (hMC : IsMinCardSignedMinOf rows level (m + 1) T H)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level (m + 1) T w)
    (hw_last : w (Fin.last (m + 1)) = H)
    (hbdry : ∀ j : Fin (m + 1),
      rows 1 (w 0) (w j.succ) ∧ ¬ rows 2 (w 0) (w j.succ))
    (h1_top : rows 1 (w (0 : Fin (m + 1)).succ) H) :
    ∀ j : Fin (m + 1), 0 < j.val → ¬ rows 2 (w (0 : Fin (m + 1)).succ) (w j.succ) := by
  intro j hj hr2
  have hsuf := strip_pureRowOne_bottom_of_rowOne_top_and_rowTwo hR hl2 hMC.1 hw_mono hw_real
    hw_last hbdry (hw_last.symm ▸ h1_top) ⟨j, hj, hr2⟩
  exact hMC.2 m (Nat.lt_succ_self m) _ hsuf

end PureRowOneStripping

/-! ### 5. Exact `w 0 = δ ↔ H₀ - δ < δ` Dichotomy & Suffix Minimization (`level ≥ 2`) -/

section BottomDichotomy

variable {rows : Rows} {level : ℕ}

/-- **Core pure-`R_1` bottom suffix lower bound:**
At any `IsLeastNonPosWall rows level H₀` (`2 ≤ level`) with `δ := prevWallSup rows H₀` and
`r := H₀ - δ`, if `(m + 1, T, w)` witnesses `IsSignedMinOf rows level (m + 1) T H₀` and `w 0`
has pure `R_1`-boundary, then every realization `u` of the `(m + 1)`-point suffix `T_suf`
(on `1..m+1`) satisfies:
- `r ≤ 1 + u (Fin.last m)`, and
- if `0 < u 0`, then `r ≤ u (Fin.last m)`. -/
theorem leastNonPosWall_pureRowOne_bottom_suffix_bound
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 2)} {w : Fin (m + 2) → O}
    (hT : IsSignedMinOf rows level (m + 1) T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level (m + 1) T w)
    (hbdry : ∀ j : Fin (m + 1),
      rows 1 (w 0) (w j.succ) ∧ ¬ rows 2 (w 0) (w j.succ))
    {u : Fin (m + 1) → O}
    (hu_real : RealizesTbl rows level m (tblN rows level (m + 1) (ext0 (fun j => w j.succ))) u) :
    H₀ - prevWallSup rows H₀ ≤ 1 + u (Fin.last m) ∧
    (0 < u 0 → H₀ - prevWallSup rows H₀ ≤ u (Fin.last m)) := by
  have hl1 : 1 ≤ level := by omega
  set δ := prevWallSup rows H₀
  set r := H₀ - δ
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl1 hmin
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl1 hmin
  have hδr : δ + r = H₀ := Ordinal.add_sub_cancel_of_le hδ_lt.le
  set w_suf : Fin (m + 1) → O := fun j => w j.succ
  have hw_suf_mono : StrictMono w_suf := fun i j hij =>
    hw_mono (Fin.succ_lt_succ_iff.2 hij)
  have hu_mono : StrictMono u := strictMono_of_realizesTbl_eq hw_suf_mono hu_real
  have hu_iff := (tblN_eq_iff_of_strictMono hw_suf_mono hu_mono).1 hu_real
  -- Helper: given any strictly positive `u'` realizing `T_suf`, we must have `r ≤ u' (Fin.last m)`.
  have hpos_bound : ∀ u' : Fin (m + 1) → O,
      StrictMono u' →
      (∀ (i j : Fin (m + 1)) (q : Fin level),
        rows (q.val + 1) (u' i) (u' j) ↔ rows (q.val + 1) (w_suf i) (w_suf j)) →
      0 < u' 0 → r ≤ u' (Fin.last m) := by
    intro u' hu'_mono hu'_iff hu'0
    by_contra hlt
    push Not at hlt
    have hu'_pos : ∀ i : Fin (m + 1), 0 < u' i := fun i =>
      hu'0.trans_le (hu'_mono.monotone (Fin.zero_le i))
    let v : Fin (m + 2) → O := Fin.cons δ (fun i => δ + u' i)
    have hv_mono : StrictMono v := by
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' => simpa [v] using lt_add_of_pos_right δ (hu'_pos j')
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j' => simpa [v] using (add_lt_add_iff_left δ).2 (hu'_mono (Fin.succ_lt_succ_iff.1 hij))
    have hv_real : RealizesTbl rows level (m + 1) T v := by
      rw [← hw_real]
      refine (tblN_eq_iff_of_strictMono hw_mono hv_mono).2 fun i j q => ?_
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [v, Fin.cons_zero]
        exact iff_of_true (rows_refl_p hR (by omega) q.isLt _) (rows_refl_p hR (by omega) q.isLt _)
      · simp only [v, Fin.cons_zero, Fin.cons_succ]
        have hle_H₀ : δ + u' j' ≤ H₀ := by
          rw [← hδr]
          exact (add_le_add_iff_left δ).2 ((hu'_mono.monotone (Fin.le_last j')).trans hlt.le)
        rcases Nat.eq_zero_or_pos q.val with hq0 | hqpos
        · have hq1 : q.val + 1 = 1 := by omega
          rw [hq1]
          exact iff_of_true
            (leastNonPosWall_rowOne_from_sup_le hR hl1 hmin le_self_add hle_H₀)
            (hbdry j').1
        · have hq2 : 2 ≤ q.val + 1 := by omega
          have hL0 : ¬ rows (q.val + 1) δ (δ + u' j') :=
            min1_not_rows_ge_two_N hR hl1 hδ_min1 hq2 q.isLt (lt_add_of_pos_right δ (hu'_pos j'))
          have hR0 : ¬ rows (q.val + 1) (w 0) (w j'.succ) := fun hr =>
            (hbdry j').2 (rows_down_p hR hq2 q.isLt hr)
          exact iff_of_false hL0 hR0
      · simp only [v, Fin.cons_zero, Fin.cons_succ]
        have hL0 : ¬ rows (q.val + 1) (δ + u' i') δ := fun hr =>
          not_lt_of_ge (rows_le_p hR q.isLt hr) (lt_add_of_pos_right δ (hu'_pos i'))
        have hR0 : ¬ rows (q.val + 1) (w i'.succ) (w 0) := fun hr =>
          not_lt_of_ge (rows_le_p hR q.isLt hr) (hw_mono (Fin.succ_pos i'))
        exact iff_of_false hL0 hR0
      · simp only [v, Fin.cons_succ]
        rw [min1_shift_iff_N_all hR hl1 hδ_min1 (by omega) q.isLt (hu'_pos i') (hu'_pos j')]
        exact hu'_iff i' j' q
    have hH₀_le : H₀ ≤ δ + u' (Fin.last m) := by
      simpa [v, Fin.succ_last] using hT.2 v hv_real
    have htop_lt : δ + u' (Fin.last m) < H₀ := by
      rw [← hδr]; exact (add_lt_add_iff_left δ).2 hlt
    exact htop_lt.not_ge hH₀_le
  refine ⟨?_, fun hu0 => hpos_bound u hu_mono hu_iff hu0⟩
  -- Shift `u` by hard wall `1` to make it strictly positive.
  let u1 : Fin (m + 1) → O := fun i => 1 + u i
  have hu1_mono : StrictMono u1 := fun i j hij => (add_lt_add_iff_left (1 : O)).2 (hu_mono hij)
  have h1W : HardWall rows 1 := hardWall_one hR hl1
  have hu1_iff : ∀ (i j : Fin (m + 1)) (q : Fin level),
      rows (q.val + 1) (u1 i) (u1 j) ↔ rows (q.val + 1) (w_suf i) (w_suf j) := fun i j q => by
    rw [shift_iff_N_all hR hl1 h1W (by omega) q.isLt]
    exact hu_iff i j q
  have hu1_pos : 0 < u1 0 := zero_lt_one.trans_le le_self_add
  exact hpos_bound u1 hu1_mono hu1_iff hu1_pos

/-- **Case A (`δ + H₀ = H₀`) strict bottom & `R_2`-edge theorem (`minCardSignedMin_caseA_strict_bottom_and_rowTwo`):**
In any pure `R_level` (`2 ≤ level`), at any `IsLeastNonPosWall rows level H₀` satisfying
`prevWallSup rows H₀ + H₀ = H₀`, EVERY minimum-cardinality signed table `(m, T, w)` witnessing
`H₀` satisfies:
- `prevWallSup rows H₀ < w 0` strictly, AND
- `∃ j > 0, rows 2 (w 0) (w j)` (so `w 0` is never `Min1`). -/
theorem minCardSignedMin_caseA_strict_bottom_and_rowTwo
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    (habs : prevWallSup rows H₀ + H₀ = H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    prevWallSup rows H₀ < w ⟨0, Nat.zero_lt_succ m⟩ ∧
    ∃ j : Fin (m + 1), 0 < j.val ∧ rows 2 (w ⟨0, Nat.zero_lt_succ m⟩) (w j) := by
  have hl1 : 1 ≤ level := by omega
  set δ := prevWallSup rows H₀
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl1 hmin
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl1 hmin
  have hδ_prin : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hl1 hmin
  have hδ_lim : IsLimitOfHardWalls rows δ := leastNonPosWall_sup_isLimitOfHardWalls hR hl1 hmin
  have hge := (minCardSignedMin_pureBlock hR hl1 hmin hMC hw_mono hw_real hw_last).1
  have hdom := minCardSignedMin_rowOne_from_bottom hR hl1 hmin hMC hw_mono hw_real hw_last
  have hm2 : 2 ≤ m := minCardSignedMin_size_ge_three hR hl1 hmin hMC
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hr_eq : H₀ - δ = H₀ := by
    have h1 : δ + (H₀ - δ) = δ + H₀ := by rw [Ordinal.add_sub_cancel_of_le hδ_lt.le, habs]
    exact (add_right_inj δ).1 h1
  have hrow2 : ∃ j : Fin (m' + 2), 0 < j.val ∧ rows 2 (w 0) (w j) := by
    by_contra hno2
    push Not at hno2
    have hbdry : ∀ j : Fin (m' + 1), rows 1 (w 0) (w j.succ) ∧ ¬ rows 2 (w 0) (w j.succ) :=
      fun j => ⟨hdom j.succ, hno2 j.succ (Fin.succ_pos j)⟩
    -- Suffix table `T_suf` on `1..m'+1` cannot witness `H₀` by minimum cardinality.
    let w_suf : Fin (m' + 1) → O := fun j => w j.succ
    let T_suf : TblN level (m' + 1) := tblN rows level (m' + 1) (ext0 w_suf)
    have hw_suf_mono : StrictMono w_suf := fun i j hij => hw_mono (Fin.succ_lt_succ_iff.2 hij)
    obtain ⟨H_suf, hH_suf_le, hH_suf_min⟩ :=
      exists_signedMinOf_of_realizable (rows := rows) (level := level) hw_suf_mono rfl
    have hH_suf_le_H₀ : H_suf ≤ H₀ := hH_suf_le.trans (by simpa [w_suf, Fin.succ_last] using hw_last.le)
    have hH_suf_lt_H₀ : H_suf < H₀ := lt_of_le_of_ne hH_suf_le_H₀ fun heq =>
      hMC.2 m' (Nat.lt_succ_self m') T_suf (heq ▸ hH_suf_min)
    have hH_suf_wall : HardWall rows H_suf :=
      signedMinSet_subset_hardWall hR hl1 ⟨m', T_suf, hH_suf_min⟩
    have hH_suf_lt_δ : H_suf < δ := by
      by_contra hgeδ
      push Not at hgeδ
      exact leastNonPosWall_no_hardWall_between hR hl1 hmin hgeδ hH_suf_lt_H₀ hH_suf_wall
    obtain ⟨u_suf, _, hu_suf_real, hu_suf_last⟩ := hH_suf_min.1
    have hbound := (leastNonPosWall_pureRowOne_bottom_suffix_bound hR hl2 hmin hMC.1 hw_mono
      hw_real hbdry hu_suf_real).1
    rw [hu_suf_last, hr_eq] at hbound
    have h1_lt_δ : (1 : O) < δ := by
      obtain ⟨W, h0W, hWδ, _⟩ := hδ_lim.2 0 hδ_lim.1
      exact (Order.one_le_iff_pos.2 h0W).trans_lt hWδ
    have h1H_lt : 1 + H_suf < H₀ := (hδ_prin h1_lt_δ hH_suf_lt_δ).trans hδ_lt
    exact h1H_lt.not_ge hbound
  have hstrict : δ < w 0 := lt_of_le_of_ne (hge 0) fun heq => by
    obtain ⟨j, hj, hr2⟩ := hrow2
    have h0j : δ < w j := heq ▸ hw_mono (show (0 : Fin (m' + 2)) < j from hj)
    exact not_rowTwo_of_min1 hR hl1 hl2 hδ_min1 h0j (heq ▸ hr2)
  exact ⟨hstrict, hrow2⟩

/-- **Case B (`H₀ - δ < δ`) full anatomy & suffix minimization (`minCardSignedMin_caseB_anatomy`):**
In any pure `R_level` (`2 ≤ level`), at any `IsLeastNonPosWall rows level H₀` with
`δ := prevWallSup rows H₀` and `r := H₀ - δ < δ`, EVERY minimum-cardinality signed table
`(m, T, w)` witnessing `H₀` satisfies:
1. `w 0 = δ` (exact equality),
2. `∀ j > 0, rows 1 (w 0) (w j) ∧ ¬ rows 2 (w 0) (w j)` (pure `R_1`-boundary),
3. `rows 1 (w 1) H₀ → ∀ j > 1, ¬ rows 2 (w 1) (w j)`, and
4. writing `m = m' + 1` and `T_suf` for the `(m' + 1)`-point suffix on `1..m'+1`, its least top
   `H_suf` satisfies `H_suf ≤ r ∧ r ≤ 1 + H_suf`, with exact equality `H_suf = r` (hence
   `IsSignedMinOf rows level m' T_suf r`) whenever `ω ≤ r` or `∃ j > 1, rows 1 (w 1) (w j)`. -/
theorem minCardSignedMin_caseB_anatomy
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    (hrem : H₀ - prevWallSup rows H₀ < prevWallSup rows H₀)
    {m' : ℕ} {T : TblN level (m' + 2)} {w : Fin (m' + 2) → O}
    (hMC : IsMinCardSignedMinOf rows level (m' + 1) T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level (m' + 1) T w)
    (hw_last : w (Fin.last (m' + 1)) = H₀) :
    let δ := prevWallSup rows H₀
    let r := H₀ - δ
    let w_suf : Fin (m' + 1) → O := fun j => w j.succ
    let T_suf : TblN level (m' + 1) := tblN rows level (m' + 1) (ext0 w_suf)
    w 0 = δ ∧
    (∀ j : Fin (m' + 1), rows 1 (w 0) (w j.succ) ∧ ¬ rows 2 (w 0) (w j.succ)) ∧
    (rows 1 (w (0 : Fin (m' + 1)).succ) H₀ →
      ∀ j : Fin (m' + 1), 0 < j.val → ¬ rows 2 (w (0 : Fin (m' + 1)).succ) (w j.succ)) ∧
    ∃ H_suf : O,
      IsSignedMinOf rows level m' T_suf H_suf ∧
      H_suf ≤ r ∧ r ≤ 1 + H_suf ∧
      ((ω ≤ r ∨ ∃ j : Fin (m' + 1), 0 < j.val ∧
          rows 1 (w (0 : Fin (m' + 1)).succ) (w j.succ)) →
        H_suf = r ∧ IsSignedMinOf rows level m' T_suf r) := by
  have hl1 : 1 ≤ level := by omega
  dsimp only
  set δ := prevWallSup rows H₀
  set r := H₀ - δ
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl1 hmin
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl1 hmin
  have hδr : δ + r = H₀ := Ordinal.add_sub_cancel_of_le hδ_lt.le
  have hPB := minCardSignedMin_pureBlock hR hl1 hmin hMC hw_mono hw_real hw_last
  -- 1. `w 0 = δ`: if `δ < w 0`, subtracting `δ` realizes `T` with top `r < δ < H₀`.
  have hw0_eq : w 0 = δ := by
    apply le_antisymm _ (hPB.1 0)
    by_contra hgt
    push Not at hgt
    let v : Fin (m' + 2) → O := fun i => w i - δ
    have hv_add : ∀ i : Fin (m' + 2), δ + v i = w i := fun i =>
      Ordinal.add_sub_cancel_of_le (hPB.1 i)
    have hv_pos : ∀ i : Fin (m' + 2), 0 < v i := fun i => by
      have hδi : δ < w i := hgt.trans_le (hw_mono.monotone (Fin.zero_le i))
      exact lt_of_le_of_ne zero_le fun heq => by
        have h := hv_add i; rw [← heq, add_zero] at h; exact ne_of_lt hδi h
    have hv_mono : StrictMono v := fun i j hij => by
      have h := hw_mono hij
      rw [← hv_add i, ← hv_add j] at h
      exact (add_lt_add_iff_left δ).1 h
    have hv_real : RealizesTbl rows level (m' + 1) T v := by
      rw [← hw_real]
      refine (tblN_eq_iff_of_strictMono hw_mono hv_mono).2 fun i j q => ?_
      rw [← min1_shift_iff_N_all hR hl1 hδ_min1 (by omega) q.isLt (hv_pos i) (hv_pos j),
        hv_add i, hv_add j]
    have hle := hMC.1.2 v hv_real
    have hv_last : v (Fin.last (m' + 1)) = r := by simp [v, hw_last, r]
    rw [hv_last] at hle
    exact (hrem.trans hδ_lt).not_ge hle
  -- 2. Pure `R_1`-boundary at `w 0 = δ`.
  have hbdry : ∀ j : Fin (m' + 1), rows 1 (w 0) (w j.succ) ∧ ¬ rows 2 (w 0) (w j.succ) := by
    intro j
    rw [hw0_eq]
    exact ⟨hPB.2.1 j.succ,
      not_rowTwo_of_min1 hR hl1 hl2 hδ_min1 (hw0_eq ▸ hw_mono (Fin.succ_pos j))⟩
  -- 3. No `rows 1 (w 1) H₀ ∧ ∃ j > 1, rows 2 (w 1) (w j)`.
  have hno_strip := minCardSignedMin_no_rowOne_top_and_rowTwo_of_pureRowOne_bottom
    hR hl2 hMC hw_mono hw_real hw_last hbdry
  -- 4. Suffix `T_suf` realized by `v_suf j := w j.succ - δ` with top `r`.
  set w_suf : Fin (m' + 1) → O := fun j => w j.succ
  set T_suf : TblN level (m' + 1) := tblN rows level (m' + 1) (ext0 w_suf)
  have hw_suf_mono : StrictMono w_suf := fun i j hij => hw_mono (Fin.succ_lt_succ_iff.2 hij)
  let v_suf : Fin (m' + 1) → O := fun j => w j.succ - δ
  have hv_add : ∀ j : Fin (m' + 1), δ + v_suf j = w j.succ := fun j =>
    Ordinal.add_sub_cancel_of_le (hPB.1 j.succ)
  have hv_pos : ∀ j : Fin (m' + 1), 0 < v_suf j := fun j => by
    have hδj : δ < w j.succ := hw0_eq ▸ hw_mono (Fin.succ_pos j)
    exact lt_of_le_of_ne zero_le fun heq => by
      have h := hv_add j; rw [← heq, add_zero] at h; exact ne_of_lt hδj h
  have hv_mono : StrictMono v_suf := fun i j hij => by
    have h := hw_mono (Fin.succ_lt_succ_iff.2 hij)
    rw [← hv_add i, ← hv_add j] at h
    exact (add_lt_add_iff_left δ).1 h
  have hv_real : RealizesTbl rows level m' T_suf v_suf := by
    refine (tblN_eq_iff_of_strictMono hw_suf_mono hv_mono).2 fun i j q => ?_
    rw [← min1_shift_iff_N_all hR hl1 hδ_min1 (by omega) q.isLt (hv_pos i) (hv_pos j),
      hv_add i, hv_add j]
  obtain ⟨H_suf, hH_suf_le, hH_suf_min⟩ :=
    exists_signedMinOf_of_realizable (rows := rows) (level := level) hv_mono hv_real
  have hv_last : v_suf (Fin.last m') = r := by
    simp [v_suf, Fin.succ_last, hw_last, r]
  rw [hv_last] at hH_suf_le
  obtain ⟨u_suf, hu_suf_mono, hu_suf_real, hu_suf_last⟩ := hH_suf_min.1
  have hbound := leastNonPosWall_pureRowOne_bottom_suffix_bound hR hl2 hmin hMC.1 hw_mono
    hw_real hbdry hu_suf_real
  have hr_le : r ≤ 1 + H_suf := by simpa [hu_suf_last] using hbound.1
  refine ⟨hw0_eq, hbdry, hno_strip, H_suf, hH_suf_min, hH_suf_le, hr_le, ?_⟩
  intro hcond
  have hEq : H_suf = r := by
    apply le_antisymm hH_suf_le
    rcases hcond with hω | ⟨j1, hj1_pos, hj1_row1⟩
    · by_contra hlt
      push Not at hlt
      rcases lt_or_ge H_suf ω with hfin | hinf
      · have h1fin : 1 + H_suf < ω :=
          Ordinal.isPrincipal_add_omega0 (one_lt_omega0) hfin
        exact (h1fin.trans_le hω).not_ge hr_le
      · have h1inf : 1 + H_suf = H_suf := by
          have h1ω : (1 : O) + ω = ω := by simp
          calc (1 : O) + H_suf = 1 + (ω + (H_suf - ω)) := by rw [Ordinal.add_sub_cancel_of_le hinf]
            _ = (1 + ω) + (H_suf - ω) := (add_assoc 1 ω _).symm
            _ = ω + (H_suf - ω) := by rw [h1ω]
            _ = H_suf := Ordinal.add_sub_cancel_of_le hinf
        rw [h1inf] at hr_le
        exact hlt.not_ge hr_le
    · have hu_iff := (tblN_eq_iff_of_strictMono hw_suf_mono hu_suf_mono).1 hu_suf_real
      have hu1 : rows 1 (u_suf 0) (u_suf j1) := by
        have h := (hu_iff 0 j1 ⟨0, by omega⟩).2
        simpa [w_suf] using h hj1_row1
      have hu0_pos : 0 < u_suf 0 := by
        refine lt_of_le_of_ne zero_le fun heq => ?_
        have h0W : HardWall rows 0 := hardWall_zero hR hl1
        have hlt_j1 : (0 : O) < u_suf j1 :=
          heq.symm ▸ hu_suf_mono (show (0 : Fin (m' + 1)) < j1 from hj1_pos)
        exact h0W 0 le_rfl (u_suf j1) hlt_j1 (heq.symm ▸ hu1)
      simpa [hu_suf_last] using hbound.2 hu0_pos
  exact ⟨hEq, hEq ▸ hH_suf_min⟩

/-- **Exact `w 0 = δ ↔ H₀ - δ < δ` Characterization (`minCardSignedMin_bottom_eq_sup_iff`):**
For any `2 ≤ level`, any `presents (· ≤ level) false rows`, any `IsLeastNonPosWall rows level H₀`,
and any minimum-cardinality signed table `(m, T, w)` witnessing `H₀`:
- `w 0 = prevWallSup rows H₀ ↔ H₀ - prevWallSup rows H₀ < prevWallSup rows H₀`, and
- `prevWallSup rows H₀ < w 0 ↔ prevWallSup rows H₀ + H₀ = H₀`. -/
theorem minCardSignedMin_bottom_eq_sup_iff
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    (w ⟨0, Nat.zero_lt_succ m⟩ = prevWallSup rows H₀ ↔
      H₀ - prevWallSup rows H₀ < prevWallSup rows H₀) ∧
    (prevWallSup rows H₀ < w ⟨0, Nat.zero_lt_succ m⟩ ↔
      prevWallSup rows H₀ + H₀ = H₀) := by
  have hl1 : 1 ≤ level := by omega
  have hm2 : 2 ≤ m := minCardSignedMin_size_ge_three hR hl1 hmin hMC
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hge := (minCardSignedMin_pureBlock hR hl1 hmin hMC hw_mono hw_real hw_last).1 0
  have hdich := leastNonPosWall_dichotomy hR hl1 hmin
  rcases hdich with ⟨hrem, _, _⟩ | ⟨_, habs, _⟩
  · have hw0 := (minCardSignedMin_caseB_anatomy hR hl2 hmin hrem hMC hw_mono hw_real hw_last).1
    have hnotabs : prevWallSup rows H₀ + H₀ ≠ H₀ := by
      intro habs
      have hδ_lt := leastNonPosWall_sup_lt hR hl1 hmin
      have hr_eq : H₀ - prevWallSup rows H₀ = H₀ :=
        (add_right_inj (prevWallSup rows H₀)).1
          (by rw [Ordinal.add_sub_cancel_of_le hδ_lt.le, habs])
      exact (hr_eq ▸ hrem).not_ge hδ_lt.le
    exact ⟨iff_of_true hw0 hrem, iff_of_false (hw0 ▸ lt_irrefl _) hnotabs⟩
  · have hstrict :=
      (minCardSignedMin_caseA_strict_bottom_and_rowTwo hR hl2 hmin habs hMC hw_mono hw_real hw_last).1
    have hnotrem : ¬ (H₀ - prevWallSup rows H₀ < prevWallSup rows H₀) := by
      have hδ_lt := leastNonPosWall_sup_lt hR hl1 hmin
      have hr_eq : H₀ - prevWallSup rows H₀ = H₀ :=
        (add_right_inj (prevWallSup rows H₀)).1
          (by rw [Ordinal.add_sub_cancel_of_le hδ_lt.le, habs])
      rw [hr_eq]; exact hδ_lt.asymm
    exact ⟨iff_of_false (ne_of_gt hstrict) hnotrem, iff_of_true hstrict habs⟩

end BottomDichotomy

/-! ### 6. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def cOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def cTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def cOmega : NONote := ⟨ONote.oadd cOne.val 1 ONote.zero, by decide⟩
private def cOmegaSq : NONote := ⟨ONote.oadd cTwo.val 1 ONote.zero, by decide⟩
private def cOmegaSqPlus2 : NONote := ⟨ONote.oadd cTwo.val 1 cTwo.val, by decide⟩
private def cOmegaPowOmega : NONote := ⟨ONote.oadd cOmega.val 1 ONote.zero, by decide⟩
private def cOmegaPowOmegaPlusOmega : NONote := ⟨ONote.oadd cOmega.val 1 cOmega.val, by decide⟩
private def cOmegaPowOmegaPlusOmega1 : NONote :=
  ⟨ONote.oadd cOmega.val 1 (ONote.oadd cOne.val 1 cOne.val), by decide⟩

/-- Kernel-checked `R1Calculator` verification below `ε₀`:
contrasts the finite-remainder regime (`r = 2 < ω` at `endpoint (ω²) = ω² + 2`) with the
infinite-remainder regime (`ω ≤ r = ω + 1` at `endpoint (ω^ω) = ω^ω + ω + 1`). -/
theorem r1calc_walls3_mincard_checks :
    endpoint cOmegaSq.val = cOmegaSqPlus2.val ∧
    intervalCheck cOmegaSq cOmegaSqPlus2 = true ∧
    endpoint cOmegaPowOmega.val = cOmegaPowOmegaPlusOmega1.val ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlusOmega = true ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlusOmega1 = true := by
  decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3MinCardAnatomy

#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.min1_shift_iff_N_all
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.leastNonPosWall_cut_suffix_signedMin
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.exists_minCardSignedMinOf_of_hardWall
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.minCardSignedMin_size_ge_three
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.minCardSignedMin_pureBlock
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.minCardSignedMin_no_rowOne_cut
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.minCardSignedMin_rowOne_from_bottom
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.minCardSignedMin_bottom_isSuccLimit
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.strip_pureRowOne_bottom_of_rowOne_top_and_rowTwo
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.minCardSignedMin_no_rowOne_top_and_rowTwo_of_pureRowOne_bottom
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.leastNonPosWall_pureRowOne_bottom_suffix_bound
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.minCardSignedMin_caseA_strict_bottom_and_rowTwo
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.minCardSignedMin_caseB_anatomy
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.minCardSignedMin_bottom_eq_sup_iff
#print axioms LogicUnity.CrossRepo.Walls3MinCardAnatomy.r1calc_walls3_mincard_checks
