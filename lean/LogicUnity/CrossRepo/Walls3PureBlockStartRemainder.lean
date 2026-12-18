import LogicUnity.CrossRepo.Walls3PureBlockReduction
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import LogicUnity.CrossRepo.Walls3IsominimalCore
import R1Calculator.Correctness

/-!
# WALLS3: Successor-Target Exclusion (`k ≥ 2`), Pure-Block Start Normalization, and Unconditional Remainder Lower Bound (`T ≤ H₀ - δ`)

Advances `ROADMAP.md` Queue Target 2 (`WALLS3`, `HardWallConverseN 3`, components 1, 3, 6, 9).

## Main results (all Lean-checked, zero `sorry`, zero `native_decide`, standard axioms only)

1. **Unconditional Successor-Target Exclusion (`k ≥ 2`):**
   - `not_rows_two_succ_right_N`, `not_rows_ge_two_succ_right_N`: in any pure
     `presents (· ≤ level) false rows` (`2 ≤ k ≤ level`), no successor ordinal `b + 1` is ever a
     strict `rows k`-target (`∀ a < b + 1, ¬ rows k a (b + 1)`).
2. **Pure-Block Start Normalization & Dichotomy (all `level ≥ 1`):**
   - `realizesTbl_sub_min1`: shifting down by any `Min1 (rows 1) δ` preserves `RealizesTbl` on
     every strictly increasing tuple with `δ < w 0`.
   - `leastNonPosWall_strip_below_sup`: stripping points `< prevWallSup rows H₀` from any minimal
     signed table `(m, T, w)` witnessing `IsLeastNonPosWall rows level H₀` yields a pure-block
     minimal signed table `(m', T', w')` with `m' ≤ m`, and **strictly `m' < m`** whenever `w 0 < δ`.
   - `leastNonPosWall_pureBlock_start_eq_sup_of_sub_lt`: in Case 1 (`H₀ - δ < δ`), **every**
     pure-block minimal signed table witnessing `H₀` satisfies `w' 0 = δ` unconditionally.
   - `leastNonPosWall_exists_normalized_pureBlock_table`: for **every** `IsLeastNonPosWall`
     (including Case 2 `δ + H₀ = H₀`), there exists a pure-block minimal signed table `(m', T', w')`
     (minimizing `m'`, then `w' 0`) satisfying either `w' 0 = δ` or
     `δ * ω ≤ w' 0 ∧ δ + w' 0 = w' 0 ∧ δ + H₀ = H₀`.
3. **Unconditional `WALLS3` Remainder Lower Bound (`T ≤ H₀ - prevWallSup R H₀`) & Case-1 `size ≥ 4`:**
   - `leastNonPosWall_three_has_row3_edge`: every minimal signed table witnessing
     `IsLeastNonPosWall R 3 H₀` contains a strict `R 3`-edge.
   - `leastNonPosWall_three_remainder_ge_firstRow3Target`: unconditionally in pure `R_3`, for the
     first proper row-3 target `T` (`RowTargetsAbove R 3 T`, `a₀ < T`, `R 3 a₀ T`),
     `T ≤ H₀ - prevWallSup R H₀` (ruling out the entire interval `(δ, δ + T)` for every least
     counterexample `H₀`, and giving `coreBound < T ≤ H₀ - δ`).
   - `leastNonPosWall_three_case1_size_ge_four`: in Case 1 (`H₀ - δ < δ`), every pure-block
     minimal signed table witnessing `IsLeastNonPosWall R 3 H₀` has `3 ≤ m'` (`size ≥ 4`),
     without assuming `w' 0 = δ`.
4. **Unconditional 3-Point Table Eliminations (even when `w' 0 > δ`):**
   - `leastNonPosWall_three_no_3pt_R3_02_R1_01_only`: realized at top `T < H₀` by `(a₀, a₀ + 1, T)`.
   - `leastNonPosWall_three_no_3pt_R3_01_isolated_top`: realized at top `T + 1 < H₀` by `(a₀, T, T + 1)`.
5. **`R1Calculator` `< ε₀` Verification (`by decide`).**
-/

namespace LogicUnity.CrossRepo.Walls3PureBlockStartRemainder

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem root_le root_min)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3PureBlockReduction
open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
open LogicUnity.CrossRepo.Walls3IsominimalCore
open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma rows_le_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma rows_down_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows)
    {k j : ℕ} (hkl : k ≤ level) (hjk : j ≤ k) {a b : O}
    (h : rows k a b) : rows j a b :=
  Proofs.N61.presented_row_down hR (hjk.trans hkl) hkl hjk h

private lemma hardWall_not_rows_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := fun h =>
  hH u hu y hy (rows_down_pres hR hkl hk1 h)

private lemma min1_of_limit_walls {rows : Rows} {level : ℕ}
    (_ : presents (· ≤ level) false rows)
    {δ : O} (hlim : IsLimitOfHardWalls rows δ) : Min1 (rows 1) δ := by
  intro u hu h1
  obtain ⟨W, huW, hWδ, hWW⟩ := hlim.2 u hu
  exact hWW u huW.le δ hWδ h1

/-! ### 1. Unconditional Successor-Target Exclusion (`k ≥ 2`) -/

section SuccTargetExclusion

variable {rows : Rows} {level : ℕ}

/-- No successor ordinal `b + 1` is ever a strict `rows 2`-target in any pure `R_level`
(`2 ≤ level`): `b + 1` satisfies the `Σ₂` sentence "there is a maximum element"
(`∃ x, ∀ y, y ≤ x`), whereas any strict `rows 1`-source `a < b + 1` is a limit ordinal. -/
theorem not_rows_two_succ_right_N (hR : presents (· ≤ level) false rows) (hl : 2 ≤ level)
    {a b : O} (hlt : a < b + 1) : ¬ rows 2 a (b + 1) := by
  intro h2
  have hl1 : 1 ≤ level := by omega
  have h1 : rows 1 a (b + 1) := rows_down_pres hR hl (by decide) h2
  have ha_lim : Order.IsSuccLimit a :=
    strict_row_source_isLimit hR (by decide : 0 < 1) hl1 hlt h1
  have hiff := (hR.2 2 (by decide) hl a (b + 1)).mp h2 |>.2
    [1, 1] (by simp) 0 (.le 0 1) (by simp [OriginalProblems.Patterns.Matrix.inScope])
    (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
  have hb_true : ∃ x : Fin 1 → O, (∀ i, x i < b + 1) ∧
      ¬ ∃ y : Fin 1 → O, (∀ j, y j < b + 1) ∧
        ¬ evN rows level (.le 0 1) (push 1 y (push 1 x (fun _ => 0))) := by
    refine ⟨fun _ => b, fun _ => Order.lt_succ b, ?_⟩
    rintro ⟨y, hy, hnot⟩
    apply hnot
    change y 0 ≤ b
    exact Order.lt_add_one_iff.mp (hy 0)
  have ha_true := hiff.mpr hb_true
  rcases ha_true with ⟨x, hx, hnot⟩
  apply hnot
  refine ⟨fun _ => x 0 + 1, fun _ => ?_, ?_⟩
  · exact Order.IsSuccLimit.add_one_lt ha_lim (hx 0)
  · change ¬ (x 0 + 1 ≤ x 0)
    exact (Order.lt_succ (x 0)).not_ge

/-- No successor ordinal `b + 1` is ever a strict `rows k`-target for any `2 ≤ k ≤ level`. -/
theorem not_rows_ge_two_succ_right_N (hR : presents (· ≤ level) false rows)
    {k : ℕ} (hk2 : 2 ≤ k) (hkl : k ≤ level) {a b : O} (hlt : a < b + 1) :
    ¬ rows k a (b + 1) := fun hk =>
  not_rows_two_succ_right_N hR (hk2.trans hkl) hlt (rows_down_pres hR hkl hk2 hk)

end SuccTargetExclusion

/-! ### 2. Pure-Block Start Normalization & Dichotomy (All `level ≥ 1`) -/

section PureBlockStartNormalization

variable {rows : Rows} {level : ℕ}

/-- Helper: if `δ` is additively principal, `W < δ`, and `x < H₀` with `δ < H₀`,
then `W + x < H₀`. -/
private theorem add_lt_of_principal_lt' {δ W x H₀ : O}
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

private lemma strictMono_of_tblN_eq' {m : ℕ} {w u : Fin (m + 1) → O}
    (hw : StrictMono w)
    (heq : tblN rows level (m + 1) (RnSignedWallLemma.ext0 u) =
      tblN rows level (m + 1) (RnSignedWallLemma.ext0 w)) :
    StrictMono u := by
  intro i j hij
  have hle_eq := congrArg Prod.fst (congrFun (congrFun heq i) j)
  have hge_eq := congrArg Prod.fst (congrFun (congrFun heq j) i)
  simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
    decide_eq_decide] at hle_eq hge_eq
  have hle : u i ≤ u j := hle_eq.2 (hw hij).le
  have hnot : ¬ u j ≤ u i := fun h => (hw hij).not_ge (hge_eq.1 h)
  exact lt_of_le_not_ge hle hnot

/-- Shifting down a strictly increasing tuple `w` with `δ < w 0` by a `Min1 (rows 1) δ`
preserves strict monotonicity and the entire signed `level`-table `RealizesTbl`. -/
theorem realizesTbl_sub_min1 (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {δ : O} (hδ : Min1 (rows 1) δ) {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hw_mono : StrictMono w) (hδ_lt : δ < w ⟨0, Nat.zero_lt_succ m⟩) :
    StrictMono (fun i => w i - δ) ∧
      (RealizesTbl rows level m T (fun i => w i - δ) ↔ RealizesTbl rows level m T w) := by
  have hδ_lt_all : ∀ i : Fin (m + 1), δ < w i := fun i =>
    hδ_lt.trans_le (hw_mono.monotone (Fin.zero_le i))
  have hadd : ∀ i : Fin (m + 1), δ + (w i - δ) = w i := fun i =>
    Ordinal.add_sub_cancel_of_le (hδ_lt_all i).le
  have hpos : ∀ i : Fin (m + 1), 0 < w i - δ := by
    intro i
    by_contra h0
    have hEq : w i - δ = 0 := le_antisymm (le_of_not_gt h0) (zero_le : 0 ≤ w i - δ)
    have h1 := hadd i
    rw [hEq, add_zero] at h1
    exact (hδ_lt_all i).ne h1
  have hu_mono : StrictMono (fun i => w i - δ) := by
    intro i j hij
    have hlt : δ + (w i - δ) < δ + (w j - δ) := by
      rw [hadd i, hadd j]; exact hw_mono hij
    exact (add_lt_add_iff_left δ).mp hlt
  have hEq : tblN rows level (m + 1) (RnSignedWallLemma.ext0 (fun i => w i - δ)) =
      tblN rows level (m + 1) (RnSignedWallLemma.ext0 w) := by
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu_mono.le_iff_le.trans hw_mono.le_iff_le.symm)
    · funext r
      simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      refine decide_eq_decide.2 ?_
      rcases le_or_gt i j with hij | hji
      · have hle : w i - δ ≤ w j - δ := hu_mono.monotone hij
        have hshift := min1_shift_iff_N hR hl hδ (w j - δ) (w i - δ) (hpos i) hle
          (r.val + 1) (by omega) r.isLt
        rw [hadd i, hadd j] at hshift
        exact hshift.symm
      · refine iff_of_false ?_ ?_
        · intro hr
          exact (hu_mono hji).not_ge (rows_le_pres hR r.isLt hr)
        · intro hr
          exact (hw_mono hji).not_ge (rows_le_pres hR r.isLt hr)
  exact ⟨hu_mono, by simp only [RealizesTbl, hEq]⟩

/-- Stripping all points `< prevWallSup rows H₀` from any minimal signed table `(m, T, w)`
witnessing `IsLeastNonPosWall rows level H₀` produces a pure-block minimal signed table
`(m', T', w')` witnessing `H₀` with `m' ≤ m`, and **strictly `m' < m`** whenever
`w 0 < prevWallSup rows H₀`. -/
theorem leastNonPosWall_strip_below_sup
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hTmin : IsSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w)
    (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    ∃ (m' : ℕ) (T' : TblN level (m' + 1)) (w' : Fin (m' + 1) → O),
      m' ≤ m ∧
      (w ⟨0, Nat.zero_lt_succ m⟩ < prevWallSup rows H₀ → m' < m) ∧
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
  let T' : TblN level (m' + 1) := tblN rows level (m' + 1) (RnSignedWallLemma.ext0 w')
  have hw'_mono : StrictMono w' := fun i j hij =>
    hw_mono (show emb i < emb j by simp [emb]; exact hij)
  have hw'_real : RealizesTbl rows level m' T' w' := rfl
  have hw'_last : w' (Fin.last m') = H₀ := by
    have hemb : emb (Fin.last m') = Fin.last m := by ext; simp [emb, hpm']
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
    have hu_mono : StrictMono u := strictMono_of_tblN_eq' hw'_mono hu_real
    have hu_iff : ∀ (i j : Fin (m' + 1)) (r : Fin level),
        rows (r.val + 1) (u i) (u j) ↔ rows (r.val + 1) (w' i) (w' j) := by
      intro i j r
      have h := congrFun (congrArg Prod.snd (congrFun (congrFun hu_real i) j)) r
      simp only [T', tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt,
        ↓reduceDIte, decide_eq_decide] at h
      exact h
    by_cases hp0 : p = 0
    · have hm'_eq : m' = m := by omega
      let u0 : Fin (m + 1) → O := fun i => u ⟨i.val, by omega⟩
      have hu0_mono : StrictMono u0 := fun i j hij =>
        hu_mono (show (⟨i.val, by omega⟩ : Fin (m' + 1)) < ⟨j.val, by omega⟩ from hij)
      have hu0_real : RealizesTbl rows level m T u0 := by
        rw [← hw_real]
        funext i j
        refine Prod.ext ?_ ?_
        · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
          exact decide_eq_decide.2 (hu0_mono.le_iff_le.trans hw_mono.le_iff_le.symm)
        · funext r
          simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
          refine decide_eq_decide.2 ?_
          have hi : emb ⟨i.val, by omega⟩ = i := by ext; simp [emb, hp0]
          have hj : emb ⟨j.val, by omega⟩ = j := by ext; simp [emb, hp0]
          simpa [u0, w', hi, hj] using hu_iff ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ r
      have hle := hTmin.2 u0 hu0_real
      have hlast : u0 (Fin.last m) = u (Fin.last m') := by
        dsimp [u0]; congr 1; ext; simp [hm'_eq]
      rwa [hlast] at hle
    · have ha_lt : w ⟨p - 1, by omega⟩ < δ := hp_min (p - 1) (by omega) (by omega)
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
        · simp only [v, hi, hj, ↓reduceDIte]; exact hw_mono hij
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
        · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
          exact decide_eq_decide.2 (hv_mono.le_iff_le.trans hw_mono.le_iff_le.symm)
        · funext r
          simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
          refine decide_eq_decide.2 ?_
          by_cases hi : i.val < p <;> by_cases hj : j.val < p
          · simp only [v, hi, hj, ↓reduceDIte]
          · simp only [v, hi, hj, ↓reduceDIte]
            have hv_gt : W < (W + 1) + u ⟨j.val - p, by omega⟩ :=
              (Order.lt_succ W).trans_le le_self_add
            have hv_neg : ¬ rows (r.val + 1) (w i) ((W + 1) + u ⟨j.val - p, by omega⟩) :=
              hardWall_not_rows_pres hR hWW (by omega) r.isLt (hv_lt_W i hi).le hv_gt
            have hw_gt : W < w j :=
              hWδ.trans_le (hp_ge.trans (hw_mono.monotone (show (⟨p, hp_lt⟩ : Fin (m + 1)) ≤ j by
                change p ≤ j.val; omega)))
            have hw_neg : ¬ rows (r.val + 1) (w i) (w j) :=
              hardWall_not_rows_pres hR hWW (by omega) r.isLt (hv_lt_W i hi).le hw_gt
            exact iff_of_false hv_neg hw_neg
          · simp only [v, hi, hj, ↓reduceDIte]
            have hji : j < i := by change j.val < i.val; omega
            have hv_neg : ¬ rows (r.val + 1) ((W + 1) + u ⟨i.val - p, by omega⟩) (w j) := by
              intro hr
              exact not_lt_of_ge (rows_le_pres hR r.isLt hr)
                ((hv_lt_W j hj).trans ((Order.lt_succ W).trans_le le_self_add))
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
      exact not_lt_of_ge hH₀_le_v (add_lt_of_principal_lt' hδ_prin hW1_lt hδ_lt hlt)
  have hlt_of_w0 : w ⟨0, Nat.zero_lt_succ m⟩ < δ → m' < m := by
    intro hw0
    have hp_pos : 0 < p := by
      by_contra h0
      have hp0 : p = 0 := by omega
      have hge0 : δ ≤ w ⟨0, Nat.zero_lt_succ m⟩ := by
        have heq : (⟨p, hp_lt⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hp0
        rwa [heq] at hp_ge
      exact hw0.not_ge hge0
    have hm_pos : 0 < m := by
      have : 2 ≤ m := leastNonPosWall_pureBlock_size_ge_three hR hl hmin hTmin
      omega
    omega
  exact ⟨m', T', w', Nat.sub_le m p, hlt_of_w0, hT'_min, hw'_mono, hw'_real, hw'_last,
    hw'_ge, hw'_row1⟩

/-- **Unconditional start pinning in Case 1 (`H₀ - δ < δ`):**
If `IsLeastNonPosWall rows level H₀` with `δ := prevWallSup rows H₀` satisfies `H₀ - δ < δ`
(equivalently `δ + H₀ ≠ H₀`), then **every** pure-block minimal signed table `(m', T', w')`
witnessing `H₀` satisfies `w' 0 = δ` automatically. -/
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
  have hmin1 : Min1 (rows 1) δ :=
    min1_of_limit_walls hR (leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin)
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  by_contra hne
  have hlt : δ < w' ⟨0, Nat.zero_lt_succ m'⟩ :=
    lt_of_le_of_ne (hw'_ge ⟨0, Nat.zero_lt_succ m'⟩) (Ne.symm hne)
  have hu_real : RealizesTbl rows level m' T' (fun i => w' i - δ) :=
    (realizesTbl_sub_min1 hR hl hmin1 hw'_mono hlt).2.mpr hw'_real
  have hle : H₀ ≤ w' (Fin.last m') - δ := hT'.2 (fun i => w' i - δ) hu_real
  rw [hw'_last] at hle
  exact (hsub.trans hδ_lt).not_ge hle

private lemma mul_omega_le_of_add_eq_self {δ x : O} (hδ0 : 0 < δ) (hadd : δ + x = x) :
    δ * ω ≤ x := by
  have hcomm : ∀ k : ℕ, δ * (k : O) + δ = δ + δ * (k : O) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one]
      conv_lhs => rw [ih]
      rw [add_assoc]
  have hstep : ∀ n : ℕ, δ * (n : O) ≤ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : δ * ((n + 1 : ℕ) : O) = δ + δ * (n : O) := by
        rw [Nat.cast_succ, mul_add, mul_one, hcomm n]
      rw [h1, ← hadd]
      exact (add_le_add_iff_left δ).mpr ih
  have hN := Ordinal.isNormal_mul_right hδ0
  have hsup : δ * ω = ⨆ n : ℕ, δ * (n : O) := by
    rw [← Ordinal.iSup_natCast]
    exact hN.map_iSup ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩
  rw [hsup]
  exact ciSup_le hstep

/-- **Pure-block start normalization dichotomy (all `level ≥ 1`):**
For every `IsLeastNonPosWall rows level H₀` with `δ := prevWallSup rows H₀`, there exists a
pure-block minimal signed table `(m', T', w')` witnessing `H₀` (minimizing size `m'`, then
start `w' 0`) such that **either**:
- `w' 0 = δ`, **or**
- `δ * ω ≤ w' 0 ∧ δ + w' 0 = w' 0 ∧ δ + H₀ = H₀`. -/
theorem leastNonPosWall_exists_normalized_pureBlock_table
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    ∃ (m' : ℕ) (T' : TblN level (m' + 1)) (w' : Fin (m' + 1) → O),
      IsSignedMinOf rows level m' T' H₀ ∧
      StrictMono w' ∧
      RealizesTbl rows level m' T' w' ∧
      w' (Fin.last m') = H₀ ∧
      (∀ i : Fin (m' + 1), prevWallSup rows H₀ ≤ w' i) ∧
      (∀ i : Fin (m' + 1), rows 1 (prevWallSup rows H₀) (w' i)) ∧
      (w' ⟨0, Nat.zero_lt_succ m'⟩ = prevWallSup rows H₀ ∨
        (prevWallSup rows H₀ * ω ≤ w' ⟨0, Nat.zero_lt_succ m'⟩ ∧
         prevWallSup rows H₀ + w' ⟨0, Nat.zero_lt_succ m'⟩ = w' ⟨0, Nat.zero_lt_succ m'⟩ ∧
         prevWallSup rows H₀ + H₀ = H₀)) := by
  classical
  set δ := prevWallSup rows H₀
  have hlim : IsLimitOfHardWalls rows δ := leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin
  have hmin1 : Min1 (rows 1) δ := min1_of_limit_walls hR hlim
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  let PureSize : ℕ → Prop := fun m =>
    ∃ (T : TblN level (m + 1)) (w : Fin (m + 1) → O),
      IsSignedMinOf rows level m T H₀ ∧ StrictMono w ∧ RealizesTbl rows level m T w ∧
      w (Fin.last m) = H₀ ∧ (∀ i, δ ≤ w i) ∧ (∀ i, rows 1 δ (w i))
  have hex_size : ∃ m, PureSize m := by
    obtain ⟨m, T, w, h1, h2, h3, h4, h5, h6⟩ :=
      leastNonPosWall_exists_pureBlock_table hR hl hmin
    exact ⟨m, T, w, h1, h2, h3, h4, h5, h6⟩
  let m' : ℕ := Nat.find hex_size
  have hm'_spec : PureSize m' := Nat.find_spec hex_size
  have hm'_min : ∀ k < m', ¬ PureSize k := fun k hk => Nat.find_min hex_size hk
  let Starts : Set O := { s |
    ∃ (T : TblN level (m' + 1)) (w : Fin (m' + 1) → O),
      IsSignedMinOf rows level m' T H₀ ∧ StrictMono w ∧ RealizesTbl rows level m' T w ∧
      w (Fin.last m') = H₀ ∧ (∀ i, δ ≤ w i) ∧ (∀ i, rows 1 δ (w i)) ∧
      w ⟨0, Nat.zero_lt_succ m'⟩ = s }
  have hStarts_ne : Starts.Nonempty := by
    obtain ⟨T, w, h1, h2, h3, h4, h5, h6⟩ := hm'_spec
    exact ⟨w ⟨0, Nat.zero_lt_succ m'⟩, T, w, h1, h2, h3, h4, h5, h6, rfl⟩
  let s₀ : O := sInf Starts
  have hs₀_mem : s₀ ∈ Starts := csInf_mem hStarts_ne
  obtain ⟨T', w', hT', hw'_mono, hw'_real, hw'_last, hw'_ge, hw'_row1, hw'_start⟩ := hs₀_mem
  refine ⟨m', T', w', hT', hw'_mono, hw'_real, hw'_last, hw'_ge, hw'_row1, ?_⟩
  rcases eq_or_lt_of_le (hw'_ge ⟨0, Nat.zero_lt_succ m'⟩) with hEq | hlt
  · left; exact hEq.symm
  · right
    let u : Fin (m' + 1) → O := fun i => w' i - δ
    obtain ⟨hu_mono, hu_real_iff⟩ := realizesTbl_sub_min1 hR hl hmin1 hw'_mono hlt
    have hu_real : RealizesTbl rows level m' T' u := hu_real_iff.mpr hw'_real
    have hH₀_le_u : H₀ ≤ u (Fin.last m') := hT'.2 u hu_real
    have hu_last : u (Fin.last m') = H₀ :=
      le_antisymm (hw'_last ▸ Ordinal.sub_le_self _ δ) hH₀_le_u
    have hδH₀ : δ + H₀ = H₀ := by
      have h1 : δ + (H₀ - δ) = H₀ := Ordinal.add_sub_cancel_of_le hδ_lt.le
      have h2 : H₀ - δ = H₀ := by simpa [u, hw'_last] using hu_last
      rwa [h2] at h1
    have hu0_ge_δ : δ ≤ u ⟨0, Nat.zero_lt_succ m'⟩ := by
      by_contra hu0_lt
      push Not at hu0_lt
      obtain ⟨m'', T'', w'', _, hdrop, h1, h2, h3, h4, h5, h6⟩ :=
        leastNonPosWall_strip_below_sup hR hl hmin hT' hu_mono hu_real hu_last
      exact hm'_min m'' (hdrop hu0_lt) ⟨T'', w'', h1, h2, h3, h4, h5, h6⟩
    have hu_ge : ∀ i : Fin (m' + 1), δ ≤ u i := fun i =>
      hu0_ge_δ.trans (hu_mono.monotone (Fin.zero_le i))
    have hu_le : ∀ i : Fin (m' + 1), u i ≤ H₀ := fun i =>
      hu_last ▸ hu_mono.monotone (Fin.le_last i)
    have hu_row1 : ∀ i : Fin (m' + 1), rows 1 δ (u i) := fun i =>
      leastNonPosWall_rowOne_from_sup_le hR hl hmin (hu_ge i) (hu_le i)
    have hu0_mem : u ⟨0, Nat.zero_lt_succ m'⟩ ∈ Starts :=
      ⟨T', u, hT', hu_mono, hu_real, hu_last, hu_ge, hu_row1, rfl⟩
    have hs₀_le : s₀ ≤ u ⟨0, Nat.zero_lt_succ m'⟩ :=
      csInf_le ⟨0, fun _ _ => zero_le⟩ hu0_mem
    have hu0_eq : u ⟨0, Nat.zero_lt_succ m'⟩ = w' ⟨0, Nat.zero_lt_succ m'⟩ :=
      le_antisymm (Ordinal.sub_le_self _ δ) (hw'_start ▸ hs₀_le)
    have hδw0 : δ + w' ⟨0, Nat.zero_lt_succ m'⟩ = w' ⟨0, Nat.zero_lt_succ m'⟩ := by
      have h1 := Ordinal.add_sub_cancel_of_le hlt.le
      have h2 : w' ⟨0, Nat.zero_lt_succ m'⟩ - δ = w' ⟨0, Nat.zero_lt_succ m'⟩ := hu0_eq
      rwa [h2] at h1
    exact ⟨mul_omega_le_of_add_eq_self hlim.1 hδw0, hδw0, hδH₀⟩

end PureBlockStartNormalization

/-! ### 3. Unconditional `WALLS3` Remainder Lower Bound (`T ≤ H₀ - δ`) & Case-1 `size ≥ 4` -/

section Walls3RemainderLowerBound

/-- Every minimal signed table witnessing `IsLeastNonPosWall R 3 H₀` contains a strict `R 3`-edge
(otherwise `RnCarlson313.coord` realizes the exact same signed table strictly below `coreBound`,
forcing `H₀ < coreBound` and hence `H₀ ∈ PosMinSet R 3`). -/
theorem leastNonPosWall_three_has_row3_edge
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {m' : ℕ} {T' : TblN 3 (m' + 1)} {w' : Fin (m' + 1) → O}
    (hT' : IsSignedMinOf R 3 m' T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 m' T' w') :
    ∃ i j : Fin (m' + 1), i < j ∧ R 3 (w' i) (w' j) := by
  by_contra hno3
  push Not at hno3
  have hcb2 : coreBoundN 2 = coreBound := coreBoundN_two_eq_coreBound
  have hA2 : ∀ k, 1 ≤ k → k ≤ 2 → (· ≤ 3) k := fun k _ hk => by omega
  have hAgree : ∀ {y : O}, y < coreBound → ∀ k, 1 ≤ k → k ≤ 2 → ∀ x,
      R k x y ↔ RnCarlson313.rows k x y := by
    intro y hy k hk1 hk2 x
    have hy_le : y ≤ coreBoundN 2 := hcb2.symm ▸ hy.le
    have h1 := (all_row_coreAgreement_N hR (by decide : 1 ≤ 2) hA2 y hy_le k hk2 x).2
    have h2 := (all_row_coreAgreement_N RnWilken313.presents_rows (by decide : 1 ≤ 2)
      (fun _ _ h => h) y hy_le k hk2 x).2
    have h3 : RnWilken313.rows k x y ↔ RnCarlson313.rows k x y := by
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact (RnCoreConverse313.agreement x y hy).1
      · exact (RnCoreConverse313.agreement x y hy).2
    exact (h1.trans h2.symm).trans h3
  have hc3 : pattern 3 (inducedCode R 3 m' w') := induced_pattern hR hw'_mono
  let c : ℕ := inducedCode R 3 m' w'
  have hsz : size c = m' + 1 := induced_size
  have hc : pattern 2 c := ⟨hc3.1, fun k hk => hc3.2 k (by omega)⟩
  have hrel_c : ∀ i j : Fin (m' + 1), ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      (rel c k (Fin.cast hsz.symm i).val (Fin.cast hsz.symm j).val ↔ R k (w' i) (w' j)) := by
    intro i j k _ hk2
    simpa only [c, Fin.val_cast] using induced_edge hR hw'_mono (k := k) (by omega : k ≤ 3) i j
  let u : Fin (m' + 1) → O := fun i => RnCarlson313.coord c (Fin.cast hsz.symm i)
  have hu_mono : StrictMono u := fun i j hij =>
    (RnCarlson313.coord_covers hc).1 (show Fin.cast hsz.symm i < Fin.cast hsz.symm j from hij)
  have hu_lt : ∀ i, u i < coreBound := by
    intro i
    obtain ⟨⟨g, hg_cov, hg_top⟩, _⟩ := RnCarlson313.valueIs_value hc
    have hle : u i ≤ RnCarlson313.value c :=
      (RnCarlson313.coord_le hc hg_cov (Fin.cast hsz.symm i)).trans (hg_top.2 ⟨_, rfl⟩)
    exact hle.trans_lt (RnCarlson313.value_lt_coreBound c)
  have hu_real : RealizesTbl R 3 m' T' u := by
    rw [← hw'_real]
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu_mono.le_iff_le.trans hw'_mono.le_iff_le.symm)
    · funext r
      simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      apply decide_eq_decide.2
      fin_cases r
      · rw [hAgree (hu_lt j) 1 le_rfl (by decide) (u i)]
        have hex := (RnCarlson313.exact_rows hc (Fin.cast hsz.symm i) (Fin.cast hsz.symm j)).1
        exact hex.symm.trans (hrel_c i j 1 le_rfl (by decide))
      · rw [hAgree (hu_lt j) 2 (by decide) le_rfl (u i)]
        have hex := (RnCarlson313.exact_rows hc (Fin.cast hsz.symm i) (Fin.cast hsz.symm j)).2
        exact hex.symm.trans (hrel_c i j 2 (by decide) le_rfl)
      · rcases lt_trichotomy i j with hij | rfl | hji
        · refine iff_of_false ?_ (hno3 i j hij)
          intro hr3
          have hcore := no_proper_higher_row_le_coreBoundN hR (by decide : 1 ≤ 2) hA2 3
            (by decide) (by decide) (u i) (u j) (hu_mono hij) hr3
          rw [hcb2] at hcore
          exact (hu_lt j).not_gt hcore
        · exact iff_of_true (rows_refl_pres hR (by decide) le_rfl _)
            (rows_refl_pres hR (by decide) le_rfl _)
        · exact iff_of_false
            (fun h => (hu_mono hji).not_ge (rows_le_pres hR le_rfl h))
            (fun h => (hw'_mono hji).not_ge (rows_le_pres hR le_rfl h))
  have hH₀_lt : H₀ < coreBound := (hT'.2 u hu_real).trans_lt (hu_lt (Fin.last m'))
  have hH₀_core : H₀ ∈ IsoCoreN R 3 := Iio_coreBound_subset_isoCoreN (by decide) hR hH₀_lt
  exact hmin.2.1 (hardWall_mem_posMinSet_of_mem_isoCoreN hR (by decide) hmin.1 hH₀_core)

/-- **Unconditional `WALLS3` remainder lower bound (`T ≤ H₀ - prevWallSup R H₀`):**
In any pure `presents (· ≤ 3) false R`, if `T` is the first proper row-3 target
(`RowTargetsAbove R 3 T`, `a₀ < T`, `R 3 a₀ T`) and `H₀` is a least non-positive hard wall,
then `T ≤ H₀ - prevWallSup R H₀` (and hence `coreBound < T ≤ H₀ - prevWallSup R H₀` and
`prevWallSup R H₀ + T ≤ H₀`, ruling out the entire interval `(δ, δ + T)`). -/
theorem leastNonPosWall_three_remainder_ge_firstRow3Target
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr₀ : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    T ≤ H₀ - prevWallSup R H₀ ∧
    coreBound < H₀ - prevWallSup R H₀ ∧
    prevWallSup R H₀ + T ≤ H₀ := by
  set δ := prevWallSup R H₀
  have hl : 1 ≤ 3 := by decide
  have hcb_mul_lt_a : coreBound * ω < a₀ :=
    RnBeyondCore.coreBound_mul_omega_lt_third_source hR ha₀ hr₀
  have hcb_lt_T : coreBound < T := by
    have h1 : coreBound ≤ coreBound * ω := by
      simpa [mul_one] using mul_le_mul_right (le_of_lt Ordinal.one_lt_omega0) coreBound
    exact (h1.trans_lt hcb_mul_lt_a).trans ha₀
  have hTpos : 0 < T := (zero_le.trans_lt hcb_mul_lt_a).trans ha₀
  have hT_lt_δ : T < δ := by
    have hroot_ge := (walls3_counterexample_root_ge_mul_omega_pow_omega hR hT ha₀ hr₀ hmin).1
    rw [leastNonPosWall_root_eq_sup hR hl hmin] at hroot_ge
    have h1_lt : (1 : O) < ω ^ ω :=
      lt_of_lt_of_le Ordinal.one_lt_omega0 (Ordinal.left_le_opow ω Ordinal.omega0_pos)
    have hT_lt_mul : T < T * ω ^ ω := by
      simpa [mul_one] using (Ordinal.isNormal_mul_right hTpos).strictMono h1_lt
    exact hT_lt_mul.trans_le hroot_ge
  have hT_le_rem : T ≤ H₀ - δ := by
    by_contra hlt
    push Not at hlt
    have hsub_lt_δ : H₀ - δ < δ := hlt.trans hT_lt_δ
    obtain ⟨m', T', w', hT', hw'_mono, hw'_real, hw'_last, hw'_ge, _⟩ :=
      leastNonPosWall_exists_pureBlock_table hR hl hmin
    have hw'0 : w' ⟨0, Nat.zero_lt_succ m'⟩ = δ :=
      leastNonPosWall_pureBlock_start_eq_sup_of_sub_lt hR hl hmin hsub_lt_δ hT' hw'_mono
        hw'_real hw'_last hw'_ge
    have hmin1_δ : Min1 (R 1) δ :=
      min1_of_limit_walls hR (leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin)
    obtain ⟨i3, j3, hij3, hr3⟩ :=
      leastNonPosWall_three_has_row3_edge hR hmin hT' hw'_mono hw'_real
    have hi3_pos : 0 < i3.val := by
      by_contra h0
      have hi30 : i3 = ⟨0, Nat.zero_lt_succ m'⟩ := Fin.ext (by change i3.val = 0; omega)
      subst hi30
      rw [hw'0] at hr3
      exact min1_not_rows_ge_two_N hR hl hmin1_δ (by decide) le_rfl (hw'0 ▸ hw'_mono hij3) hr3
    have hδ_lt_wi : δ < w' i3 :=
      hw'0 ▸ hw'_mono (show (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)) < i3 from hi3_pos)
    have hδ_lt_wj : δ < w' j3 := hδ_lt_wi.trans (hw'_mono hij3)
    have hadd_i : δ + (w' i3 - δ) = w' i3 := Ordinal.add_sub_cancel_of_le hδ_lt_wi.le
    have hadd_j : δ + (w' j3 - δ) = w' j3 := Ordinal.add_sub_cancel_of_le hδ_lt_wj.le
    have hpos_i : 0 < w' i3 - δ := by
      by_contra h0
      have hEq : w' i3 - δ = 0 := le_antisymm (le_of_not_gt h0) (zero_le : 0 ≤ w' i3 - δ)
      rw [hEq, add_zero] at hadd_i
      exact hδ_lt_wi.ne hadd_i
    have hlt_sub : w' i3 - δ < w' j3 - δ := by
      have h1 : δ + (w' i3 - δ) < δ + (w' j3 - δ) := by
        rw [hadd_i, hadd_j]; exact hw'_mono hij3
      exact (add_lt_add_iff_left δ).mp h1
    have hr3_sub : R 3 (w' i3 - δ) (w' j3 - δ) := by
      rw [← hadd_i, ← hadd_j] at hr3
      exact (min1_shift_iff_N hR hl hmin1_δ (w' j3 - δ) (w' i3 - δ) hpos_i hlt_sub.le 3
        (by decide) le_rfl).mp hr3
    have hT_le_wj : T ≤ w' j3 - δ := hT (w' i3 - δ) (w' j3 - δ) hlt_sub hr3_sub
    have hwj_le_H₀ : w' j3 ≤ H₀ := hw'_last ▸ hw'_mono.monotone (Fin.le_last j3)
    have hsub_le : w' j3 - δ ≤ H₀ - δ := by
      have h1 : δ + (w' j3 - δ) ≤ δ + (H₀ - δ) := by
        rw [hadd_j, Ordinal.add_sub_cancel_of_le (leastNonPosWall_sup_lt hR hl hmin).le]
        exact hwj_le_H₀
      exact (add_le_add_iff_left δ).mp h1
    exact hlt.not_ge (hT_le_wj.trans hsub_le)
  have hadd_le : δ + T ≤ H₀ := by
    have h1 := (add_le_add_iff_left δ).mpr hT_le_rem
    rwa [Ordinal.add_sub_cancel_of_le (leastNonPosWall_sup_lt hR hl hmin).le] at h1
  exact ⟨hT_le_rem, hcb_lt_T.trans_le hT_le_rem, hadd_le⟩

/-- **Unconditional Case-1 3-point elimination (dropping the `w' 0 = δ` hypothesis):**
In pure `R_3`, if `IsLeastNonPosWall R 3 H₀` is in Case 1 (`H₀ - prevWallSup R H₀ < prevWallSup R H₀`),
then **every** pure-block minimal signed table `(m', T', w')` witnessing `H₀` has `3 ≤ m'`
(at least 4 points). -/
theorem leastNonPosWall_three_case1_size_ge_four
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    (hsub : H₀ - prevWallSup R H₀ < prevWallSup R H₀)
    {m' : ℕ} {T' : TblN 3 (m' + 1)} {w' : Fin (m' + 1) → O}
    (hT' : IsSignedMinOf R 3 m' T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 m' T' w')
    (hw'_last : w' (Fin.last m') = H₀)
    (hw'_ge : ∀ i : Fin (m' + 1), prevWallSup R H₀ ≤ w' i)
    (hw'_row1 : ∀ i : Fin (m' + 1), R 1 (prevWallSup R H₀) (w' i)) :
    3 ≤ m' := by
  have hl : 1 ≤ 3 := by decide
  have hw'0 : w' ⟨0, Nat.zero_lt_succ m'⟩ = prevWallSup R H₀ :=
    leastNonPosWall_pureBlock_start_eq_sup_of_sub_lt hR hl hmin hsub hT' hw'_mono
      hw'_real hw'_last hw'_ge
  have hge2 : 2 ≤ m' := leastNonPosWall_pureBlock_size_ge_three hR hl hmin hT'
  by_contra hlt3
  have hm2 : m' = 2 := by omega
  subst hm2
  have hmin1_δ : Min1 (R 1) (prevWallSup R H₀) :=
    min1_of_limit_walls hR (leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin)
  obtain ⟨i3, j3, hij3, hr3⟩ :=
    leastNonPosWall_three_has_row3_edge hR hmin hT' hw'_mono hw'_real
  have hi3_pos : 0 < i3.val := by
    by_contra h0
    have hi30 : i3 = ⟨0, by decide⟩ := Fin.ext (by change i3.val = 0; omega)
    subst hi30
    rw [hw'0] at hr3
    exact min1_not_rows_ge_two_N hR hl hmin1_δ (by decide) le_rfl (hw'0 ▸ hw'_mono hij3) hr3
  have hi3_1 : i3 = ⟨1, by decide⟩ :=
    Fin.ext (by change i3.val = 1; have := i3.isLt; have := j3.isLt; have : i3.val < j3.val := hij3; omega)
  have hj3_2 : j3 = ⟨2, by decide⟩ :=
    Fin.ext (by change j3.val = 2; have := i3.isLt; have := j3.isLt; have : i3.val < j3.val := hij3; omega)
  subst hi3_1; subst hj3_2
  -- Now `R 3 (w' 1) (w' 2)` holds, so all edges on `(1, 2)` are positive; replacing `u 0` by
  -- `root (R 1) (u 0)` in any strictly lower `posPart T'` witness realizes `T'`, contradiction.
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  let i0 : Fin 3 := ⟨0, by decide⟩
  let u' : Fin 3 → O := fun i => if i = i0 then root (R 1) (u i0) else u i
  have hroot_le : root (R 1) (u i0) ≤ u i0 := root_le (rowOneLaws_N hR hl) (u i0)
  have hroot_min1 : Min1 (R 1) (root (R 1) (u i0)) := root_min (rowOneLaws_N hR hl) (u i0)
  have hu'_mono : StrictMono u' := by
    intro i j hij
    by_cases hi : i = i0
    · subst hi
      have hj : j ≠ i0 := ne_of_gt hij
      simp only [u', ↓reduceIte, hj]
      exact hroot_le.trans_lt (hu_sat.1 hij)
    · have hj : j ≠ i0 := fun h => by subst h; exact (Fin.zero_le i).not_gt hij
      simp only [u', hi, hj, ↓reduceIte]
      exact hu_sat.1 hij
  have hu'_real : RealizesTbl R 3 2 T' u' := by
    rw [← hw'_real]
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu'_mono.le_iff_le.trans hw'_mono.le_iff_le.symm)
    · funext r
      simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      apply decide_eq_decide.2
      rcases lt_trichotomy i j with hij | rfl | hji
      · by_cases hi : i = i0
        · subst hi
          have hj : j ≠ i0 := ne_of_gt hij
          simp only [u', ↓reduceIte, hj]
          rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
          · have hr1 : r.val + 1 = 1 := by omega
            rw [hr1]
            have hT0j : (T' i0 j).2 ⟨0, hl⟩ = true :=
              leastNonPosWall_pureBlock_start_eq_sup_no_neg_row1 hl hw'_real hw'_row1 hw'0 j
            have hu_r1 : R 1 (u i0) (u j) := hu_sat.2 i0 j ⟨0, hl⟩ hT0j
            have hu'_r1 : R 1 (root (R 1) (u i0)) (u j) :=
              (rowOneLaws_N hR hl).trans (root_mem (rowOneLaws_N hR hl) (u i0)) hu_r1
            exact iff_of_true hu'_r1 (hw'0.symm ▸ hw'_row1 j)
          · have hr2 : 2 ≤ r.val + 1 := by omega
            have hnu' : ¬ R (r.val + 1) (root (R 1) (u i0)) (u j) :=
              min1_not_rows_ge_two_N hR hl hroot_min1 hr2 r.isLt
                (hroot_le.trans_lt (hu_sat.1 hij))
            have hnw' : ¬ R (r.val + 1) (w' i0) (w' j) := by
              rw [hw'0]
              exact min1_not_rows_ge_two_N hR hl hmin1_δ hr2 r.isLt (hw'0 ▸ hw'_mono hij)
            exact iff_of_false hnu' hnw'
        · have hi_ne0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          have hi1 : i = ⟨1, by decide⟩ :=
            Fin.ext (by have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega)
          have hj2 : j = ⟨2, by decide⟩ :=
            Fin.ext (by have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega)
          subst hi1; subst hj2
          have h10 : (⟨1, by decide⟩ : Fin 3) ≠ i0 := by decide
          have h20 : (⟨2, by decide⟩ : Fin 3) ≠ i0 := by decide
          simp only [u', h10, h20, ↓reduceIte]
          have hwr : R (r.val + 1) (w' ⟨1, by decide⟩) (w' ⟨2, by decide⟩) :=
            rows_down_pres hR le_rfl r.isLt hr3
          have hT12 : (T' ⟨1, by decide⟩ ⟨2, by decide⟩).2 r = true := by
            have hEq := congrFun (congrArg Prod.snd
              (congrFun (congrFun hw'_real ⟨1, by decide⟩) ⟨2, by decide⟩)) r
            simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign] at hEq
            rw [← hEq, decide_eq_true_eq]
            exact hwr
          exact iff_of_true (hu_sat.2 ⟨1, by decide⟩ ⟨2, by decide⟩ r hT12) hwr
      · exact iff_of_true (rows_refl_pres hR (by omega) r.isLt _)
          (rows_refl_pres hR (by omega) r.isLt _)
      · exact iff_of_false
          (fun h => (hu'_mono hji).not_ge (rows_le_pres hR r.isLt h))
          (fun h => (hw'_mono hji).not_ge (rows_le_pres hR r.isLt h))
  have hle : H₀ ≤ u' (Fin.last 2) := hT'.2 u' hu'_real
  have hlast : u' (Fin.last 2) = u (Fin.last 2) := by simp [u', i0]
  rw [hlast] at hle
  exact hu_lt.not_ge hle

end Walls3RemainderLowerBound

/-! ### 4. Unconditional Case-2 3-Point Table Eliminations (Without `w' 0 = δ`) -/

section ThreePointCase2Eliminations

/-- Helper: characterizing `RealizesTbl` equality on strictly increasing 3-point tuples. -/
private lemma realizesTbl_three_of_pairs {R : Rows} (hR : presents (· ≤ 3) false R)
    {T' : TblN 3 3} {w' u : Fin 3 → O}
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w') (hu_mono : StrictMono u)
    (h01 : ∀ r : Fin 3, R (r.val + 1) (u 0) (u 1) ↔ R (r.val + 1) (w' 0) (w' 1))
    (h02 : ∀ r : Fin 3, R (r.val + 1) (u 0) (u 2) ↔ R (r.val + 1) (w' 0) (w' 2))
    (h12 : ∀ r : Fin 3, R (r.val + 1) (u 1) (u 2) ↔ R (r.val + 1) (w' 1) (w' 2)) :
    RealizesTbl R 3 2 T' u := by
  rw [← hw'_real]
  funext i j
  refine Prod.ext ?_ ?_
  · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
    exact decide_eq_decide.2 (hu_mono.le_iff_le.trans hw'_mono.le_iff_le.symm)
  · funext r
    simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
    apply decide_eq_decide.2
    fin_cases i <;> fin_cases j
    · exact iff_of_true (rows_refl_pres hR (by omega) r.isLt _) (rows_refl_pres hR (by omega) r.isLt _)
    · exact h01 r
    · exact h02 r
    · exact iff_of_false
        (fun h => (hu_mono (by decide : (0 : Fin 3) < 1)).not_ge (rows_le_pres hR r.isLt h))
        (fun h => (hw'_mono (by decide : (0 : Fin 3) < 1)).not_ge (rows_le_pres hR r.isLt h))
    · exact iff_of_true (rows_refl_pres hR (by omega) r.isLt _) (rows_refl_pres hR (by omega) r.isLt _)
    · exact h12 r
    · exact iff_of_false
        (fun h => (hu_mono (by decide : (0 : Fin 3) < 2)).not_ge (rows_le_pres hR r.isLt h))
        (fun h => (hw'_mono (by decide : (0 : Fin 3) < 2)).not_ge (rows_le_pres hR r.isLt h))
    · exact iff_of_false
        (fun h => (hu_mono (by decide : (1 : Fin 3) < 2)).not_ge (rows_le_pres hR r.isLt h))
        (fun h => (hw'_mono (by decide : (1 : Fin 3) < 2)).not_ge (rows_le_pres hR r.isLt h))
    · exact iff_of_true (rows_refl_pres hR (by omega) r.isLt _) (rows_refl_pres hR (by omega) r.isLt _)

/-- **Unconditional 3-point elimination (`R 3 (0, 2)`, `¬ R 2 (0, 1)`, `¬ R 1 (1, 2)`):**
Even without assuming `w' 0 = prevWallSup R H₀`, no 3-point signed table with `R 3 (w' 0) (w' 2)`,
`¬ R 2 (w' 0) (w' 1)`, and `¬ R 1 (w' 1) (w' 2)` can witness `IsLeastNonPosWall R 3 H₀`:
it is realized at top `T < H₀` by `(a₀, a₀ + 1, T)`. -/
theorem leastNonPosWall_three_no_3pt_R3_02_R1_01_only
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr₀ : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 2 T' w')
    (h02 : R 3 (w' 0) (w' 2))
    (hn2_01 : ¬ R 2 (w' 0) (w' 1))
    (hn1_12 : ¬ R 1 (w' 1) (w' 2)) : False := by
  have hl : 1 ≤ 3 := by decide
  -- Direct proof of `a₀ + 1 < T`: if `T = a₀ + 1`, then `not_rows_ge_two_succ_right_N` contradicts `hr₀`.
  have ha1_lt_T : a₀ + 1 < T := by
    rcases lt_or_eq_of_le (Order.add_one_le_of_lt ha₀) with hlt | hEq
    · exact hlt
    · exfalso
      rw [← hEq] at hr₀
      exact not_rows_ge_two_succ_right_N hR (by decide : 2 ≤ 3) le_rfl (Order.lt_succ a₀) hr₀
  let u : Fin 3 → O := fun i => if i.val = 0 then a₀ else if i.val = 1 then a₀ + 1 else T
  have hu_mono : StrictMono u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢
    · exact ha₀
    · exact ha1_lt_T
  have hw_r1_01 : R 1 (w' 0) (w' 1) :=
    (rowOneLaws_N hR hl).between (rows_down_pres hR le_rfl (by decide) h02)
      (hw'_mono (by decide : (0 : Fin 3) < 1)).le (hw'_mono (by decide : (1 : Fin 3) < 2)).le
  have hu_r1_01 : R 1 a₀ (a₀ + 1) :=
    (rowOneLaws_N hR hl).between (rows_down_pres hR le_rfl (by decide) hr₀)
      (Order.lt_succ a₀).le ha1_lt_T.le
  have hu_real : RealizesTbl R 3 2 T' u := by
    refine realizesTbl_three_of_pairs hR hw'_mono hw'_real hu_mono ?_ ?_ ?_
    · intro r
      fin_cases r
      · exact iff_of_true hu_r1_01 hw_r1_01
      · exact iff_of_false
          (not_rows_ge_two_succ_right_N hR le_rfl (by decide) (Order.lt_succ a₀)) hn2_01
      · exact iff_of_false
          (not_rows_ge_two_succ_right_N hR (by decide) le_rfl (Order.lt_succ a₀))
          (fun h3 => hn2_01 (rows_down_pres hR le_rfl (by decide) h3))
    · intro r
      exact iff_of_true (rows_down_pres hR le_rfl r.isLt hr₀) (rows_down_pres hR le_rfl r.isLt h02)
    · intro r
      exact iff_of_false
        (not_rows_succ_left_N hR hl (by omega) r.isLt ha1_lt_T)
        (fun hr => hn1_12 (rows_down_pres hR r.isLt (by omega) hr))
  have hH₀_le_T : H₀ ≤ T := by
    have h := hT'.2 u hu_real
    simpa [u] using h
  have hT_pos : T ∈ PosMinSet R 3 := first_proper_rowN_is_positive hl hT ha₀ hr₀
  have hT_lt_H₀ : T < H₀ := by
    have hcb_mul_lt_a := RnBeyondCore.coreBound_mul_omega_lt_third_source hR ha₀ hr₀
    have hT0 : 0 < T := (zero_le.trans_lt hcb_mul_lt_a).trans ha₀
    have hroot := walls3_counterexample_root_ge_mul_omega_pow_omega hR hT ha₀ hr₀ hmin
    have h1_lt : (1 : O) < ω ^ ω :=
      lt_of_lt_of_le Ordinal.one_lt_omega0 (Ordinal.left_le_opow ω Ordinal.omega0_pos)
    have hT_lt_mul : T < T * ω ^ ω := by
      simpa [mul_one] using (Ordinal.isNormal_mul_right hT0).strictMono h1_lt
    exact (hT_lt_mul.trans_le hroot.1).trans hroot.2
  exact hT_lt_H₀.not_ge hH₀_le_T

/-- **Unconditional 3-point elimination (`R 3 (0, 1)`, `¬ R 1 (0, 2)`, `¬ R 1 (1, 2)`):**
Even without assuming `w' 0 = prevWallSup R H₀`, no 3-point signed table with `R 3 (w' 0) (w' 1)`,
`¬ R 1 (w' 0) (w' 2)`, and `¬ R 1 (w' 1) (w' 2)` can witness `IsLeastNonPosWall R 3 H₀`:
it is realized at top `T + 1 < H₀` by `(a₀, T, T + 1)`. -/
theorem leastNonPosWall_three_no_3pt_R3_01_isolated_top
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha₀ : a₀ < T) (hr₀ : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 2 T' w')
    (h01 : R 3 (w' 0) (w' 1))
    (hn1_02 : ¬ R 1 (w' 0) (w' 2))
    (hn1_12 : ¬ R 1 (w' 1) (w' 2)) : False := by
  have hl : 1 ≤ 3 := by decide
  have hTW : HardWall R T :=
    signedMinSet_subset_hardWall hR hl
      (posMinSet_subset_signedMinSet R 3 (first_proper_rowN_is_positive hl hT ha₀ hr₀))
  let u : Fin 3 → O := fun i => if i.val = 0 then a₀ else if i.val = 1 then T else T + 1
  have hu_mono : StrictMono u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢
    · exact ha₀
    · exact ha₀.le
  have hu_real : RealizesTbl R 3 2 T' u := by
    refine realizesTbl_three_of_pairs hR hw'_mono hw'_real hu_mono ?_ ?_ ?_
    · intro r
      exact iff_of_true (rows_down_pres hR le_rfl r.isLt hr₀) (rows_down_pres hR le_rfl r.isLt h01)
    · intro r
      exact iff_of_false
        (hardWall_not_rows_pres hR hTW (by omega) r.isLt ha₀.le (Order.lt_succ T))
        (fun hr => hn1_02 (rows_down_pres hR r.isLt (by omega) hr))
    · intro r
      exact iff_of_false
        (hardWall_not_rows_pres hR hTW (by omega) r.isLt le_rfl (Order.lt_succ T))
        (fun hr => hn1_12 (rows_down_pres hR r.isLt (by omega) hr))
  have hH₀_le_T1 : H₀ ≤ T + 1 := by
    have h := hT'.2 u hu_real
    simpa [u] using h
  have hT1_lt_H₀ : T + 1 < H₀ := by
    have hcb_mul_lt_a := RnBeyondCore.coreBound_mul_omega_lt_third_source hR ha₀ hr₀
    have hT0 : 0 < T := (zero_le.trans_lt hcb_mul_lt_a).trans ha₀
    have hroot := walls3_counterexample_root_ge_mul_omega_pow_omega hR hT ha₀ hr₀ hmin
    have h2_lt : (2 : O) < ω ^ ω :=
      lt_of_lt_of_le (Ordinal.natCast_lt_omega0 2) (Ordinal.left_le_opow ω Ordinal.omega0_pos)
    have hT1_le_2T : T + 1 ≤ T * 2 := by
      have h1_le_T : (1 : O) ≤ T := Order.one_le_iff_pos.mpr hT0
      have h2eq : T * (2 : O) = T + T := by
        rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
      rw [h2eq]
      exact (add_le_add_iff_left T).mpr h1_le_T
    have h2T_lt : T * 2 < T * ω ^ ω := (Ordinal.isNormal_mul_right hT0).strictMono h2_lt
    exact ((hT1_le_2T.trans_lt h2T_lt).trans_le hroot.1).trans hroot.2
  exact hT1_lt_H₀.not_ge hH₀_le_T1

end ThreePointCase2Eliminations

/-! ### 5. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmegaSqPlusOmegaPlus1 : NONote :=
  ⟨ONote.oadd nTwo.val 1 nOmegaPlus1.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaPlusOmegaPlus1 : NONote :=
  ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩

/-- Below `ε₀`, row 1 reaches successor ordinals (`R₁(ω, ω + 1)` holds, contrasting with
`not_rows_ge_two_succ_right_N` for `k ≥ 2`), while `ω + 1` and `ω² + ω + 1` are hard walls,
and `ω^ω` reaches `ω^ω + ω + 1` whereas `ω²` does not reach `ω² + ω + 1`. -/
theorem r1calc_succ_and_remainder_checks :
    endpoint nOmega.val = nOmegaPlus1.val ∧
    endpoint nOmegaPlus1.val = nOmegaPlus1.val ∧
    intervalCheck nOmega nOmegaPlus1 = true ∧
    endpoint nOmegaSqPlusOmegaPlus1.val = nOmegaSqPlusOmegaPlus1.val ∧
    intervalCheck nOmegaSq nOmegaSqPlusOmegaPlus1 = false ∧
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaPlusOmegaPlus1.val ∧
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOmegaPlus1 = true := by decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3PureBlockStartRemainder

#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.not_rows_two_succ_right_N
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.not_rows_ge_two_succ_right_N
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.realizesTbl_sub_min1
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.leastNonPosWall_strip_below_sup
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.leastNonPosWall_pureBlock_start_eq_sup_of_sub_lt
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.leastNonPosWall_exists_normalized_pureBlock_table
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.leastNonPosWall_three_has_row3_edge
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.leastNonPosWall_three_remainder_ge_firstRow3Target
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.leastNonPosWall_three_case1_size_ge_four
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.leastNonPosWall_three_no_3pt_R3_02_R1_01_only
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.leastNonPosWall_three_no_3pt_R3_01_isolated_top
#print axioms LogicUnity.CrossRepo.Walls3PureBlockStartRemainder.r1calc_succ_and_remainder_checks
