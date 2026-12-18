import LogicUnity.CrossRepo.Walls3PureBlockReduction
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import LogicUnity.CrossRepo.Walls3IsominimalCore
import LogicUnity.CrossRepo.R3FirstLaws
import R1Calculator.Correctness

/-!
# WALLS3: Complete Unconditional Elimination of All 3-Point Signed Tables (`size ≥ 4`) and All 4-Point Pure-Block Signed Tables (`size ≥ 5`) at `IsLeastNonPosWall R 3 H₀`

Target: `ROADMAP.md` Queue 2 — `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (sorry-free, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only;
compiles directly against the repository without inbox dependencies):

1. **Three new general pure-`R_n` / pure-`R_3` reflection & closure laws:**
   - `not_rowTwo_of_least_rowTarget_rowOne`: In pure `presents (· ≤ lvl) false rows` (`2 ≤ lvl`,
     `1 ≤ k ≤ lvl`), if `a < b < c`, `rows k a b`, `rows 1 b c`, and no `x ∈ (a, b)` satisfies
     `rows k a x ∧ rows 1 x c`, then `¬ rows 2 b c` (by `Σ_2`-reflection on `blocks = [1, 1]`).
   - `rowTwo_of_cofinal_rowTwo`: In pure `presents (· ≤ lvl) false rows` (`2 ≤ lvl`), `rows 2` is
     right-closed under strictly cofinal `rows 2`-targets: if `x < c` and
     `∀ y < c, ∃ z, y < z ∧ z < c ∧ rows 2 x z`, then `rows 2 x c`.
   - `not_rowThree_of_least_rowTarget_rowTwo`: In pure `R_3`, if `a < b < c`, `R 3 a b`, `R 2 b c`,
     and no `x ∈ (a, b)` satisfies `R 3 a x ∧ R 2 x c`, then `¬ R 3 b c` (by `Σ_3`-reflection on
     `blocks = [1, 1, 1]` + `rowTwo_of_cofinal_rowTwo`).
2. **Unconditional elimination of all 4 previously surviving profiles** `(3,1,0)`, `(3,3,1)`,
   `(3,2,1)`, and `(3,3,2)` — without `IsSuccLimit H₀` and without an external `(a₀, T)` hypothesis —
   for both arbitrary 3-point signed minimal tables and 4-point pure-block signed minimal tables.
3. **Complete 64 → 0 elimination & unconditional size lower bounds:**
   - `no_threePoint_leastNonPosWall_three` & `leastNonPosWall_three_size_ge_four`:
     No 3-point signed minimal table can witness `IsLeastNonPosWall R 3 H₀`; every minimal signed
     table witnessing `IsLeastNonPosWall R 3 H₀` has `3 ≤ m'` (size ≥ 4).
   - `no_fourPoint_pureBlock_leastNonPosWall_three` & `leastNonPosWall_three_pureBlock_size_ge_five`:
     No 4-point pure-block signed minimal table starting at `prevWallSup R H₀` can witness
     `IsLeastNonPosWall R 3 H₀`; every such pure-block table has `4 ≤ m'` (size ≥ 5).
4. **`R1Calculator` `< ε₀` verification (`by decide`)** illustrating the `R_1` limit/betweenness
   properties used in the `Σ_2` reflection step.
-/

namespace LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.R3FirstReduct
open LogicUnity.CrossRepo.R3FirstLaws
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking (not_rowTwo_of_min1)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_mul_omega_lt_third_source)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3PureBlockReduction
open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
open LogicUnity.CrossRepo.Walls3IsominimalCore
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Basic Pure-`R_n` Wrappers & General Reflection / Closure Laws -/

section GeneralLaws

private lemma rows_le_p {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) {k : ℕ} (hk : k ≤ lvl) {a b : O}
    (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_p {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ lvl) (a : O) :
    rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma rows_trans_p {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) {k : ℕ} (_hk1 : 1 ≤ k) (hkl : k ≤ lvl)
    {a b c : O} (h1 : rows k a b) (h2 : rows k b c) : rows k a c :=
  Proofs.N61.presented_row_trans hR hkl h1 h2

private lemma rows_down_p {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) {i j : ℕ} (_hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ lvl)
    {a b : O} (h : rows j a b) : rows i a b :=
  Proofs.N61.presented_row_down hR (hij.trans hj) hj hij h

private lemma rows_between1_p {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hl : 1 ≤ lvl)
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (hac : rows 1 a c) : rows 1 a b :=
  Proofs.N61.rowOne_between hR hl hab hbc hac

private lemma not_succLimit_add_one (y : O) : ¬ Order.IsSuccLimit (y + 1) :=
  fun h => lt_irrefl (y + 1) (by simpa [Order.succ_eq_add_one] using h.succ_lt (lt_add_one y))

private lemma wf_not_lt_min {S : Set O} (hSne : S.Nonempty) {x : O} (hx : x ∈ S) :
    ¬ x < WellFounded.min wellFounded_lt S hSne :=
  WellFounded.not_lt_min wellFounded_lt S hx

theorem not_rows_ge_two_succ_right_N {rows : Rows} {lvl k : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hk2 : 2 ≤ k) (hkl : k ≤ lvl)
    {a y : O} (h : a < y + 1) : ¬ rows k a (y + 1) := by
  intro hr
  exact not_succLimit_add_one y (Proofs.N61.strict_higher_row_target_isLimit hR hk2 hkl h hr)

theorem not_rowOne_succ_left_N {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hl : 1 ≤ lvl)
    {a b : O} (hab : a + 1 < b) : ¬ rows 1 (a + 1) b := by
  intro hr
  exact not_succLimit_add_one a (Proofs.N61.strict_row_source_isLimit hR one_pos hl hab hr)

theorem rowOne_limit_right {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hl : 1 ≤ lvl)
    {a c : O} (hac : a < c) (hlim : Order.IsSuccLimit c)
    (hbelow : ∀ d, a ≤ d → d < c → rows 1 a d) : rows 1 a c :=
  Proofs.N61.rowOne_right_at_limit hR hl hac (fun _ hp => hlim.isSuccPrelimit.lt_iff_exists_lt.mp hp)
    hbelow

/-- `Σ_1` matrix encoding `v 0 < w 0 ∧ rows k (v 0) (w 0)` (negated for `sigma` `[1]`). -/
def rowTargetMatrix (k : ℕ) : Matrix :=
  .neg (.conj (.neg (.le 0 1)) (.row k 1 0))

theorem not_rowOne_of_least_rowTarget_N {rows : Rows} {lvl k : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hk1 : 1 ≤ k) (hkl : k ≤ lvl)
    {a y b : O} (hay : a < y) (hyb : y < b) (hry : rows k a y)
    (hleast : ∀ z, a < z → z < y → ¬ rows k a z) :
    ¬ rows 1 y b := by
  intro h1yb
  have hl : 1 ≤ lvl := hk1.trans hkl
  have hspec := ((hR.2 1 one_pos hl y b).mp h1yb).2 [1] (by simp) 1 (rowTargetMatrix k)
    (by simp [rowTargetMatrix, Matrix.inScope]) (fun _ => a) (fun _ _ => hay)
  have hB : sigma rows (· ≤ lvl) false b (rowTargetMatrix k) [1] (fun _ => a) := by
    refine ⟨fun _ => y, fun _ => hyb, ?_⟩
    simp [sigma, rowTargetMatrix, Matrix.eval, not_le]
    exact ⟨hay, hkl, hry⟩
  obtain ⟨w, hw, hsat⟩ := hspec.mpr hB
  simp [sigma, rowTargetMatrix, Matrix.eval, not_le] at hsat
  exact hleast (w 0) hsat.1 (hw 0) hsat.2.2

theorem not_rowThree_of_least_rowTwo_above {R : Rows} (hR : presents (· ≤ 3) false R)
    {a x y : O} (hax : a < x) (hxy : x < y)
    (hleast : ∀ z, x < z → z < y → ¬ R 2 a z) :
    ¬ R 3 a y := by
  intro h3ay
  have h2ay : R 2 a y := rows_down_p hR (by decide) (by decide) (by decide) h3ay
  obtain ⟨z, hxz, hzy, h1zy⟩ :=
    third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) (hax.trans hxy) h3ay x hxy
  have h2az : R 2 a z :=
    row_succ_respects (i := 1) hR one_pos (by decide) (by decide) (hax.trans hxz).le h2ay h1zy
  exact hleast z hxz hzy h2az

theorem not_rowThree_of_least_rowTwo_mid {R : Rows} (hR : presents (· ≤ 3) false R)
    {a x y : O} (hax : a < x) (hxy : x < y) (h2xy : R 2 x y)
    (hleast : ∀ z, x < z → z < y → ¬ R 2 x z) :
    ¬ R 3 a y := by
  intro h3ay
  obtain ⟨z, hxz, hzy, h1zy⟩ :=
    third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) (hax.trans hxy) h3ay x hxy
  have h2xz : R 2 x z :=
    row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hxz.le h2xy h1zy
  exact hleast z hxz hzy h2xz

/-- `Σ_2` matrix (for `blocks = [1, 1]`, variables `0 = y`, `1 = x`, `2 = a`) encoding:
`a < x ∧ rows k a x ∧ (x ≤ y → rows 1 x y)`. -/
def sigma2RowTargetRowOneMatrix (k : ℕ) : Matrix :=
  .conj (.conj (.neg (.le 1 2)) (.row k 2 1))
        (.neg (.conj (.le 1 0) (.neg (.row 1 1 0))))

/-- **NEW `Σ_2`-reflection barrier (`not_rowTwo_of_least_rowTarget_rowOne`):**
In any pure `presents (· ≤ lvl) false rows` (`2 ≤ lvl`, `1 ≤ k ≤ lvl`), if `a < b < c`,
`rows k a b`, `rows 1 b c`, and no `x ∈ (a, b)` satisfies `rows k a x ∧ rows 1 x c`,
then `¬ rows 2 b c`. -/
theorem not_rowTwo_of_least_rowTarget_rowOne {rows : Rows} {lvl k : ℕ}
    (hR : presents (· ≤ lvl) false rows) (h2l : 2 ≤ lvl) (_hk1 : 1 ≤ k) (hkl : k ≤ lvl)
    {a b c : O} (hab : a < b) (hbc : b < c) (hkb : rows k a b) (h1bc : rows 1 b c)
    (hleast : ∀ x, a < x → x < b → rows k a x → ¬ rows 1 x c) :
    ¬ rows 2 b c := by
  intro h2bc
  have hl : 1 ≤ lvl := le_trans (by decide) h2l
  have hspec := ((hR.2 2 (by decide) h2l b c).mp h2bc).2 [1, 1] (by simp) 1
    (sigma2RowTargetRowOneMatrix k) (by simp [sigma2RowTargetRowOneMatrix, Matrix.inScope])
    (fun _ => a) (fun _ _ => hab)
  have hC : sigma rows (· ≤ lvl) false c (sigma2RowTargetRowOneMatrix k) [1, 1] (fun _ => a) := by
    refine ⟨fun _ => b, fun _ => hbc, ?_⟩
    rintro ⟨y, hyc, hnot⟩
    apply hnot
    simp only [sigma, sigma2RowTargetRowOneMatrix, Matrix.eval, not_le]
    refine ⟨⟨hab, hkl, hkb⟩, ?_⟩
    rintro ⟨hby, hnot1⟩
    exact hnot1 ⟨hl, rows_between1_p hR hl hby (hyc 0).le h1bc⟩
  obtain ⟨x, hxb, hall⟩ := hspec.mpr hC
  have h0b : (0 : O) < b := (zero_le : (0 : O) ≤ a).trans_lt hab
  have hAt : ∀ y < b, a < x 0 ∧ rows k a (x 0) ∧ (x 0 ≤ y → rows 1 (x 0) y) := by
    intro y hyb
    have hneg : ¬ ¬ (sigma2RowTargetRowOneMatrix k).eval rows (· ≤ lvl) false
        (fun i => if h : i < 1 then y else if h' : i - 1 < 1 then x ⟨i - 1, h'⟩ else a) := by
      intro hfalse
      exact hall ⟨fun _ => y, fun _ => hyb, hfalse⟩
    push Not at hneg
    simp only [sigma2RowTargetRowOneMatrix, Matrix.eval, not_le] at hneg
    refine ⟨hneg.1.1, hneg.1.2.2, fun hxy => ?_⟩
    by_contra hnot1
    exact hneg.2 ⟨hxy, fun h => hnot1 h.2⟩
  have hx_info := hAt 0 h0b
  have hlim_b : Order.IsSuccLimit b :=
    Proofs.N61.strict_row_source_isLimit hR (by decide) h2l hbc h2bc
  have h1_xb : rows 1 (x 0) b :=
    rowOne_limit_right hR hl (hxb 0) hlim_b (fun y hxy hyb => (hAt y hyb).2.2 hxy)
  have h1_xc : rows 1 (x 0) c := rows_trans_p hR le_rfl hl h1_xb h1bc
  exact hleast (x 0) hx_info.1 (hxb 0) hx_info.2.1 h1_xc

/-- Helper: finite supremum of `a : Fin k → O` is strictly below `c` whenever `0 < c` and
`∀ i, a i < c`. -/
private lemma fin_tuple_lt_exists_bound {k : ℕ} {c : O} (hc : 0 < c)
    (a : Fin k → O) (ha : ∀ i, a i < c) : ∃ y < c, ∀ i, a i ≤ y := by
  refine ⟨Finset.univ.sup a, ?_, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  rw [Finset.sup_lt_iff hc]
  intro i _
  exact ha i

/-- **NEW Right-closure of `rows 2` under strictly cofinal `rows 2`-targets (`rowTwo_of_cofinal_rowTwo`):**
In any pure `presents (· ≤ lvl) false rows` (`2 ≤ lvl`), if `x < c` and for every `y < c` there is
`z` with `y < z < c` and `rows 2 x z`, then `rows 2 x c`. -/
theorem rowTwo_of_cofinal_rowTwo {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (h2l : 2 ≤ lvl)
    {x c : O} (hxc : x < c)
    (hcof : ∀ y < c, ∃ z, y < z ∧ z < c ∧ rows 2 x z) :
    rows 2 x c := by
  have hc0 : (0 : O) < c := (zero_le : (0 : O) ≤ x).trans_lt hxc
  rw [hR.2 2 (by decide) h2l x c]
  refine ⟨hxc.le, ?_⟩
  intro blocks hblen n p hscope v hv
  match blocks with
  | [] =>
    simp [sigma]
  | [k₁] =>
    constructor
    · rintro ⟨a, ha, hsat⟩
      exact ⟨a, fun i => (ha i).trans hxc, hsat⟩
    · rintro ⟨a, ha, hsat⟩
      obtain ⟨y, hyc, hay⟩ := fin_tuple_lt_exists_bound hc0 a ha
      obtain ⟨z, hyz, hzc, h2xz⟩ := hcof y hyc
      have hZ : sigma rows (· ≤ lvl) false z p [k₁] v :=
        ⟨a, fun i => (hay i).trans_lt hyz, hsat⟩
      exact (((hR.2 2 (by decide) h2l x z).mp h2xz).2 [k₁] hblen n p hscope v hv).mpr hZ
  | [k₁, k₂] =>
    constructor
    · rintro ⟨a, ha, hnot⟩
      refine ⟨a, fun i => (ha i).trans hxc, ?_⟩
      rintro ⟨b, hb, hsat⟩
      obtain ⟨y, hyc, hby⟩ := fin_tuple_lt_exists_bound hc0 b hb
      obtain ⟨z, hyz, hzc, h2xz⟩ := hcof y hyc
      let v' : ℕ → O := fun i => if h : i < k₁ then a ⟨i, h⟩ else v (i - k₁)
      have hv' : ∀ i < k₁ + n, v' i < x := by
        intro i hi
        by_cases h : i < k₁
        · simp [v', h, ha ⟨i, h⟩]
        · simp [v', h]
          exact hv (i - k₁) (by omega)
      have hscope' : p.inScope ([k₂].sum + (k₁ + n)) := by
        have heq : [k₂].sum + (k₁ + n) = [k₁, k₂].sum + n := by simp; omega
        rw [heq]; exact hscope
      have hZ : sigma rows (· ≤ lvl) false z p [k₂] v' :=
        ⟨b, fun j => (hby j).trans_lt hyz, hsat⟩
      have hX : sigma rows (· ≤ lvl) false x p [k₂] v' :=
        (((hR.2 2 (by decide) h2l x z).mp h2xz).2 [k₂] (by simp) (k₁ + n) p hscope' v' hv').mpr hZ
      exact hnot hX
    · rintro ⟨a, ha, hnot⟩
      obtain ⟨y, hyc, hay⟩ := fin_tuple_lt_exists_bound hc0 a ha
      obtain ⟨z, hyz, hzc, h2xz⟩ := hcof y hyc
      have hZ : sigma rows (· ≤ lvl) false z p [k₁, k₂] v := by
        refine ⟨a, fun i => (hay i).trans_lt hyz, ?_⟩
        rintro ⟨b, hb, hsat⟩
        exact hnot ⟨b, fun j => (hb j).trans hzc, hsat⟩
      exact (((hR.2 2 (by decide) h2l x z).mp h2xz).2 [k₁, k₂] hblen n p hscope v hv).mpr hZ
  | _ :: _ :: _ :: _ =>
    simp at hblen

/-- `Σ_3` matrix (negated for `blocks = [1, 1, 1]`, variables `0 = z`, `1 = y`, `2 = x`, `3 = a`)
encoding `a < x ∧ R 3 a x ∧ y < z ∧ R 2 x z`. -/
def sigma3RowTargetRowTwoMatrix : Matrix :=
  .neg (.conj (.conj (.neg (.le 2 3)) (.row 3 3 2))
              (.conj (.neg (.le 0 1)) (.row 2 2 0)))

/-- **NEW `Σ_3`-reflection barrier (`not_rowThree_of_least_rowTarget_rowTwo`):**
In pure `R_3`, if `a < b < c`, `R 3 a b`, `R 2 b c`, and no `x ∈ (a, b)` satisfies
`R 3 a x ∧ R 2 x c`, then `¬ R 3 b c`. -/
theorem not_rowThree_of_least_rowTarget_rowTwo {R : Rows} (hR : presents (· ≤ 3) false R)
    {a b c : O} (hab : a < b) (hbc : b < c) (h3ab : R 3 a b) (h2bc : R 2 b c)
    (hleast : ∀ x, a < x → x < b → R 3 a x → ¬ R 2 x c) :
    ¬ R 3 b c := by
  intro h3bc
  have hspec := ((hR.2 3 (by decide) le_rfl b c).mp h3bc).2 [1, 1, 1] (by simp) 1
    sigma3RowTargetRowTwoMatrix (by simp [sigma3RowTargetRowTwoMatrix, Matrix.inScope])
    (fun _ => a) (fun _ _ => hab)
  have hC : sigma R (· ≤ 3) false c sigma3RowTargetRowTwoMatrix [1, 1, 1] (fun _ => a) := by
    refine ⟨fun _ => b, fun _ => hbc, ?_⟩
    rintro ⟨y, hyc, hnotz⟩
    let u : O := max b (y 0)
    have huc : u < c := max_lt hbc (hyc 0)
    obtain ⟨z, huz, hzc, h1zc⟩ :=
      third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) hbc h3bc u huc
    have hbz : b ≤ z := (le_max_left b (y 0)).trans huz.le
    have hyz : y 0 < z := (le_max_right b (y 0)).trans_lt huz
    have h2bz : R 2 b z :=
      row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hbz h2bc h1zc
    apply hnotz
    refine ⟨fun _ => z, fun _ => hzc, ?_⟩
    simp only [sigma, sigma3RowTargetRowTwoMatrix, Matrix.eval, not_le, not_not]
    exact ⟨⟨hab, by decide, h3ab⟩, ⟨hyz, by decide, h2bz⟩⟩
  obtain ⟨x, hxb, hall⟩ := hspec.mpr hC
  have hAt : ∀ y < b, ∃ z < b, a < x 0 ∧ R 3 a (x 0) ∧ y < z ∧ R 2 (x 0) z := by
    intro y hyb
    have hEX : sigma R (· ≤ 3) false b sigma3RowTargetRowTwoMatrix [1]
        (fun i => if h : i < 1 then y else if h' : i - 1 < 1 then x ⟨i - 1, h'⟩ else a) := by
      by_contra hno
      exact hall ⟨fun _ => y, fun _ => hyb, hno⟩
    obtain ⟨z, hzb, hsat⟩ := hEX
    simp only [sigma, sigma3RowTargetRowTwoMatrix, Matrix.eval, not_le, not_not] at hsat
    exact ⟨z 0, hzb 0, hsat.1.1, hsat.1.2.2, hsat.2.1, hsat.2.2.2⟩
  have h0b : (0 : O) < b := (zero_le : (0 : O) ≤ a).trans_lt hab
  obtain ⟨_, _, hax, h3ax, _, _⟩ := hAt 0 h0b
  have h2xb : R 2 (x 0) b :=
    rowTwo_of_cofinal_rowTwo hR (by decide) (hxb 0) fun y hyb => by
      obtain ⟨z, hzb, _, _, hyz, h2xz⟩ := hAt y hyb
      exact ⟨z, hyz, hzb, h2xz⟩
  have h2xc : R 2 (x 0) c := rows_trans_p hR (by decide) (by decide) h2xb h2bc
  exact hleast (x 0) hax (hxb 0) h3ax h2xc

end GeneralLaws

/-! ### 2. `edgeLevel3`, `RealizesTbl` Helpers, and Automatic `(a₀, T)` Extraction -/

section EdgeLevel

noncomputable def edgeLevel3 (R : Rows) (x y : O) : ℕ :=
  if R 3 x y then 3 else if R 2 x y then 2 else if R 1 x y then 1 else 0

theorem edgeLevel3_le_three (R : Rows) (x y : O) : edgeLevel3 R x y ≤ 3 := by
  unfold edgeLevel3; split_ifs <;> omega

theorem edgeLevel3_iff_rows {R : Rows} (hR : presents (· ≤ 3) false R) (x y : O) :
    (edgeLevel3 R x y = 3 ↔ R 3 x y) ∧
    (edgeLevel3 R x y = 2 ↔ R 2 x y ∧ ¬ R 3 x y) ∧
    (edgeLevel3 R x y = 1 ↔ R 1 x y ∧ ¬ R 2 x y) ∧
    (edgeLevel3 R x y = 0 ↔ ¬ R 1 x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold edgeLevel3; split_ifs <;> simp_all
  · unfold edgeLevel3; split_ifs <;> simp_all
  · unfold edgeLevel3
    constructor
    · intro h
      split_ifs at h with h3 h2 h1 <;> simp_all
    · rintro ⟨h1, h2⟩
      have h3 : ¬ R 3 x y := fun h3 => h2 (rows_down_p hR (by decide) (by decide) (by decide) h3)
      simp [h3, h2, h1]
  · unfold edgeLevel3
    constructor
    · intro h
      split_ifs at h with h3 h2 h1
      all_goals simp_all
    · intro h1
      have h2 : ¬ R 2 x y := fun h2 => h1 (rows_down_p hR le_rfl (by decide) (by decide) h2)
      have h3 : ¬ R 3 x y := fun h3 => h1 (rows_down_p hR le_rfl (by decide) (by decide) h3)
      simp [h3, h2, h1]

theorem rows_of_edgeLevel3_ge {R : Rows} (hR : presents (· ≤ 3) false R) {x y : O} {k : ℕ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hle : k ≤ edgeLevel3 R x y) : R k x y := by
  have h := edgeLevel3_iff_rows hR x y
  have hle3 := edgeLevel3_le_three R x y
  interval_cases hlv : edgeLevel3 R x y
  · omega
  · have hk : k = 1 := by omega
    subst hk; exact (h.2.2.1.mp rfl).1
  · have h2 : R 2 x y := (h.2.1.mp rfl).1
    exact rows_down_p hR hk1 (by omega) (by decide) h2
  · have h3 : R 3 x y := h.1.mp rfl
    exact rows_down_p hR hk1 hk3 (by decide) h3

theorem not_rows_of_edgeLevel3_lt {R : Rows} (hR : presents (· ≤ 3) false R) {x y : O} {k : ℕ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hlt : edgeLevel3 R x y < k) : ¬ R k x y := by
  have h := edgeLevel3_iff_rows hR x y
  have hle3 := edgeLevel3_le_three R x y
  interval_cases hlv : edgeLevel3 R x y
  · intro hr; exact (h.2.2.2.mp rfl) (rows_down_p hR le_rfl hk1 hk3 hr)
  · intro hr; exact (h.2.2.1.mp rfl).2 (rows_down_p hR (by decide) (by omega) hk3 hr)
  · intro hr
    have hk : k = 3 := by omega
    subst hk
    exact (h.2.1.mp rfl).2 hr
  · omega

theorem edgeLevel3_eq_iff {R : Rows} (hR : presents (· ≤ 3) false R) {x y u v : O} :
    edgeLevel3 R x y = edgeLevel3 R u v ↔ ∀ r : Fin 3, R (r.val + 1) x y ↔ R (r.val + 1) u v := by
  constructor
  · intro heq r
    constructor
    · intro hr
      have hge : r.val + 1 ≤ edgeLevel3 R x y := by
        by_contra hlt; push Not at hlt
        exact not_rows_of_edgeLevel3_lt hR (by omega) r.isLt hlt hr
      exact rows_of_edgeLevel3_ge hR (by omega) r.isLt (heq ▸ hge)
    · intro hr
      have hge : r.val + 1 ≤ edgeLevel3 R u v := by
        by_contra hlt; push Not at hlt
        exact not_rows_of_edgeLevel3_lt hR (by omega) r.isLt hlt hr
      exact rows_of_edgeLevel3_ge hR (by omega) r.isLt (heq.symm ▸ hge)
  · intro hiff
    have h1 := hiff ⟨0, by decide⟩
    have h2 := hiff ⟨1, by decide⟩
    have h3 := hiff ⟨2, by decide⟩
    simp only [edgeLevel3] at *
    by_cases a3 : R 3 x y
    · simp [a3, h3.mp a3]
    · have b3 : ¬ R 3 u v := fun h => a3 (h3.mpr h)
      by_cases a2 : R 2 x y
      · simp [a3, b3, a2, h2.mp a2]
      · have b2 : ¬ R 2 u v := fun h => a2 (h2.mpr h)
        by_cases a1 : R 1 x y
        · simp [a3, b3, a2, b2, a1, h1.mp a1]
        · have b1 : ¬ R 1 u v := fun h => a1 (h1.mpr h)
          simp [a3, b3, a2, b2, a1, b1]

theorem realizesTbl3_of_edgeLevel3 {R : Rows} (hR : presents (· ≤ 3) false R)
    {m : ℕ} {T' : TblN 3 (m + 1)} {w' v : Fin (m + 1) → O}
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 m T' w')
    (hv_mono : StrictMono v)
    (hedge : ∀ i j : Fin (m + 1), i < j → edgeLevel3 R (v i) (v j) = edgeLevel3 R (w' i) (w' j)) :
    RealizesTbl R 3 m T' v := by
  change tblN R 3 (m + 1) (RnSignedWallLemma.ext0 v) = T'
  rw [← hw'_real]
  funext i j
  ext r
  · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
      decide_eq_decide]
    exact hv_mono.le_iff_le.trans hw'_mono.le_iff_le.symm
  · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
      decide_eq_decide]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (edgeLevel3_eq_iff hR).mp (hedge i j hij) r
    · exact iff_of_true (rows_refl_p hR (by omega) r.isLt _) (rows_refl_p hR (by omega) r.isLt _)
    · exact iff_of_false
        (fun h => (hv_mono hji).not_ge (rows_le_p hR r.isLt h))
        (fun h => (hw'_mono hji).not_ge (rows_le_p hR r.isLt h))

private lemma strictMono_vec3 {a b c : O} (hab : a < b) (hbc : b < c) :
    StrictMono (![a, b, c] : Fin 3 → O) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
  exact hab.trans hbc

private lemma strictMono_vec4 {a b c d : O} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    StrictMono (![a, b, c, d] : Fin 4 → O) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
  · exact hab.trans hbc
  · exact hab.trans (hbc.trans hcd)
  · exact hbc.trans hcd

private lemma realizesTbl3_of_edgeLevel3_3 {R : Rows} (hR : presents (· ≤ 3) false R)
    {T' : TblN 3 3} {w' v : Fin 3 → O}
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w')
    (hv_mono : StrictMono v)
    (h01 : edgeLevel3 R (v 0) (v 1) = edgeLevel3 R (w' 0) (w' 1))
    (h02 : edgeLevel3 R (v 0) (v 2) = edgeLevel3 R (w' 0) (w' 2))
    (h12 : edgeLevel3 R (v 1) (v 2) = edgeLevel3 R (w' 1) (w' 2)) :
    RealizesTbl R 3 2 T' v := by
  refine realizesTbl3_of_edgeLevel3 hR hw'_mono hw'_real hv_mono fun i j hij => ?_
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd hij (by decide) | exact h01 | exact h02 | exact h12

private lemma realizesTbl3_of_edgeLevel3_4 {R : Rows} (hR : presents (· ≤ 3) false R)
    {T' : TblN 3 4} {w' v : Fin 4 → O}
    (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hv_mono : StrictMono v)
    (h01 : edgeLevel3 R (v 0) (v 1) = edgeLevel3 R (w' 0) (w' 1))
    (h02 : edgeLevel3 R (v 0) (v 2) = edgeLevel3 R (w' 0) (w' 2))
    (h03 : edgeLevel3 R (v 0) (v 3) = edgeLevel3 R (w' 0) (w' 3))
    (h12 : edgeLevel3 R (v 1) (v 2) = edgeLevel3 R (w' 1) (w' 2))
    (h13 : edgeLevel3 R (v 1) (v 3) = edgeLevel3 R (w' 1) (w' 3))
    (h23 : edgeLevel3 R (v 2) (v 3) = edgeLevel3 R (w' 2) (w' 3)) :
    RealizesTbl R 3 3 T' v := by
  refine realizesTbl3_of_edgeLevel3 hR hw'_mono hw'_real hv_mono fun i j hij => ?_
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23

/-- Every minimal signed table witnessing `IsLeastNonPosWall R 3 H₀` contains a strict `R 3`-edge. -/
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
    refine realizesTbl3_of_edgeLevel3 hR hw'_mono hw'_real hu_mono fun i j hij => ?_
    rw [edgeLevel3_eq_iff hR]
    intro r
    fin_cases r
    · rw [hAgree (hu_lt j) 1 le_rfl (by decide) (u i)]
      have hex := (RnCarlson313.exact_rows hc (Fin.cast hsz.symm i) (Fin.cast hsz.symm j)).1
      exact hex.symm.trans (hrel_c i j 1 le_rfl (by decide))
    · rw [hAgree (hu_lt j) 2 (by decide) le_rfl (u i)]
      have hex := (RnCarlson313.exact_rows hc (Fin.cast hsz.symm i) (Fin.cast hsz.symm j)).2
      exact hex.symm.trans (hrel_c i j 2 (by decide) le_rfl)
    · refine iff_of_false ?_ (hno3 i j hij)
      intro h3u
      have hgt := no_proper_higher_row_le_coreBoundN hR (by decide : 1 ≤ 2) hA2 3
        (by decide) (by decide) (u i) (u j) (hu_mono hij) h3u
      exact (hu_lt j).not_ge (hcb2 ▸ hgt.le)
  have hcb_le_H₀ : coreBound ≤ H₀ := by
    by_contra hlt
    push Not at hlt
    have hCore : H₀ ∈ IsoCoreN R 3 := Iio_coreBound_subset_isoCoreN (by decide) hR hlt
    exact hmin.2.1 (hardWall_mem_posMinSet_of_mem_isoCoreN hR (by decide) hmin.1 hCore)
  exact ((hu_lt (Fin.last m')).trans_le hcb_le_H₀).not_ge (hT'.2 u hu_real)

/-- **NEW Automatic extraction of the first proper `R 3`-pair `(a₀, T)` from `IsLeastNonPosWall R 3 H₀`:**
Eliminates the external `(a₀, T)` hypothesis completely! -/
theorem exists_first_row3_pair_of_leastNonPosWall
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    ∃ T a₀ : O, RowTargetsAbove R 3 T ∧ a₀ < T ∧ R 3 a₀ T := by
  obtain ⟨m', T', w', hT', hw'_mono, hw'_real, _, _, _⟩ :=
    leastNonPosWall_exists_pureBlock_table hR (by decide) hmin
  obtain ⟨i, j, hij, h3ij⟩ := leastNonPosWall_three_has_row3_edge hR hmin hT' hw'_mono hw'_real
  let S : Set O := { t : O | ∃ a, a < t ∧ R 3 a t }
  have hSne : S.Nonempty := ⟨w' j, w' i, hw'_mono hij, h3ij⟩
  let T : O := WellFounded.min wellFounded_lt S hSne
  obtain ⟨a₀, ha₀, h3a₀⟩ := WellFounded.min_mem wellFounded_lt S hSne
  refine ⟨T, a₀, ?_, ha₀, h3a₀⟩
  intro a b hab h3ab
  exact le_of_not_gt fun hlt => wf_not_lt_min hSne ⟨a, hab, h3ab⟩ hlt

end EdgeLevel

/-! ### 3. First `R_3`-Pair Bounds, `T * ω`-Block Lifting, and Explicit 3-Point Witnesses -/

section ExplicitWitnesses

theorem first_row3_pair_bounds {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    0 < a₀ ∧ a₀ < T ∧ T + 1 < T * ω + (T + 1) ∧ T * ω + (T + 1) < H₀ ∧
    R 1 (T * ω) (T * ω + (T + 1)) ∧ Min1 (R 1) (T * ω) := by
  have hcb : coreBound * ω < a₀ := coreBound_mul_omega_lt_third_source hR ha hr
  have ha0 : 0 < a₀ := (zero_le : (0 : O) ≤ coreBound * ω).trans_lt hcb
  have hT0 : 0 < T := ha0.trans ha
  have htower0 := walls3_omega_pow_tower hR hT ha hr 0
  simp only [Nat.zero_add, Nat.cast_one, opow_one] at htower0
  have hH1_lt : T * ω + (T + 1) < H₀ := by
    by_contra hge
    push Not at hge
    exact hmin.2.1 (htower0.2.2.2.2.2.1 H₀ hge hmin.1)
  have hT1_lt : T + 1 < T * ω + (T + 1) := by
    have h1 : T + 1 < T * ω := by
      have h2 : T + T = T * (2 : O) := by
        rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
      have h1T : (1 : O) < T := by
        have hcb1 : (1 : O) ≤ coreBound := Order.one_le_iff_pos.2 RnBeyondCore.coreBound_pos
        have h1w : (1 : O) < coreBound * ω :=
          one_lt_omega0.trans_le (by simpa [one_mul] using mul_le_mul_left hcb1 ω)
        exact (h1w.trans hcb).trans ha
      calc T + 1 < T + T := (add_lt_add_iff_left T).2 h1T
        _ = T * (2 : O) := h2
        _ < T * ω := (Ordinal.isNormal_mul_right hT0).strictMono (by exact_mod_cast (Ordinal.natCast_lt_omega0 2))
    exact h1.trans_le le_self_add
  exact ⟨ha0, ha, hT1_lt, hH1_lt, htower0.1, htower0.2.1⟩

theorem lift_3pt_to_4pt_pureBlock {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {x : Fin 3 → O} (hx_mono : StrictMono x) (hx0 : 0 < x 0) (hx2 : x 2 ≤ T + 1) :
    let u : Fin 4 → O := fun i =>
      if _h0 : i.val = 0 then T * ω else T * ω + x ⟨i.val - 1, by omega⟩
    StrictMono u ∧ u 3 < H₀ ∧
    (∀ j : Fin 4, 0 < j.val → edgeLevel3 R (u 0) (u j) = 1) ∧
    (∀ i j : Fin 3, i < j →
      edgeLevel3 R (u ⟨i.val + 1, by omega⟩) (u ⟨j.val + 1, by omega⟩) =
        edgeLevel3 R (x i) (x j)) := by
  obtain ⟨_, _, _, hH1_lt, h1Tw, hMinTw⟩ := first_row3_pair_bounds hR hT ha hr hmin
  let u : Fin 4 → O := fun i =>
    if _h0 : i.val = 0 then T * ω else T * ω + x ⟨i.val - 1, by omega⟩
  have hu0 : u 0 = T * ω := rfl
  have hu_succ : ∀ i : Fin 3, u ⟨i.val + 1, by omega⟩ = T * ω + x i := fun i => by simp [u]
  have hu_mono : StrictMono u := by
    intro i j hij
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := by have : i.val < j.val := hij; omega
      simp only [u, hi, hj, ↓reduceDIte]
      exact lt_add_of_pos_right _ (hx0.trans_le (hx_mono.monotone (Fin.zero_le _)))
    · have hj : j.val ≠ 0 := by have : i.val < j.val := hij; omega
      simp only [u, hi, hj, ↓reduceDIte]
      exact (add_lt_add_iff_left (T * ω)).2 (hx_mono (show (⟨i.val - 1, by omega⟩ : Fin 3) <
        ⟨j.val - 1, by omega⟩ by change i.val - 1 < j.val - 1; change i.val < j.val at hij; omega))
  have hu3_lt : u 3 < H₀ := by
    have hEq : u 3 = T * ω + x 2 := hu_succ 2
    rw [hEq]
    exact ((add_le_add_iff_left (T * ω)).2 hx2).trans_lt hH1_lt
  have hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (u 0) (u j) = 1 := by
    intro j hj
    have hj0 : j.val ≠ 0 := by omega
    have huj : u j = T * ω + x ⟨j.val - 1, by omega⟩ := by dsimp only [u]; rw [dif_neg hj0]
    rw [hu0, huj, (edgeLevel3_iff_rows hR _ _).2.2.1]
    have hxj_pos : 0 < x ⟨j.val - 1, by omega⟩ :=
      hx0.trans_le (hx_mono.monotone (Fin.zero_le _))
    have hxj_le : x ⟨j.val - 1, by omega⟩ ≤ T + 1 :=
      (hx_mono.monotone (Fin.le_last _)).trans hx2
    refine ⟨rows_between1_p hR (by decide) le_self_add ((add_le_add_iff_left _).2 hxj_le) h1Tw, ?_⟩
    exact not_rowTwo_of_min1 hR (by decide) (by decide) hMinTw (lt_add_of_pos_right _ hxj_pos)
  have hint : ∀ i j : Fin 3, i < j →
      edgeLevel3 R (u ⟨i.val + 1, by omega⟩) (u ⟨j.val + 1, by omega⟩) =
        edgeLevel3 R (x i) (x j) := by
    intro i j hij
    rw [hu_succ i, hu_succ j, edgeLevel3_eq_iff hR]
    intro r
    have hxi_pos : 0 < x i := hx0.trans_le (hx_mono.monotone (Fin.zero_le i))
    exact min1_shift_iff_N hR (by decide) hMinTw (x j) (x i) hxi_pos (hx_mono hij).le (r.val + 1) (by omega) r.isLt
  exact ⟨hu_mono, hu3_lt, hbdry, hint⟩

private lemma valid_3pt_edge_laws {R : Rows} (hR : presents (· ≤ 3) false R)
    {a b c : O} (hab : a < b) (hbc : b < c) :
    let p := edgeLevel3 R a b
    let q := edgeLevel3 R a c
    let r := edgeLevel3 R b c
    p ≤ 3 ∧ q ≤ 3 ∧ r ≤ 3 ∧
    (min p r ≤ q) ∧
    (1 ≤ q → 1 ≤ p) ∧
    (2 ≤ q → 1 ≤ r → 2 ≤ p) ∧
    (3 ≤ q → 2 ≤ r → 3 ≤ p) := by
  dsimp only
  refine ⟨edgeLevel3_le_three R a b, edgeLevel3_le_three R a c, edgeLevel3_le_three R b c,
    ?_, ?_, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have h1 : 1 ≤ min (edgeLevel3 R a b) (edgeLevel3 R b c) := by omega
    have hm3 : min (edgeLevel3 R a b) (edgeLevel3 R b c) ≤ 3 :=
      (min_le_left _ _).trans (edgeLevel3_le_three R a b)
    have h_ab : R (min (edgeLevel3 R a b) (edgeLevel3 R b c)) a b :=
      rows_of_edgeLevel3_ge hR h1 hm3 (min_le_left _ _)
    have h_bc : R (min (edgeLevel3 R a b) (edgeLevel3 R b c)) b c :=
      rows_of_edgeLevel3_ge hR h1 hm3 (min_le_right _ _)
    exact not_rows_of_edgeLevel3_lt hR h1 hm3 hlt (rows_trans_p hR h1 hm3 h_ab h_bc)
  · intro hq1
    have h1ab : R 1 a b := rows_between1_p hR (by decide) hab.le hbc.le
      (rows_of_edgeLevel3_ge hR le_rfl (by decide) hq1)
    by_contra hlt; push Not at hlt
    exact not_rows_of_edgeLevel3_lt hR le_rfl (by decide) hlt h1ab
  · intro hq2 hr1
    have h2ab : R 2 a b := row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hab.le
      (rows_of_edgeLevel3_ge hR (by decide) (by decide) hq2)
      (rows_of_edgeLevel3_ge hR le_rfl (by decide) hr1)
    by_contra hlt; push Not at hlt
    exact not_rows_of_edgeLevel3_lt hR (by decide) (by decide) hlt h2ab
  · intro hq3 hr2
    have h3ab : R 3 a b := row_succ_respects (i := 2) hR (by decide) (by decide) (by decide) hab.le
      (rows_of_edgeLevel3_ge hR (by decide) (by decide) hq3)
      (rows_of_edgeLevel3_ge hR (by decide) (by decide) hr2)
    by_contra hlt; push Not at hlt
    exact not_rows_of_edgeLevel3_lt hR (by decide) (by decide) hlt h3ab

/-- Explicit 3-point witnesses below `T + 1` for the 7 explicit profiles
`(0,0,3)`, `(1,1,3)`, `(2,2,3)`, `(1,3,0)`, `(2,3,0)`, `(2,3,1)`, `(3,0,0)`. -/
private lemma explicit_3pt_witness {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    {p q r : ℕ}
    (hcase : (p = 0 ∧ q = 0 ∧ r = 3) ∨ (p = 1 ∧ q = 1 ∧ r = 3) ∨ (p = 2 ∧ q = 2 ∧ r = 3) ∨
             (p = 1 ∧ q = 3 ∧ r = 0) ∨ (p = 2 ∧ q = 3 ∧ r = 0) ∨ (p = 2 ∧ q = 3 ∧ r = 1) ∨
             (p = 3 ∧ q = 0 ∧ r = 0)) :
    ∃ x : Fin 3 → O, StrictMono x ∧ 0 < x 0 ∧ x 2 ≤ T + 1 ∧
      edgeLevel3 R (x 0) (x 1) = p ∧ edgeLevel3 R (x 0) (x 2) = q ∧ edgeLevel3 R (x 1) (x 2) = r := by
  have hcb : coreBound * ω < a₀ := coreBound_mul_omega_lt_third_source hR ha hr
  have ha0 : 0 < a₀ := (zero_le : (0 : O) ≤ coreBound * ω).trans_lt hcb
  have h1_lt_a₀ : (1 : O) < a₀ := by
    have hcb1 : (1 : O) ≤ coreBound := Order.one_le_iff_pos.2 RnBeyondCore.coreBound_pos
    exact (one_lt_omega0.trans_le (by simpa [one_mul] using mul_le_mul_left hcb1 ω)).trans hcb
  have hT_wall : HardWall R T :=
    signedMinSet_subset_hardWall hR (by decide)
      (posMinSet_subset_signedMinSet R 3 (first_proper_rowN_is_positive (by decide) hT ha hr))
  have h1_wall : HardWall R 1 := hardWall_one hR (by decide)
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(0,0,3)`
    let x : Fin 3 → O := ![1, a₀, T]
    refine ⟨x, strictMono_vec3 h1_lt_a₀ ha, zero_lt_one, le_of_lt (lt_add_one T), ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr (h1_wall 1 le_rfl a₀ h1_lt_a₀)
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr (h1_wall 1 le_rfl T (h1_lt_a₀.trans ha))
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
  · -- `(1,1,3)`
    have hL := rowOneLaws_N hR (by decide)
    have hroot_mem : R 1 (root (R 1) a₀) a₀ := root_mem hL a₀
    have hroot_le : root (R 1) a₀ ≤ a₀ := rows_le_p hR (by decide) hroot_mem
    have hmin1 : Min1 (R 1) (root (R 1) a₀) := min1_root_N hR (by decide) a₀
    obtain ⟨v₀, _, hv₀a, hv2⟩ := third_source_rowTwo_cofinal hR (by decide) (by decide) (by decide) ha hr 1 h1_lt_a₀
    have hroot_lt : root (R 1) a₀ < a₀ := by
      rcases hroot_le.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso; exact hmin1 v₀ (heq.symm ▸ hv₀a) (rows_down_p hR le_rfl (by decide) (by decide) (heq.symm ▸ hv2))
    have hroot_pos : 0 < root (R 1) a₀ := by
      by_contra h0
      have hEq : root (R 1) a₀ = 0 := le_antisymm (le_of_not_gt h0) zero_le
      exact hardWall_zero hR (by decide) 0 le_rfl a₀ ha0 (hEq ▸ hroot_mem)
    let x : Fin 3 → O := ![root (R 1) a₀, a₀, T]
    refine ⟨x, strictMono_vec3 hroot_lt ha, hroot_pos, le_of_lt (lt_add_one T), ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr ⟨hroot_mem, not_rowTwo_of_min1 hR (by decide) (by decide) hmin1 hroot_lt⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_trans_p hR le_rfl (by decide) hroot_mem (rows_down_p hR le_rfl (by decide) (by decide) hr),
         not_rowTwo_of_min1 hR (by decide) (by decide) hmin1 (hroot_lt.trans ha)⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
  · -- `(2,2,3)`
    obtain ⟨v₀, h1v, hva, h2va⟩ := third_source_rowTwo_cofinal hR (by decide) (by decide) (by decide) ha hr 1 h1_lt_a₀
    have h2vT : R 2 v₀ T :=
      rows_trans_p hR (by decide) (by decide) h2va (rows_down_p hR (by decide) (by decide) (by decide) hr)
    let x : Fin 3 → O := ![v₀, a₀, T]
    refine ⟨x, strictMono_vec3 hva ha, zero_lt_one.trans h1v, le_of_lt (lt_add_one T), ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨h2va, fun h3 => ha.not_ge (hT v₀ a₀ hva h3)⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨h2vT, fun h3 =>
        ha.not_ge (hT v₀ a₀ hva (row_succ_respects (i := 2) hR (by decide) (by decide) (by decide) hva.le h3
          (rows_down_p hR (by decide) (by decide) (by decide) hr)))⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
  · -- `(1,3,0)`
    have ha1T : a₀ + 1 < T :=
      (Proofs.N61.strict_higher_row_target_isLimit hR (by decide) (by decide) ha hr).isSuccPrelimit.succ_lt ha
    let x : Fin 3 → O := ![a₀, a₀ + 1, T]
    refine ⟨x, strictMono_vec3 (lt_add_one a₀) ha1T, ha0, le_of_lt (lt_add_one T), ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (le_of_lt (lt_add_one a₀)) ha1T.le
          (rows_down_p hR le_rfl (by decide) (by decide) hr),
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (lt_add_one a₀)⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr (not_rowOne_succ_left_N hR (by decide) ha1T)
  · -- `(2,3,0)`
    have h2aT : R 2 a₀ T := rows_down_p hR (by decide) (by decide) (by decide) hr
    obtain ⟨y₁, hay₁, hy₁T, h1y₁T⟩ :=
      third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) ha hr a₀ ha
    have h2ay₁ : R 2 a₀ y₁ :=
      row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hay₁.le h2aT h1y₁T
    let S : Set O := { y : O | a₀ < y ∧ R 2 a₀ y }
    have hSne : S.Nonempty := ⟨y₁, hay₁, h2ay₁⟩
    let y₀ : O := WellFounded.min wellFounded_lt S hSne
    have hy₀_mem : y₀ ∈ S := WellFounded.min_mem wellFounded_lt S hSne
    have hy₀_lt_T : y₀ < T :=
      (le_of_not_gt fun hlt => wf_not_lt_min hSne ⟨hay₁, h2ay₁⟩ hlt).trans_lt hy₁T
    have hy₀_least : ∀ z, a₀ < z → z < y₀ → ¬ R 2 a₀ z := fun z haz hzy h2 =>
      wf_not_lt_min hSne ⟨haz, h2⟩ hzy
    let x : Fin 3 → O := ![a₀, y₀, T]
    refine ⟨x, strictMono_vec3 hy₀_mem.1 hy₀_lt_T, ha0, le_of_lt (lt_add_one T), ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨hy₀_mem.2, fun h3 => hy₀_lt_T.not_ge (hT a₀ y₀ hy₀_mem.1 h3)⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr
        (not_rowOne_of_least_rowTarget_N hR (by decide) (by decide) hy₀_mem.1 hy₀_lt_T hy₀_mem.2 hy₀_least)
  · -- `(2,3,1)`
    obtain ⟨y, hay, hyT, h1yT⟩ :=
      third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) ha hr a₀ ha
    have h2ay : R 2 a₀ y :=
      row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hay.le
        (rows_down_p hR (by decide) (by decide) (by decide) hr) h1yT
    let x : Fin 3 → O := ![a₀, y, T]
    refine ⟨x, strictMono_vec3 hay hyT, ha0, le_of_lt (lt_add_one T), ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨h2ay, fun h3 => hyT.not_ge (hT a₀ y hay h3)⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr ⟨h1yT, fun h2 =>
        hyT.not_ge (hT a₀ y hay (row_succ_respects (i := 2) hR (by decide) (by decide) (by decide) hay.le hr h2))⟩
  · -- `(3,0,0)`
    let x : Fin 3 → O := ![a₀, T, T + 1]
    refine ⟨x, strictMono_vec3 ha (lt_add_one T), ha0, le_rfl, ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr (hT_wall a₀ ha.le (T + 1) (lt_add_one T))
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr (hT_wall T le_rfl (T + 1) (lt_add_one T))

end ExplicitWitnesses

/-! ### 4. Unified `posPart`-Surgery for All 9 Surgery Profiles (Including `(3,1,0)`, `(3,3,1)`, `(3,2,1)`, `(3,3,2)`) -/

section UnifiedSurgery

/-- **Unified 3-point surgery theorem (`surgery_3pt_of_pos`):**
For every one of the 9 non-explicit valid profiles with a `3`-edge —
`(3,3,3)`, `(3,1,1)`, `(3,3,0)`, `(3,2,0)`, `(3,2,2)`, and the four newly closed profiles
`(3,1,0)`, `(3,3,1)`, `(3,2,1)`, `(3,3,2)` — any strictly increasing triple `(a, b, c)` satisfying
the positive requirements (`p ≤ edgeLevel3 R a b`, `q ≤ edgeLevel3 R a c`, `r ≤ edgeLevel3 R b c`)
can be refined to `(a, b', c')` with `a < b' < c' ≤ c` realizing the exact signed profile `(p, q, r)`. -/
theorem surgery_3pt_of_pos {R : Rows} (hR : presents (· ≤ 3) false R)
    {p q r : ℕ}
    (hcase : (p = 3 ∧ q = 3 ∧ r = 3) ∨ (p = 3 ∧ q = 1 ∧ r = 1) ∨
             (p = 3 ∧ q = 3 ∧ r = 0) ∨ (p = 3 ∧ q = 2 ∧ r = 0) ∨ (p = 3 ∧ q = 2 ∧ r = 2) ∨
             (p = 3 ∧ q = 1 ∧ r = 0) ∨ (p = 3 ∧ q = 3 ∧ r = 1) ∨ (p = 3 ∧ q = 2 ∧ r = 1) ∨
             (p = 3 ∧ q = 3 ∧ r = 2))
    {a b c : O} (hab : a < b) (hbc : b < c)
    (hp : p ≤ edgeLevel3 R a b) (hq : q ≤ edgeLevel3 R a c) (hr : r ≤ edgeLevel3 R b c) :
    ∃ b' c' : O, a < b' ∧ b' < c' ∧ c' ≤ c ∧
      edgeLevel3 R a b' = p ∧ edgeLevel3 R a c' = q ∧ edgeLevel3 R b' c' = r := by
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(3,3,3)`
    exact ⟨b, c, hab, hbc, le_rfl,
      le_antisymm (edgeLevel3_le_three R a b) hp,
      le_antisymm (edgeLevel3_le_three R a c) hq,
      le_antisymm (edgeLevel3_le_three R b c) hr⟩
  · -- `(3,1,1)`
    have h3ab : R 3 a b := rows_of_edgeLevel3_ge hR (by decide) (by decide) hp
    have h1ac : R 1 a c := rows_of_edgeLevel3_ge hR le_rfl (by decide) hq
    have h1bc : R 1 b c := rows_of_edgeLevel3_ge hR le_rfl (by decide) hr
    have hb1c : b + 1 ≤ c := Order.add_one_le_of_lt hbc
    refine ⟨b, b + 1, hab, lt_add_one b, hb1c, ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr h3ab
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (hab.trans (lt_add_one b)).le hb1c h1ac,
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (hab.trans (lt_add_one b))⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (lt_add_one b).le hb1c h1bc,
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (lt_add_one b)⟩
  · -- `(3,3,0)`
    have h3ab : R 3 a b := rows_of_edgeLevel3_ge hR (by decide) (by decide) hp
    have h3ac : R 3 a c := rows_of_edgeLevel3_ge hR (by decide) (by decide) hq
    let S : Set O := { x : O | a < x ∧ R 3 a x }
    have hSne : S.Nonempty := ⟨b, hab, h3ab⟩
    let x₁ : O := WellFounded.min wellFounded_lt S hSne
    have hx₁_mem : x₁ ∈ S := WellFounded.min_mem wellFounded_lt S hSne
    have hx₁_le : x₁ ≤ b := le_of_not_gt fun hlt => wf_not_lt_min hSne ⟨hab, h3ab⟩ hlt
    have hx₁_lt_c : x₁ < c := hx₁_le.trans_lt hbc
    have hx₁_least : ∀ z, a < z → z < x₁ → ¬ R 3 a z := fun z haz hzx h3 =>
      wf_not_lt_min hSne ⟨haz, h3⟩ hzx
    refine ⟨x₁, c, hx₁_mem.1, hx₁_lt_c, le_rfl, ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hx₁_mem.2
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr h3ac
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr
        (not_rowOne_of_least_rowTarget_N hR (by decide) (by decide) hx₁_mem.1 hx₁_lt_c hx₁_mem.2 hx₁_least)
  · -- `(3,2,0)`
    have h3ab : R 3 a b := rows_of_edgeLevel3_ge hR (by decide) (by decide) hp
    have h2ac : R 2 a c := rows_of_edgeLevel3_ge hR (by decide) (by decide) hq
    let S₁ : Set O := { x : O | a < x ∧ R 3 a x }
    have hS₁ne : S₁.Nonempty := ⟨b, hab, h3ab⟩
    let x₁ : O := WellFounded.min wellFounded_lt S₁ hS₁ne
    have hx₁_mem : x₁ ∈ S₁ := WellFounded.min_mem wellFounded_lt S₁ hS₁ne
    have hx₁_le : x₁ ≤ b := le_of_not_gt fun hlt => wf_not_lt_min hS₁ne ⟨hab, h3ab⟩ hlt
    have hx₁_lt_c : x₁ < c := hx₁_le.trans_lt hbc
    have hx₁_least : ∀ z, a < z → z < x₁ → ¬ R 3 a z := fun z haz hzx h3 =>
      wf_not_lt_min hS₁ne ⟨haz, h3⟩ hzx
    let S₂ : Set O := { y : O | x₁ < y ∧ R 2 a y }
    have hS₂ne : S₂.Nonempty := ⟨c, hx₁_lt_c, h2ac⟩
    let y : O := WellFounded.min wellFounded_lt S₂ hS₂ne
    have hy_mem : y ∈ S₂ := WellFounded.min_mem wellFounded_lt S₂ hS₂ne
    have hy_le : y ≤ c := le_of_not_gt fun hlt => wf_not_lt_min hS₂ne ⟨hx₁_lt_c, h2ac⟩ hlt
    have hy_least : ∀ z, x₁ < z → z < y → ¬ R 2 a z := fun z hxz hzy h2 =>
      wf_not_lt_min hS₂ne ⟨hxz, h2⟩ hzy
    refine ⟨x₁, y, hx₁_mem.1, hy_mem.1, hy_le, ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hx₁_mem.2
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr
        ⟨hy_mem.2, not_rowThree_of_least_rowTwo_above hR hx₁_mem.1 hy_mem.1 hy_least⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr
        (not_rowOne_of_least_rowTarget_N hR (by decide) (by decide) hx₁_mem.1 hy_mem.1 hx₁_mem.2 hx₁_least)
  · -- `(3,2,2)`
    have h3ab : R 3 a b := rows_of_edgeLevel3_ge hR (by decide) (by decide) hp
    have h2bc : R 2 b c := rows_of_edgeLevel3_ge hR (by decide) (by decide) hr
    let S : Set O := { y : O | b < y ∧ R 2 b y }
    have hSne : S.Nonempty := ⟨c, hbc, h2bc⟩
    let y : O := WellFounded.min wellFounded_lt S hSne
    have hy_mem : y ∈ S := WellFounded.min_mem wellFounded_lt S hSne
    have hy_le : y ≤ c := le_of_not_gt fun hlt => wf_not_lt_min hSne ⟨hbc, h2bc⟩ hlt
    have hy_least : ∀ z, b < z → z < y → ¬ R 2 b z := fun z hbz hzy h2 =>
      wf_not_lt_min hSne ⟨hbz, h2⟩ hzy
    have hnot3_ay : ¬ R 3 a y := not_rowThree_of_least_rowTwo_mid hR hab hy_mem.1 hy_mem.2 hy_least
    have h2_ay : R 2 a y :=
      rows_trans_p hR (by decide) (by decide) (rows_down_p hR (by decide) (by decide) (by decide) h3ab) hy_mem.2
    have hnot3_by : ¬ R 3 b y := fun h3by => hnot3_ay (rows_trans_p hR (by decide) (by decide) h3ab h3by)
    refine ⟨b, y, hab, hy_mem.1, hy_le, ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr h3ab
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨h2_ay, hnot3_ay⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨hy_mem.2, hnot3_by⟩
  · -- **NEW `(3,1,0)` (no `IsSuccLimit` needed!)**
    have h3ab : R 3 a b := rows_of_edgeLevel3_ge hR (by decide) (by decide) hp
    have h1ac : R 1 a c := rows_of_edgeLevel3_ge hR le_rfl (by decide) hq
    let S : Set O := { x : O | a < x ∧ R 3 a x }
    have hSne : S.Nonempty := ⟨b, hab, h3ab⟩
    let x₁ : O := WellFounded.min wellFounded_lt S hSne
    have hx₁_mem : x₁ ∈ S := WellFounded.min_mem wellFounded_lt S hSne
    have hx₁_le : x₁ ≤ b := le_of_not_gt fun hlt => wf_not_lt_min hSne ⟨hab, h3ab⟩ hlt
    have hx₁_lt_c : x₁ < c := hx₁_le.trans_lt hbc
    have hx₁_succ_le : x₁ + 1 ≤ c := Order.add_one_le_of_lt hx₁_lt_c
    have hx₁_least : ∀ z, a < z → z < x₁ → ¬ R 3 a z := fun z haz hzx h3 =>
      wf_not_lt_min hSne ⟨haz, h3⟩ hzx
    refine ⟨x₁, x₁ + 1, hx₁_mem.1, lt_add_one x₁, hx₁_succ_le, ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hx₁_mem.2
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (hx₁_mem.1.trans (lt_add_one x₁)).le hx₁_succ_le h1ac,
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (hx₁_mem.1.trans (lt_add_one x₁))⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr
        (not_rowOne_of_least_rowTarget_N hR (by decide) (by decide) hx₁_mem.1 (lt_add_one x₁) hx₁_mem.2 hx₁_least)
  · -- **NEW `(3,3,1)` via `Σ_2`-reflection (`not_rowTwo_of_least_rowTarget_rowOne`)**
    have h3ab : R 3 a b := rows_of_edgeLevel3_ge hR (by decide) (by decide) hp
    have h3ac : R 3 a c := rows_of_edgeLevel3_ge hR (by decide) (by decide) hq
    have h1bc : R 1 b c := rows_of_edgeLevel3_ge hR le_rfl (by decide) hr
    let S : Set O := { x : O | a < x ∧ x < c ∧ R 3 a x ∧ R 1 x c }
    have hSne : S.Nonempty := ⟨b, hab, hbc, h3ab, h1bc⟩
    let x₁ : O := WellFounded.min wellFounded_lt S hSne
    have hx₁_mem : x₁ ∈ S := WellFounded.min_mem wellFounded_lt S hSne
    have hx₁_least : ∀ z, a < z → z < x₁ → R 3 a z → ¬ R 1 z c := fun z haz hzx h3 h1 =>
      wf_not_lt_min hSne ⟨haz, hzx.trans hx₁_mem.2.1, h3, h1⟩ hzx
    have hnot2 : ¬ R 2 x₁ c :=
      not_rowTwo_of_least_rowTarget_rowOne hR (by decide) (by decide) (by decide)
        hx₁_mem.1 hx₁_mem.2.1 hx₁_mem.2.2.1 hx₁_mem.2.2.2 hx₁_least
    refine ⟨x₁, c, hx₁_mem.1, hx₁_mem.2.1, le_rfl, ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hx₁_mem.2.2.1
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr h3ac
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr ⟨hx₁_mem.2.2.2, hnot2⟩
  · -- **NEW `(3,2,1)` via double minimality + `Σ_2`-reflection**
    have h3ab : R 3 a b := rows_of_edgeLevel3_ge hR (by decide) (by decide) hp
    have h2ac : R 2 a c := rows_of_edgeLevel3_ge hR (by decide) (by decide) hq
    have h1bc : R 1 b c := rows_of_edgeLevel3_ge hR le_rfl (by decide) hr
    let S_c : Set O := { y : O | ∃ x, a < x ∧ x < y ∧ R 3 a x ∧ R 2 a y ∧ R 1 x y }
    have hSc_ne : S_c.Nonempty := ⟨c, b, hab, hbc, h3ab, h2ac, h1bc⟩
    let y₁ : O := WellFounded.min wellFounded_lt S_c hSc_ne
    have hy₁_mem : y₁ ∈ S_c := WellFounded.min_mem wellFounded_lt S_c hSc_ne
    have hy₁_le : y₁ ≤ c := le_of_not_gt fun hlt => wf_not_lt_min hSc_ne ⟨b, hab, hbc, h3ab, h2ac, h1bc⟩ hlt
    obtain ⟨b₀, hab₀, hb₀y₁, h3ab₀, h2ay₁, h1b₀y₁⟩ := hy₁_mem
    let S_b : Set O := { x : O | a < x ∧ x < y₁ ∧ R 3 a x ∧ R 1 x y₁ }
    have hSb_ne : S_b.Nonempty := ⟨b₀, hab₀, hb₀y₁, h3ab₀, h1b₀y₁⟩
    let x₁ : O := WellFounded.min wellFounded_lt S_b hSb_ne
    have hx₁_mem : x₁ ∈ S_b := WellFounded.min_mem wellFounded_lt S_b hSb_ne
    have hx₁_least : ∀ z, a < z → z < x₁ → R 3 a z → ¬ R 1 z y₁ := fun z haz hzx h3 h1 =>
      wf_not_lt_min hSb_ne ⟨haz, hzx.trans hx₁_mem.2.1, h3, h1⟩ hzx
    have hnot2_xy : ¬ R 2 x₁ y₁ :=
      not_rowTwo_of_least_rowTarget_rowOne hR (by decide) (by decide) (by decide)
        hx₁_mem.1 hx₁_mem.2.1 hx₁_mem.2.2.1 hx₁_mem.2.2.2 hx₁_least
    have hnot3_ay : ¬ R 3 a y₁ := by
      intro h3ay₁
      obtain ⟨z, hx₁z, hzy₁, h1zy₁⟩ :=
        third_target_rowOne_cofinal hR (by decide) (by decide) (by decide)
          (hx₁_mem.1.trans hx₁_mem.2.1) h3ay₁ x₁ hx₁_mem.2.1
      have h1_xz : R 1 x₁ z := rows_between1_p hR (by decide) hx₁z.le hzy₁.le hx₁_mem.2.2.2
      have h2_az : R 2 a z :=
        row_succ_respects (i := 1) hR one_pos (by decide) (by decide) (hx₁_mem.1.trans hx₁z).le h2ay₁ h1zy₁
      exact wf_not_lt_min hSc_ne ⟨x₁, hx₁_mem.1, hx₁z, hx₁_mem.2.2.1, h2_az, h1_xz⟩ hzy₁
    refine ⟨x₁, y₁, hx₁_mem.1, hx₁_mem.2.1, hy₁_le, ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hx₁_mem.2.2.1
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨h2ay₁, hnot3_ay⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr ⟨hx₁_mem.2.2.2, hnot2_xy⟩
  · -- **NEW `(3,3,2)` via `Σ_3`-reflection (`not_rowThree_of_least_rowTarget_rowTwo`)**
    have h3ab : R 3 a b := rows_of_edgeLevel3_ge hR (by decide) (by decide) hp
    have h3ac : R 3 a c := rows_of_edgeLevel3_ge hR (by decide) (by decide) hq
    have h2bc : R 2 b c := rows_of_edgeLevel3_ge hR (by decide) (by decide) hr
    let S : Set O := { x : O | a < x ∧ x < c ∧ R 3 a x ∧ R 2 x c }
    have hSne : S.Nonempty := ⟨b, hab, hbc, h3ab, h2bc⟩
    let x₁ : O := WellFounded.min wellFounded_lt S hSne
    have hx₁_mem : x₁ ∈ S := WellFounded.min_mem wellFounded_lt S hSne
    have hx₁_least : ∀ z, a < z → z < x₁ → R 3 a z → ¬ R 2 z c := fun z haz hzx h3 h2 =>
      wf_not_lt_min hSne ⟨haz, hzx.trans hx₁_mem.2.1, h3, h2⟩ hzx
    have hnot3 : ¬ R 3 x₁ c :=
      not_rowThree_of_least_rowTarget_rowTwo hR hx₁_mem.1 hx₁_mem.2.1 hx₁_mem.2.2.1 hx₁_mem.2.2.2 hx₁_least
    refine ⟨x₁, c, hx₁_mem.1, hx₁_mem.2.1, le_rfl, ?_, ?_, ?_⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hx₁_mem.2.2.1
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr h3ac
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨hx₁_mem.2.2.2, hnot3⟩

private lemma satPos_posPart_edgeLevel3_le {R : Rows} (hR : presents (· ≤ 3) false R)
    {m : ℕ} {T' : TblN 3 (m + 1)} {w' u : Fin (m + 1) → O}
    (hw'_real : RealizesTbl R 3 m T' w')
    (hu : SatPos R 3 m (Walls3GlobalBoundBarrier.posPart T') u)
    {i j : Fin (m + 1)} :
    edgeLevel3 R (w' i) (w' j) ≤ edgeLevel3 R (u i) (u j) := by
  by_contra hlt; push Not at hlt
  have h1 : 1 ≤ edgeLevel3 R (w' i) (w' j) := by omega
  have h3 : edgeLevel3 R (w' i) (w' j) ≤ 3 := edgeLevel3_le_three R (w' i) (w' j)
  have hrw : R (edgeLevel3 R (w' i) (w' j)) (w' i) (w' j) :=
    rows_of_edgeLevel3_ge hR h1 h3 le_rfl
  let r : Fin 3 := ⟨edgeLevel3 R (w' i) (w' j) - 1, by omega⟩
  have hrk : r.val + 1 = edgeLevel3 R (w' i) (w' j) := by simp [r]; omega
  have hpos : Walls3GlobalBoundBarrier.posPart T' i j r = true := by
    have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw'_real i) j)) r
    simp only [Walls3GlobalBoundBarrier.posPart]
    rw [← hEq]
    simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
      decide_eq_true_eq, hrk]
    exact hrw
  have hru : R (edgeLevel3 R (w' i) (w' j)) (u i) (u j) := by
    simpa only [hrk] using hu.2 i j r hpos
  exact not_rows_of_edgeLevel3_lt hR h1 h3 hlt hru

private lemma root_bdry_edgeLevel3 {R : Rows} (hR : presents (· ≤ 3) false R)
    {u0 x : O} (h1 : R 1 u0 x) (hlt : u0 < x) :
    edgeLevel3 R (root (R 1) u0) x = 1 := by
  have hL := rowOneLaws_N hR (by decide)
  have hroot_mem : R 1 (root (R 1) u0) u0 := root_mem hL u0
  have hroot_le : root (R 1) u0 ≤ u0 := rows_le_p hR (by decide) hroot_mem
  have hmin1 : Min1 (R 1) (root (R 1) u0) := min1_root_N hR (by decide) u0
  have h1_rx : R 1 (root (R 1) u0) x := rows_trans_p hR le_rfl (by decide) hroot_mem h1
  have hlt_rx : root (R 1) u0 < x := hroot_le.trans_lt hlt
  rw [(edgeLevel3_iff_rows hR _ _).2.2.1]
  exact ⟨h1_rx, not_rowTwo_of_min1 hR (by decide) (by decide) hmin1 hlt_rx⟩

end UnifiedSurgery

/-! ### 5. Headline Unconditional 64 → 0 Elimination & Size Lower Bounds -/

section CompleteElimination

/-- **HEADLINE THEOREM 1 (`no_threePoint_leastNonPosWall_three`):**
Unconditionally in pure `R_3` (no `IsSuccLimit H₀`, no external `(a₀, T)` hypothesis),
no 3-point signed minimal table can witness `IsLeastNonPosWall R 3 H₀`. -/
theorem no_threePoint_leastNonPosWall_three
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} (hT' : IsSignedMinOf R 3 2 T' H₀) : False := by
  obtain ⟨w', hw'_mono, hw'_real, _⟩ := hT'.1
  obtain ⟨T, a₀, hT, ha, hr⟩ := exists_first_row3_pair_of_leastNonPosWall hR hmin
  have hhas3 := leastNonPosWall_three_has_row3_edge hR hmin hT' hw'_mono hw'_real
  have hmax3 : edgeLevel3 R (w' 0) (w' 1) = 3 ∨ edgeLevel3 R (w' 0) (w' 2) = 3 ∨
      edgeLevel3 R (w' 1) (w' 2) = 3 := by
    obtain ⟨i, j, hij, h3ij⟩ := hhas3
    fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    · exact Or.inl ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij)
    · exact Or.inr (Or.inl ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
    · exact Or.inr (Or.inr ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
  obtain ⟨hp3, hq3, hr3, htrans, hbet1, hbet2, hbet3⟩ :=
    valid_3pt_edge_laws hR (hw'_mono (by decide : (0 : Fin 3) < 1))
      (hw'_mono (by decide : (1 : Fin 3) < 2))
  obtain ⟨_, _, hT1_lt, hH1_lt, _, _⟩ := first_row3_pair_bounds hR hT ha hr hmin
  have helim_exp : ∀ p q r,
      edgeLevel3 R (w' 0) (w' 1) = p → edgeLevel3 R (w' 0) (w' 2) = q →
      edgeLevel3 R (w' 1) (w' 2) = r →
      ((p = 0 ∧ q = 0 ∧ r = 3) ∨ (p = 1 ∧ q = 1 ∧ r = 3) ∨ (p = 2 ∧ q = 2 ∧ r = 3) ∨
       (p = 1 ∧ q = 3 ∧ r = 0) ∨ (p = 2 ∧ q = 3 ∧ r = 0) ∨ (p = 2 ∧ q = 3 ∧ r = 1) ∨
       (p = 3 ∧ q = 0 ∧ r = 0)) → False := by
    intro p q r hp hq hr' hc
    obtain ⟨x, hx_mono, _, hx2, hx01, hx02, hx12⟩ := explicit_3pt_witness hR hT ha hr hc
    have hx_real : RealizesTbl R 3 2 T' x :=
      realizesTbl3_of_edgeLevel3_3 hR hw'_mono hw'_real hx_mono
        (hx01.trans hp.symm) (hx02.trans hq.symm) (hx12.trans hr'.symm)
    exact ((hx2.trans_lt hT1_lt).trans hH1_lt).not_ge (hT'.2 x hx_real)
  have helim_surg : ∀ p q r,
      edgeLevel3 R (w' 0) (w' 1) = p → edgeLevel3 R (w' 0) (w' 2) = q →
      edgeLevel3 R (w' 1) (w' 2) = r →
      ((p = 3 ∧ q = 3 ∧ r = 3) ∨ (p = 3 ∧ q = 1 ∧ r = 1) ∨
       (p = 3 ∧ q = 3 ∧ r = 0) ∨ (p = 3 ∧ q = 2 ∧ r = 0) ∨ (p = 3 ∧ q = 2 ∧ r = 2) ∨
       (p = 3 ∧ q = 1 ∧ r = 0) ∨ (p = 3 ∧ q = 3 ∧ r = 1) ∨ (p = 3 ∧ q = 2 ∧ r = 1) ∨
       (p = 3 ∧ q = 3 ∧ r = 2)) → False := by
    intro p q r hp hq hr' hc
    obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
    obtain ⟨b', c', hab', hb'c', hc'le, h01, h02, h12⟩ :=
      surgery_3pt_of_pos hR hc
        (hu_sat.1 (by decide : (0 : Fin 3) < 1))
        (hu_sat.1 (by decide : (1 : Fin 3) < 2))
        (hp ▸ satPos_posPart_edgeLevel3_le hR hw'_real hu_sat)
        (hq ▸ satPos_posPart_edgeLevel3_le hR hw'_real hu_sat)
        (hr' ▸ satPos_posPart_edgeLevel3_le hR hw'_real hu_sat)
    let v : Fin 3 → O := ![u 0, b', c']
    have hv_real : RealizesTbl R 3 2 T' v :=
      realizesTbl3_of_edgeLevel3_3 hR hw'_mono hw'_real (strictMono_vec3 hab' hb'c')
        (h01.trans hp.symm) (h02.trans hq.symm) (h12.trans hr'.symm)
    exact (hc'le.trans_lt hu_lt).not_ge (by simpa [v] using hT'.2 v hv_real)
  generalize hp : edgeLevel3 R (w' 0) (w' 1) = p at *
  generalize hq : edgeLevel3 R (w' 0) (w' 2) = q at *
  generalize hr' : edgeLevel3 R (w' 1) (w' 2) = r at *
  interval_cases p <;> interval_cases q <;> interval_cases r
  all_goals first
    | omega
    | exact helim_exp _ _ _ rfl rfl rfl (by decide)
    | exact helim_surg _ _ _ rfl rfl rfl (by decide)

/-- **COROLLARY 1 (`leastNonPosWall_three_size_ge_four`):**
Every minimal signed table `(m', T')` witnessing `IsLeastNonPosWall R 3 H₀` in pure `R_3` has
`3 ≤ m'` (at least **4 points**), unconditionally. -/
theorem leastNonPosWall_three_size_ge_four
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {m' : ℕ} {T' : TblN 3 (m' + 1)} (hT' : IsSignedMinOf R 3 m' T' H₀) :
    3 ≤ m' := by
  have h2 : 2 ≤ m' := leastNonPosWall_pureBlock_size_ge_three hR (by decide) hmin hT'
  by_contra hlt; push Not at hlt
  have hm : m' = 2 := by omega
  subst hm
  exact no_threePoint_leastNonPosWall_three hR hmin hT'

/-- **HEADLINE THEOREM 2 (`no_fourPoint_pureBlock_leastNonPosWall_three`):**
Unconditionally in pure `R_3` (no `IsSuccLimit H₀`, no external `(a₀, T)` hypothesis),
no 4-point pure-block signed minimal table with all boundary edges at `edgeLevel3 = 1`
(in particular any 4-point pure-block table starting at `prevWallSup R H₀`) can witness
`IsLeastNonPosWall R 3 H₀`. -/
theorem no_fourPoint_pureBlock_leastNonPosWall_three
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1) : False := by
  obtain ⟨T, a₀, hT, ha, hr⟩ := exists_first_row3_pair_of_leastNonPosWall hR hmin
  have hhas3 := leastNonPosWall_three_has_row3_edge hR hmin hT' hw'_mono hw'_real
  have hmax3 : edgeLevel3 R (w' 1) (w' 2) = 3 ∨ edgeLevel3 R (w' 1) (w' 3) = 3 ∨
      edgeLevel3 R (w' 2) (w' 3) = 3 := by
    obtain ⟨i, j, hij, h3ij⟩ := hhas3
    fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    · exfalso; have h1 := hbdry 1 (by decide)
      exact (by omega : (1 : ℕ) ≠ 3) (h1.symm.trans ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
    · exfalso; have h1 := hbdry 2 (by decide)
      exact (by omega : (1 : ℕ) ≠ 3) (h1.symm.trans ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
    · exfalso; have h1 := hbdry 3 (by decide)
      exact (by omega : (1 : ℕ) ≠ 3) (h1.symm.trans ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
    · exact Or.inl ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij)
    · exact Or.inr (Or.inl ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
    · exact Or.inr (Or.inr ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
  obtain ⟨hp3, hq3, hr3, htrans, hbet1, hbet2, hbet3⟩ :=
    valid_3pt_edge_laws hR (hw'_mono (by decide : (1 : Fin 4) < 2))
      (hw'_mono (by decide : (2 : Fin 4) < 3))
  have helim_exp : ∀ p q r,
      edgeLevel3 R (w' 1) (w' 2) = p → edgeLevel3 R (w' 1) (w' 3) = q →
      edgeLevel3 R (w' 2) (w' 3) = r →
      ((p = 0 ∧ q = 0 ∧ r = 3) ∨ (p = 1 ∧ q = 1 ∧ r = 3) ∨ (p = 2 ∧ q = 2 ∧ r = 3) ∨
       (p = 1 ∧ q = 3 ∧ r = 0) ∨ (p = 2 ∧ q = 3 ∧ r = 0) ∨ (p = 2 ∧ q = 3 ∧ r = 1) ∨
       (p = 3 ∧ q = 0 ∧ r = 0)) → False := by
    intro p q r hp hq hr' hc
    obtain ⟨x, hx_mono, hx0, hx2, hx01, hx02, hx12⟩ := explicit_3pt_witness hR hT ha hr hc
    obtain ⟨hu_mono, hu3_lt, hu_bdry, hu_int⟩ := lift_3pt_to_4pt_pureBlock hR hT ha hr hmin hx_mono hx0 hx2
    let u : Fin 4 → O := fun i =>
      if _h0 : i.val = 0 then T * ω else T * ω + x ⟨i.val - 1, by omega⟩
    have hu_real : RealizesTbl R 3 3 T' u :=
      realizesTbl3_of_edgeLevel3_4 hR hw'_mono hw'_real hu_mono
        ((hu_bdry 1 (by decide)).trans (hbdry 1 (by decide)).symm)
        ((hu_bdry 2 (by decide)).trans (hbdry 2 (by decide)).symm)
        ((hu_bdry 3 (by decide)).trans (hbdry 3 (by decide)).symm)
        ((hu_int 0 1 (by decide)).trans (hx01.trans hp.symm))
        ((hu_int 0 2 (by decide)).trans (hx02.trans hq.symm))
        ((hu_int 1 2 (by decide)).trans (hx12.trans hr'.symm))
    exact hu3_lt.not_ge (hT'.2 u hu_real)
  have helim_surg : ∀ p q r,
      edgeLevel3 R (w' 1) (w' 2) = p → edgeLevel3 R (w' 1) (w' 3) = q →
      edgeLevel3 R (w' 2) (w' 3) = r →
      ((p = 3 ∧ q = 3 ∧ r = 3) ∨ (p = 3 ∧ q = 1 ∧ r = 1) ∨
       (p = 3 ∧ q = 3 ∧ r = 0) ∨ (p = 3 ∧ q = 2 ∧ r = 0) ∨ (p = 3 ∧ q = 2 ∧ r = 2) ∨
       (p = 3 ∧ q = 1 ∧ r = 0) ∨ (p = 3 ∧ q = 3 ∧ r = 1) ∨ (p = 3 ∧ q = 2 ∧ r = 1) ∨
       (p = 3 ∧ q = 3 ∧ r = 2)) → False := by
    intro p q r hp hq hr' hc
    obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
    have hu1_03 : R 1 (u 0) (u 3) := by
      have hle := satPos_posPart_edgeLevel3_le hR hw'_real hu_sat (i := (0 : Fin 4)) (j := (3 : Fin 4))
      rw [hbdry 3 (by decide)] at hle
      exact rows_of_edgeLevel3_ge hR le_rfl (by decide) hle
    obtain ⟨b', c', hab', hb'c', hc'le, h12, h13, h23⟩ :=
      surgery_3pt_of_pos hR hc
        (hu_sat.1 (by decide : (1 : Fin 4) < 2))
        (hu_sat.1 (by decide : (2 : Fin 4) < 3))
        (hp ▸ satPos_posPart_edgeLevel3_le hR hw'_real hu_sat)
        (hq ▸ satPos_posPart_edgeLevel3_le hR hw'_real hu_sat)
        (hr' ▸ satPos_posPart_edgeLevel3_le hR hw'_real hu_sat)
    have hL := rowOneLaws_N hR (by decide)
    have hroot_le : root (R 1) (u 0) ≤ u 0 := rows_le_p hR (by decide) (root_mem hL (u 0))
    have hu01 : u 0 < u 1 := hu_sat.1 (by decide : (0 : Fin 4) < 1)
    have h1_01 : R 1 (u 0) (u 1) :=
      rows_between1_p hR (by decide) hu01.le (hab'.trans (hb'c'.trans_le hc'le)).le hu1_03
    have h1_0b' : R 1 (u 0) b' :=
      rows_between1_p hR (by decide) (hu01.trans hab').le (hb'c'.trans_le hc'le).le hu1_03
    have h1_0c' : R 1 (u 0) c' :=
      rows_between1_p hR (by decide) (hu01.trans (hab'.trans hb'c')).le hc'le hu1_03
    let v : Fin 4 → O := ![root (R 1) (u 0), u 1, b', c']
    have hv_real : RealizesTbl R 3 3 T' v :=
      realizesTbl3_of_edgeLevel3_4 hR hw'_mono hw'_real
        (strictMono_vec4 (hroot_le.trans_lt hu01) hab' hb'c')
        ((root_bdry_edgeLevel3 hR h1_01 hu01).trans (hbdry 1 (by decide)).symm)
        ((root_bdry_edgeLevel3 hR h1_0b' (hu01.trans hab')).trans (hbdry 2 (by decide)).symm)
        ((root_bdry_edgeLevel3 hR h1_0c' (hu01.trans (hab'.trans hb'c'))).trans (hbdry 3 (by decide)).symm)
        (h12.trans hp.symm) (h13.trans hq.symm) (h23.trans hr'.symm)
    exact (hc'le.trans_lt hu_lt).not_ge (by simpa [v] using hT'.2 v hv_real)
  generalize hp : edgeLevel3 R (w' 1) (w' 2) = p at *
  generalize hq : edgeLevel3 R (w' 1) (w' 3) = q at *
  generalize hr' : edgeLevel3 R (w' 2) (w' 3) = r at *
  interval_cases p <;> interval_cases q <;> interval_cases r
  all_goals first
    | omega
    | exact helim_exp _ _ _ rfl rfl rfl (by decide)
    | exact helim_surg _ _ _ rfl rfl rfl (by decide)

/-- **COROLLARY 2 (`leastNonPosWall_three_pureBlock_size_ge_five`):**
Every pure-block signed minimal table `(m', T', w')` starting at `w' 0 = prevWallSup R H₀`
(with `∀ i, R 1 (prevWallSup R H₀) (w' i)`) witnessing `IsLeastNonPosWall R 3 H₀` in pure `R_3`
has **`4 ≤ m'` (at least 5 points)**, unconditionally. -/
theorem leastNonPosWall_three_pureBlock_size_ge_five
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {m' : ℕ} {T' : TblN 3 (m' + 1)} {w' : Fin (m' + 1) → O}
    (hT' : IsSignedMinOf R 3 m' T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 m' T' w')
    (hw'_row1 : ∀ i : Fin (m' + 1), R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' ⟨0, Nat.zero_lt_succ m'⟩ = prevWallSup R H₀) :
    4 ≤ m' := by
  have h3 : 3 ≤ m' := leastNonPosWall_three_size_ge_four hR hmin hT'
  by_contra hlt; push Not at hlt
  have hm : m' = 3 := by omega
  subst hm
  have hmin1_δ : Min1 (R 1) (prevWallSup R H₀) :=
    leastNonPosWall_sup_min1 hR (by decide) hmin
  have hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1 := by
    intro j hj
    have h0j : w' 0 < w' j := hw'_mono (show (0 : Fin 4) < j from hj)
    rw [(edgeLevel3_iff_rows hR _ _).2.2.1]
    refine ⟨?_, ?_⟩
    · have h0 : w' 0 = prevWallSup R H₀ := hw'0
      rw [h0]; exact hw'_row1 j
    · have h0 : w' 0 = prevWallSup R H₀ := hw'0
      rw [h0] at h0j ⊢
      exact not_rowTwo_of_min1 hR (by decide) (by decide) hmin1_δ h0j
  exact no_fourPoint_pureBlock_leastNonPosWall_three hR hmin hT' hw'_mono hw'_real hbdry

end CompleteElimination

/-! ### 6. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def cOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def cOmega : NONote := ⟨ONote.oadd cOne.val 1 ONote.zero, by decide⟩
private def cOmega2 : NONote := ⟨ONote.oadd cOne.val 2 ONote.zero, by decide⟩
private def cOmegaPowOmega : NONote := ⟨ONote.oadd cOmega.val 1 ONote.zero, by decide⟩
private def cOmegaPowOmegaPlusOmega : NONote := ⟨ONote.oadd cOmega.val 1 cOmega.val, by decide⟩
private def cOmegaPowOmegaPlusOmega1 : NONote :=
  ⟨ONote.oadd cOmega.val 1 (ONote.oadd cOne.val 1 cOne.val), by decide⟩
private def cOmegaPowOmega2 : NONote := ⟨ONote.oadd cOmega2.val 1 ONote.zero, by decide⟩
private def cOmegaPowOmega2PlusOmega2 : NONote := ⟨ONote.oadd cOmega2.val 1 cOmega2.val, by decide⟩
private def cOmegaPowOmega2PlusOmega21 : NONote :=
  ⟨ONote.oadd cOmega2.val 1 (ONote.oadd cOne.val 2 cOne.val), by decide⟩

/-- Kernel-checked `R1Calculator` verification below `ε₀`:
- `endpoint (ω^ω) = ω^ω + ω + 1`, with `ω^ω ≤₁ ω^ω + ω` and `ω^ω + ω ≤₁ ω^ω + ω + 1`;
- `endpoint (ω^(ω·2)) = ω^(ω·2) + ω·2 + 1`, with `ω^(ω·2) ≤₁ ω^(ω·2) + ω·2 + 1`. -/
theorem r1calc_walls3_complete_checks :
    endpoint cOmegaPowOmega.val = cOmegaPowOmegaPlusOmega1.val ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlusOmega = true ∧
    intervalCheck cOmegaPowOmegaPlusOmega cOmegaPowOmegaPlusOmega1 = true ∧
    endpoint cOmegaPowOmega2.val = cOmegaPowOmega2PlusOmega21.val ∧
    intervalCheck cOmegaPowOmega2 cOmegaPowOmega2PlusOmega2 = true ∧
    intervalCheck cOmegaPowOmega2 cOmegaPowOmega2PlusOmega21 = true := by
  decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination

#print axioms LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination.not_rowTwo_of_least_rowTarget_rowOne
#print axioms LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination.rowTwo_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination.not_rowThree_of_least_rowTarget_rowTwo
#print axioms LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination.exists_first_row3_pair_of_leastNonPosWall
#print axioms LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination.surgery_3pt_of_pos
#print axioms LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination.no_threePoint_leastNonPosWall_three
#print axioms LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination.leastNonPosWall_three_size_ge_four
#print axioms LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination.no_fourPoint_pureBlock_leastNonPosWall_three
#print axioms LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination.leastNonPosWall_three_pureBlock_size_ge_five
#print axioms LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination.r1calc_walls3_complete_checks
