import LogicUnity.CrossRepo.Walls3PureBlockReduction
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import LogicUnity.CrossRepo.Walls3IsominimalCore
import LogicUnity.CrossRepo.R3FirstLaws
import R1Calculator.Correctness

/-!
# WALLS3: Minimality Reflection Laws, `hhas3` Discharge, and Unconditional Reduction of 3-Point & 4-Point Pure-Block Profiles to 4 Survivors

Target: `ROADMAP.md` Queue 2 — `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (all sorry-free, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only;
compiles directly against the repository without inbox dependencies):

1. **General pure-`R_n` & pure-`R_3` minimality laws:**
   - `not_rowOne_of_least_rowTarget_N`: for every `level ≥ 1`, every `1 ≤ k ≤ level`, and every
     `a < y < b` where `y` is the least ordinal `> a` with `rows k a y`, `¬ rows 1 y b` holds
     (by `Σ_1`-reflection of `∃ w, a < w ∧ rows k a w`).
   - `not_rowThree_of_least_rowTwo_above`: in pure `R_3`, if `a < x < y`, `R 2 a y`, and no
     `z ∈ (x, y)` satisfies `R 2 a z`, then `¬ R 3 a y`.
   - `not_rowThree_of_least_rowTwo_mid`: in pure `R_3`, if `a < x < y`, `R 2 x y`, and no
     `z ∈ (x, y)` satisfies `R 2 x z`, then `¬ R 3 a y`.
2. **Self-contained `hhas3` discharge (`leastNonPosWall_three_has_row3_edge`):**
   Every minimal signed table witnessing `IsLeastNonPosWall R 3 H₀` contains at least one strict
   `R 3`-edge (`∃ i j, i < j ∧ R 3 (w' i) (w' j)`), proved directly via `RnCarlson313.coord`,
   `RnCarlson313.exact_rows`, and `no_proper_higher_row_le_coreBoundN`.
3. **Unconditional elimination of 4 previously open residual profiles (`(2,3,0)`, `(3,3,0)`, `(3,2,0)`, `(3,2,2)`):**
   - `(2,3,0)`: explicit witness `(a₀, y₀, T)` where `y₀` is the least `> a₀` with `R 2 a₀ y₀`
     (`witness_2_3_0`, `no_3pt_2_3_0`, `no_4pt_pureBlock_2_3_0`).
   - `(3,3,0)`: `posPart`-minimality surgery `(u 0, x₁, u 2)` where `x₁` is the least `> u 0`
     with `R 3 (u 0) x₁` (`no_3pt_3_3_0`, `no_4pt_pureBlock_3_3_0`).
   - `(3,2,0)`: double-minimality surgery `(u 0, x₁, y)` (`no_3pt_3_2_0`, `no_4pt_pureBlock_3_2_0`).
   - `(3,2,2)`: `R 2`-minimality surgery `(u 0, u 1, y)` (`no_3pt_3_2_2`, `no_4pt_pureBlock_3_2_2`).
4. **Complete 64 → 4 (and 64 → 3 at limit `H₀`) profile reduction with zero `hhas3` hypothesis:**
   - `threePoint_reduced_to_4_profiles` and `fourPoint_pureBlock_reduced_to_4_profiles`:
     every 3-point signed minimal table (and every 4-point pure-block signed minimal table starting
     at `prevWallSup R H₀`) for `IsLeastNonPosWall R 3 H₀` has profile in
     `FinalResidualProfile3 := {(3,1,0), (3,2,1), (3,3,1), (3,3,2)}`.
   - `threePoint_limit_reduced_to_3_profiles` and `fourPoint_pureBlock_limit_reduced_to_3_profiles`:
     whenever `Order.IsSuccLimit H₀`, only the 3 profiles `{(3,2,1), (3,3,1), (3,3,2)}` survive.
5. **`R1Calculator` `< ε₀` verification (`by decide`)** illustrating `not_rowOne_of_least_rowTarget_N`
   at `k = 1` on `ω`, `ω²`, and `ω^ω`.
-/

namespace LogicUnity.CrossRepo.Walls3ResidualProfileElimination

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

/-! ### 1. General Pure-`R_n` & Pure-`R_3` Minimality Reflection Laws -/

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

/-- Negated `Σ_1` matrix encoding `v 0 < w 0 ∧ rows k (v 0) (w 0)` (index `w 0 = 0`, `v 0 = 1`). -/
def rowTargetMatrix (k : ℕ) : Matrix :=
  .neg (.conj (.neg (.le 0 1)) (.row k 1 0))

theorem rowTargetMatrix_eval {rows : Rows} {lvl : ℕ} (k : ℕ) (w : Fin 1 → O) (v : ℕ → O) :
    ¬ (rowTargetMatrix k).eval rows (· ≤ lvl) false (push 1 w v) ↔
      v 0 < w 0 ∧ k ≤ lvl ∧ rows k (v 0) (w 0) := by
  simp [rowTargetMatrix, Matrix.eval, push, not_le]

/-- **General `Σ_1`-reflection barrier for minimal `R_k`-targets (`not_rowOne_of_least_rowTarget_N`):**
In any pure `presents (· ≤ lvl) false rows` (`1 ≤ k ≤ lvl`), if `y` is the least ordinal
strictly above `a` satisfying `rows k a y`, then `¬ rows 1 y b` for every `b > y`. -/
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
    exact (rowTargetMatrix_eval k (fun _ => y) (fun _ => a)).mpr ⟨hay, hkl, hry⟩
  obtain ⟨w, hw, hsat⟩ := hspec.mpr hB
  obtain ⟨haw, _, hrw⟩ := (rowTargetMatrix_eval k w (fun _ => a)).mp hsat
  exact hleast (w 0) haw (hw 0) hrw

/-- **General `R_3` barrier for minimal `R_2`-targets from `a` above `x` (`not_rowThree_of_least_rowTwo_above`):**
In pure `R_3`, if `a < x < y`, `R 2 a y`, and no `z ∈ (x, y)` satisfies `R 2 a z`, then `¬ R 3 a y`. -/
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

/-- **General `R_3` barrier for minimal `R_2`-targets from `x` (`not_rowThree_of_least_rowTwo_mid`):**
In pure `R_3`, if `a < x < y`, `R 2 x y`, and no `z ∈ (x, y)` satisfies `R 2 x z`, then `¬ R 3 a y`. -/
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

private lemma not_succLimit_add_one (y : O) : ¬ Order.IsSuccLimit (y + 1) :=
  fun h => lt_irrefl (y + 1) (by simpa [Order.succ_eq_add_one] using h.succ_lt (lt_add_one y))

private lemma wf_not_lt_min {S : Set O} (hSne : S.Nonempty) {x : O} (hx : x ∈ S) :
    ¬ x < WellFounded.min wellFounded_lt S hSne :=
  WellFounded.not_lt_min wellFounded_lt S hx

/-- For any `k ≥ 2` and `a < y + 1`, `rows k a (y + 1)` fails (targets of `R k` for `k ≥ 2` are limits). -/
theorem not_rows_ge_two_succ_right_N {rows : Rows} {lvl k : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hk2 : 2 ≤ k) (hkl : k ≤ lvl)
    {a y : O} (h : a < y + 1) : ¬ rows k a (y + 1) := by
  intro hr
  exact not_succLimit_add_one y (Proofs.N61.strict_higher_row_target_isLimit hR hk2 hkl h hr)

/-- In pure `R_level`, a successor ordinal `a + 1` has no proper outgoing `rows 1` edge. -/
theorem not_rowOne_succ_left_N {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hl : 1 ≤ lvl)
    {a b : O} (hab : a + 1 < b) : ¬ rows 1 (a + 1) b := by
  intro hr
  exact not_succLimit_add_one a (Proofs.N61.strict_row_source_isLimit hR one_pos hl hab hr)

/-- `rows 1` is right-closed at limit ordinals: if `a < c`, `Order.IsSuccLimit c`, and
`∀ d, a ≤ d → d < c → rows 1 a d`, then `rows 1 a c`. -/
theorem rowOne_limit_right {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hl : 1 ≤ lvl)
    {a c : O} (hac : a < c) (hlim : Order.IsSuccLimit c)
    (hbelow : ∀ d, a ≤ d → d < c → rows 1 a d) : rows 1 a c :=
  Proofs.N61.rowOne_right_at_limit hR hl hac (fun _ hp => hlim.isSuccPrelimit.lt_iff_exists_lt.mp hp)
    hbelow

/-- If `a < b` and `¬ rows 1 a b`, there is a successor `y + 1 ≤ b` with `a ≤ y`,
`rows 1 a y`, and `¬ rows 1 a (y + 1)`. -/
theorem exists_succ_first_not_rowOne {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hl : 1 ≤ lvl)
    {a b : O} (hab : a < b) (hnot : ¬ rows 1 a b) :
    ∃ y : O, a ≤ y ∧ y + 1 ≤ b ∧ rows 1 a y ∧ ¬ rows 1 a (y + 1) := by
  let S : Set O := { z : O | a < z ∧ ¬ rows 1 a z }
  have hSne : S.Nonempty := ⟨b, hab, hnot⟩
  let z₀ : O := WellFounded.min wellFounded_lt S hSne
  have hz₀_mem : z₀ ∈ S := WellFounded.min_mem wellFounded_lt S hSne
  have hz₀_le : z₀ ≤ b := le_of_not_gt fun hlt =>
    wf_not_lt_min hSne ⟨hab, hnot⟩ hlt
  have hz₀_min : ∀ d, a ≤ d → d < z₀ → rows 1 a d := by
    intro d had hdz
    rcases had.eq_or_lt with rfl | hlt
    · exact rows_refl_p hR le_rfl hl a
    · by_contra hnd
      exact wf_not_lt_min hSne ⟨hlt, hnd⟩ hdz
  have hnot_lim : ¬ Order.IsSuccLimit z₀ := fun hlim =>
    hz₀_mem.2 (rowOne_limit_right hR hl hz₀_mem.1 hlim hz₀_min)
  have hz₀_pos : z₀ ≠ 0 := ne_of_gt ((zero_le : 0 ≤ a).trans_lt hz₀_mem.1)
  have hsucc : ∃ y : O, z₀ = y + 1 := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit z₀ with h0 | ⟨y, hy⟩ | hlim
    · exact absurd h0 hz₀_pos
    · exact ⟨y, by simpa [Order.succ_eq_add_one] using hy.symm⟩
    · exact absurd hlim hnot_lim
  obtain ⟨y, hy⟩ := hsucc
  have hay : a ≤ y := Order.le_of_lt_add_one (hy ▸ hz₀_mem.1)
  exact ⟨y, hay, hy ▸ hz₀_le, hz₀_min y hay (hy ▸ lt_add_one y), hy ▸ hz₀_mem.2⟩

/-- Exact edge-level classification `0, 1, 2, 3` for a pair `(x, y)` in `R_3`. -/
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
  · unfold edgeLevel3
    split_ifs with h3 h2 h1 <;> simp_all
  · unfold edgeLevel3
    split_ifs with h3 h2 h1
    · simp only [OfNat.ofNat_ne_one, false_iff, not_and, not_not]
      exact fun _ => rows_down_p hR (by decide) (by decide) (by decide) h3
    · simp_all
    · simp_all
    · simp_all
  · unfold edgeLevel3
    split_ifs with h3 h2 h1
    · simp [rows_down_p hR (i := 1) (by decide) (by decide) (by decide) h3]
    · simp [rows_down_p hR (i := 1) (by decide) (by decide) (by decide) h2]
    · simp_all
    · simp_all

theorem rows_of_edgeLevel3_ge {R : Rows} (hR : presents (· ≤ 3) false R) {x y : O} {k : ℕ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (h : k ≤ edgeLevel3 R x y) : R k x y := by
  have hiff := edgeLevel3_iff_rows hR x y
  have hle3 := edgeLevel3_le_three R x y
  interval_cases hlv : edgeLevel3 R x y
  · omega
  · have hk : k = 1 := by omega
    subst hk; exact (hiff.2.2.1.mp rfl).1
  · have h2 : R 2 x y := (hiff.2.1.mp rfl).1
    exact rows_down_p hR hk1 (by omega) (by decide) h2
  · have h3 : R 3 x y := hiff.1.mp rfl
    exact rows_down_p hR hk1 hk3 (by decide) h3

theorem not_rows_of_edgeLevel3_lt {R : Rows} (hR : presents (· ≤ 3) false R) {x y : O} {k : ℕ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (h : edgeLevel3 R x y < k) : ¬ R k x y := by
  intro hr
  have hiff := edgeLevel3_iff_rows hR x y
  have hle3 := edgeLevel3_le_three R x y
  interval_cases hlv : edgeLevel3 R x y
  · exact (hiff.2.2.2.mp rfl) (rows_down_p hR le_rfl hk1 hk3 hr)
  · exact (hiff.2.2.1.mp rfl).2 (rows_down_p hR (by decide) (by omega) hk3 hr)
  · have hk : k = 3 := by omega
    subst hk; exact (hiff.2.1.mp rfl).2 hr
  · omega

theorem edgeLevel3_eq_iff {R : Rows} (hR : presents (· ≤ 3) false R) {x y u v : O} :
    edgeLevel3 R x y = edgeLevel3 R u v ↔
      ∀ r : Fin 3, R (r.val + 1) x y ↔ R (r.val + 1) u v := by
  constructor
  · intro heq r
    constructor <;> intro hr
    · apply rows_of_edgeLevel3_ge hR (by omega) r.isLt
      rw [← heq]
      by_contra hlt; push Not at hlt
      exact not_rows_of_edgeLevel3_lt hR (by omega) r.isLt hlt hr
    · apply rows_of_edgeLevel3_ge hR (by omega) r.isLt
      rw [heq]
      by_contra hlt; push Not at hlt
      exact not_rows_of_edgeLevel3_lt hR (by omega) r.isLt hlt hr
  · intro hiff
    have h1 := hiff ⟨0, by decide⟩
    have h2 := hiff ⟨1, by decide⟩
    have h3 := hiff ⟨2, by decide⟩
    unfold edgeLevel3
    simp only [h1, h2, h3]

/-- Characterize `RealizesTbl R 3 m T u` via `edgeLevel3` agreement on all strict pairs `i < j`. -/
theorem realizesTbl3_of_edgeLevel3 {R : Rows} (hR : presents (· ≤ 3) false R)
    {m : ℕ} {T : TblN 3 (m + 1)} {w u : Fin (m + 1) → O}
    (hw_mono : StrictMono w) (hw_real : RealizesTbl R 3 m T w)
    (hu_mono : StrictMono u)
    (heq : ∀ i j : Fin (m + 1), i < j → edgeLevel3 R (u i) (u j) = edgeLevel3 R (w i) (w j)) :
    RealizesTbl R 3 m T u := by
  rw [← hw_real]
  funext i j
  refine Prod.ext ?_ ?_
  · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
    exact decide_eq_decide.2 (hu_mono.le_iff_le.trans hw_mono.le_iff_le.symm)
  · funext r
    simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
    refine decide_eq_decide.2 ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (edgeLevel3_eq_iff hR).mp (heq i j hij) r
    · exact iff_of_true (rows_refl_p hR (by omega) r.isLt _) (rows_refl_p hR (by omega) r.isLt _)
    · refine iff_of_false (fun hr => (hu_mono hji).not_ge (rows_le_p hR r.isLt hr))
        (fun hr => (hw_mono hji).not_ge (rows_le_p hR r.isLt hr))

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
  · exact (hab.trans hbc).trans hcd
  · exact hbc.trans hcd

private lemma realizesTbl3_of_edgeLevel3_3 {R : Rows} (hR : presents (· ≤ 3) false R)
    {T : TblN 3 3} {w u : Fin 3 → O}
    (hw_mono : StrictMono w) (hw_real : RealizesTbl R 3 2 T w) (hu_mono : StrictMono u)
    (h01 : edgeLevel3 R (u 0) (u 1) = edgeLevel3 R (w 0) (w 1))
    (h02 : edgeLevel3 R (u 0) (u 2) = edgeLevel3 R (w 0) (w 2))
    (h12 : edgeLevel3 R (u 1) (u 2) = edgeLevel3 R (w 1) (w 2)) :
    RealizesTbl R 3 2 T u := by
  refine realizesTbl3_of_edgeLevel3 hR hw_mono hw_real hu_mono fun i j hij => ?_
  fin_cases i <;> fin_cases j
  all_goals try exact absurd hij (by decide)
  · exact h01
  · exact h02
  · exact h12

private lemma realizesTbl3_of_edgeLevel3_4 {R : Rows} (hR : presents (· ≤ 3) false R)
    {T : TblN 3 4} {w u : Fin 4 → O}
    (hw_mono : StrictMono w) (hw_real : RealizesTbl R 3 3 T w) (hu_mono : StrictMono u)
    (h01 : edgeLevel3 R (u 0) (u 1) = edgeLevel3 R (w 0) (w 1))
    (h02 : edgeLevel3 R (u 0) (u 2) = edgeLevel3 R (w 0) (w 2))
    (h03 : edgeLevel3 R (u 0) (u 3) = edgeLevel3 R (w 0) (w 3))
    (h12 : edgeLevel3 R (u 1) (u 2) = edgeLevel3 R (w 1) (w 2))
    (h13 : edgeLevel3 R (u 1) (u 3) = edgeLevel3 R (w 1) (w 3))
    (h23 : edgeLevel3 R (u 2) (u 3) = edgeLevel3 R (w 2) (w 3)) :
    RealizesTbl R 3 3 T u := by
  refine realizesTbl3_of_edgeLevel3 hR hw_mono hw_real hu_mono fun i j hij => ?_
  fin_cases i <;> fin_cases j
  all_goals try exact absurd hij (by decide)
  · exact h01
  · exact h02
  · exact h03
  · exact h12
  · exact h13
  · exact h23

end GeneralLaws

/-! ### 2. Self-Contained `hhas3` Discharge Against Repo HEAD -/

section HasRow3Edge

/-- Every minimal signed table witnessing `IsLeastNonPosWall R 3 H₀` contains at least one
strict `R 3`-edge (`∃ i j, i < j ∧ R 3 (w' i) (w' j)`). -/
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

end HasRow3Edge

/-! ### 3. First `R_3`-Pair Bounds, `T * ω`-Block Lifting, and Explicit 3-Point Witnesses (Including `(2,3,0)`) -/

section ExplicitWitnesses

/-- Basic bounds for the first proper row-3 target `T` and source `a₀` relative to any
`IsLeastNonPosWall R 3 H₀`. -/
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
    have hTw_pos : 0 < T * ω := mul_pos hT0 Ordinal.omega0_pos
    have h1 : T + 1 < T * ω := by
      have h2 : T + T = T * (2 : O) := by
        rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
      have h1T : (1 : O) < T := by
        have hcb1 : (1 : O) ≤ coreBound := Order.one_le_iff_pos.2 RnBeyondCore.coreBound_pos
        have h1w : (1 : O) < coreBound * ω :=
          (one_lt_omega0).trans_le (by simpa [one_mul] using mul_le_mul_left hcb1 ω)
        exact (h1w.trans hcb).trans ha
      calc T + 1 < T + T := (add_lt_add_iff_left T).2 h1T
        _ = T * (2 : O) := h2
        _ < T * ω := (Ordinal.isNormal_mul_right hT0).strictMono (by exact_mod_cast (Ordinal.natCast_lt_omega0 2))
    exact h1.trans_le le_self_add
  exact ⟨ha0, ha, hT1_lt, hH1_lt, htower0.1, htower0.2.1⟩

/-- Shifting any 3-point witness `0 < x 0 < x 1 < x 2 ≤ T + 1` into the `T * ω`-block yields
a 4-point tuple `(T * ω, T * ω + x 0, T * ω + x 1, T * ω + x 2)` with top `< H₀`,
all boundary edges `(0, j)` at `edgeLevel3 = 1`, and identical interior `edgeLevel3` values. -/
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
  have hu_succ : ∀ i : Fin 3, u ⟨i.val + 1, by omega⟩ = T * ω + x i := fun i => by
    simp [u]
  have hu_mono : StrictMono u := by
    intro i j hij
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := by have : i.val < j.val := hij; omega
      simp only [u, hi, hj, ↓reduceDIte]
      have hxpos : 0 < x ⟨j.val - 1, by omega⟩ :=
        hx0.trans_le (hx_mono.monotone (Fin.zero_le _))
      exact lt_add_of_pos_right _ hxpos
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

/-- **NEW Explicit witness for `(2, 3, 0)` below `T` (`witness_2_3_0`):**
Taking `y₀` to be the least ordinal `> a₀` with `R 2 a₀ y₀` gives `0 < a₀ < y₀ < T` with
`edgeLevel3 = (2, 3, 0)` (using `not_rowOne_of_least_rowTarget_N` for `¬ R 1 y₀ T`). -/
theorem witness_2_3_0 {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T) :
    ∃ x : Fin 3 → O, StrictMono x ∧ 0 < x 0 ∧ x 2 ≤ T + 1 ∧
      edgeLevel3 R (x 0) (x 1) = 2 ∧
      edgeLevel3 R (x 0) (x 2) = 3 ∧
      edgeLevel3 R (x 1) (x 2) = 0 := by
  have ha0 : 0 < a₀ := (zero_le : (0 : O) ≤ coreBound * ω).trans_lt
    (coreBound_mul_omega_lt_third_source hR ha hr)
  have h2aT : R 2 a₀ T := rows_down_p hR (by decide) (by decide) (by decide) hr
  -- Existence of some `y ∈ (a₀, T)` with `R 2 a₀ y` via `third_target_rowOne_cofinal` + `row_succ_respects`.
  obtain ⟨y₁, hay₁, hy₁T, h1y₁T⟩ :=
    third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) ha hr a₀ ha
  have h2ay₁ : R 2 a₀ y₁ :=
    row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hay₁.le h2aT h1y₁T
  let S : Set O := { y : O | a₀ < y ∧ R 2 a₀ y }
  have hSne : S.Nonempty := ⟨y₁, hay₁, h2ay₁⟩
  let y₀ : O := WellFounded.min wellFounded_lt S hSne
  have hy₀_mem : y₀ ∈ S := WellFounded.min_mem wellFounded_lt S hSne
  have hy₀_le : y₀ ≤ y₁ := le_of_not_gt fun hlt =>
    wf_not_lt_min hSne ⟨hay₁, h2ay₁⟩ hlt
  have hy₀_lt_T : y₀ < T := hy₀_le.trans_lt hy₁T
  have hy₀_least : ∀ z, a₀ < z → z < y₀ → ¬ R 2 a₀ z := fun z haz hzy h2 =>
    wf_not_lt_min hSne ⟨haz, h2⟩ hzy
  let x : Fin 3 → O := ![a₀, y₀, T]
  have hx_mono : StrictMono x := strictMono_vec3 hy₀_mem.1 hy₀_lt_T
  refine ⟨x, hx_mono, ha0, (le_of_lt (lt_add_one T)), ?_, ?_, ?_⟩
  · change edgeLevel3 R a₀ y₀ = 2
    rw [(edgeLevel3_iff_rows hR a₀ y₀).2.1]
    exact ⟨hy₀_mem.2, fun h3 => hy₀_lt_T.not_ge (hT a₀ y₀ hy₀_mem.1 h3)⟩
  · change edgeLevel3 R a₀ T = 3
    exact (edgeLevel3_iff_rows hR a₀ T).1.mpr hr
  · change edgeLevel3 R y₀ T = 0
    rw [(edgeLevel3_iff_rows hR y₀ T).2.2.2]
    exact not_rowOne_of_least_rowTarget_N hR (by decide) (by decide) hy₀_mem.1 hy₀_lt_T
      hy₀_mem.2 hy₀_least

/-- Unconditional elimination of `(2, 3, 0)` in arbitrary 3-point signed minimal tables at `H₀`. -/
theorem no_3pt_2_3_0 {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w') :
    ¬ (edgeLevel3 R (w' 0) (w' 1) = 2 ∧ edgeLevel3 R (w' 0) (w' 2) = 3 ∧ edgeLevel3 R (w' 1) (w' 2) = 0) := by
  rintro ⟨h01, h02, h12⟩
  obtain ⟨x, hx_mono, _, hx2, hx01, hx02, hx12⟩ := witness_2_3_0 hR hT ha hr
  obtain ⟨_, _, hT1_lt, hH1_lt, _, _⟩ := first_row3_pair_bounds hR hT ha hr hmin
  have hx_real : RealizesTbl R 3 2 T' x :=
    realizesTbl3_of_edgeLevel3_3 hR hw'_mono hw'_real hx_mono
      (hx01.trans h01.symm) (hx02.trans h02.symm) (hx12.trans h12.symm)
  exact ((hx2.trans_lt hT1_lt).trans hH1_lt).not_ge (hT'.2 x hx_real)

/-- Unconditional elimination of interior `(2, 3, 0)` in 4-point pure-block signed minimal tables at `H₀`. -/
theorem no_4pt_pureBlock_2_3_0 {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1) :
    ¬ (edgeLevel3 R (w' 1) (w' 2) = 2 ∧ edgeLevel3 R (w' 1) (w' 3) = 3 ∧ edgeLevel3 R (w' 2) (w' 3) = 0) := by
  rintro ⟨h12, h13, h23⟩
  obtain ⟨x, hx_mono, hx0, hx2, hx01, hx02, hx12⟩ := witness_2_3_0 hR hT ha hr
  have hlift := lift_3pt_to_4pt_pureBlock hR hT ha hr hmin hx_mono hx0 hx2
  let u : Fin 4 → O := fun i =>
    if _h0 : i.val = 0 then T * ω else T * ω + x ⟨i.val - 1, by omega⟩
  have hu_real : RealizesTbl R 3 3 T' u :=
    realizesTbl3_of_edgeLevel3_4 hR hw'_mono hw'_real hlift.1
      ((hlift.2.2.1 1 (by decide)).trans (hbdry 1 (by decide)).symm)
      ((hlift.2.2.1 2 (by decide)).trans (hbdry 2 (by decide)).symm)
      ((hlift.2.2.1 3 (by decide)).trans (hbdry 3 (by decide)).symm)
      ((hlift.2.2.2 0 1 (by decide)).trans (hx01.trans h12.symm))
      ((hlift.2.2.2 0 2 (by decide)).trans (hx02.trans h13.symm))
      ((hlift.2.2.2 1 2 (by decide)).trans (hx12.trans h23.symm))
  exact hlift.2.1.not_ge (hT'.2 u hu_real)

end ExplicitWitnesses

/-! ### 4. Unconditional `posPart`-Minimality Surgery Eliminating `(3,3,0)`, `(3,2,0)`, `(3,2,2)` (3-Point) -/

section ThreePointSurgery

private lemma satPos_posPart_preserves {R : Rows} {m : ℕ} {T' : TblN 3 (m + 1)}
    {w' u : Fin (m + 1) → O} (hw'_real : RealizesTbl R 3 m T' w')
    (hu : SatPos R 3 m (Walls3GlobalBoundBarrier.posPart T') u)
    {i j : Fin (m + 1)} {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hr : R k (w' i) (w' j)) :
    R k (u i) (u j) := by
  let r : Fin 3 := ⟨k - 1, by omega⟩
  have hrk : r.val + 1 = k := by simp [r]; omega
  have hpos : Walls3GlobalBoundBarrier.posPart T' i j r = true := by
    have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw'_real i) j)) r
    simp only [Walls3GlobalBoundBarrier.posPart]
    rw [← hEq]
    simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
      decide_eq_true_eq, hrk]
    exact hr
  simpa only [hrk] using hu.2 i j r hpos

/-- **NEW Unconditional elimination of `(3, 3, 0)` in arbitrary 3-point signed minimal tables (`no_3pt_3_3_0`):**
From any `posPart` witness `u` with `u 2 < H₀`, replacing `u 1` by the least `x₁ > u 0` with
`R 3 (u 0) x₁` forces `¬ R 1 x₁ (u 2)` via `not_rowOne_of_least_rowTarget_N`, realizing `(3,3,0)` at `u 2 < H₀`. -/
theorem no_3pt_3_3_0 {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w') :
    ¬ (edgeLevel3 R (w' 0) (w' 1) = 3 ∧ edgeLevel3 R (w' 0) (w' 2) = 3 ∧ edgeLevel3 R (w' 1) (w' 2) = 0) := by
  rintro ⟨h01, h02, h12⟩
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  have hu3_01 : R 3 (u 0) (u 1) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h01)
  have hu3_02 : R 3 (u 0) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h02)
  let S : Set O := { x : O | u 0 < x ∧ R 3 (u 0) x }
  have hSne : S.Nonempty := ⟨u 1, hu_sat.1 (by decide : (0 : Fin 3) < 1), hu3_01⟩
  let x₁ : O := WellFounded.min wellFounded_lt S hSne
  have hx₁_mem : x₁ ∈ S := WellFounded.min_mem wellFounded_lt S hSne
  have hx₁_le : x₁ ≤ u 1 := le_of_not_gt fun hlt =>
    wf_not_lt_min hSne ⟨hu_sat.1 (by decide : (0 : Fin 3) < 1), hu3_01⟩ hlt
  have hx₁_lt_u2 : x₁ < u 2 := hx₁_le.trans_lt (hu_sat.1 (by decide : (1 : Fin 3) < 2))
  have hx₁_least : ∀ z, u 0 < z → z < x₁ → ¬ R 3 (u 0) z := fun z h0z hzx h3 =>
    wf_not_lt_min hSne ⟨h0z, h3⟩ hzx
  let v : Fin 3 → O := ![u 0, x₁, u 2]
  have hv_mono : StrictMono v := strictMono_vec3 hx₁_mem.1 hx₁_lt_u2
  have hv_real : RealizesTbl R 3 2 T' v :=
    realizesTbl3_of_edgeLevel3_3 hR hw'_mono hw'_real hv_mono
      (((edgeLevel3_iff_rows hR _ _).1.mpr hx₁_mem.2).trans h01.symm)
      (((edgeLevel3_iff_rows hR _ _).1.mpr hu3_02).trans h02.symm)
      (((edgeLevel3_iff_rows hR _ _).2.2.2.mpr
        (not_rowOne_of_least_rowTarget_N hR (by decide) (by decide) hx₁_mem.1 hx₁_lt_u2 hx₁_mem.2 hx₁_least)).trans h12.symm)
  exact hu_lt.not_ge (by simpa [v] using hT'.2 v hv_real)

/-- **NEW Unconditional elimination of `(3, 2, 0)` in arbitrary 3-point signed minimal tables (`no_3pt_3_2_0`):**
From any `posPart` witness `u` with `u 2 < H₀`, taking `x₁` = least `> u 0` with `R 3 (u 0) x₁`
and `y` = least `> x₁` with `R 2 (u 0) y` gives `(u 0, x₁, y)` realizing `(3, 2, 0)` at `y ≤ u 2 < H₀`. -/
theorem no_3pt_3_2_0 {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w') :
    ¬ (edgeLevel3 R (w' 0) (w' 1) = 3 ∧ edgeLevel3 R (w' 0) (w' 2) = 2 ∧ edgeLevel3 R (w' 1) (w' 2) = 0) := by
  rintro ⟨h01, h02, h12⟩
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  have hu3_01 : R 3 (u 0) (u 1) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h01)
  have hu2_02 : R 2 (u 0) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).2.1.mp h02).1
  let S₁ : Set O := { x : O | u 0 < x ∧ R 3 (u 0) x }
  have hS₁ne : S₁.Nonempty := ⟨u 1, hu_sat.1 (by decide : (0 : Fin 3) < 1), hu3_01⟩
  let x₁ : O := WellFounded.min wellFounded_lt S₁ hS₁ne
  have hx₁_mem : x₁ ∈ S₁ := WellFounded.min_mem wellFounded_lt S₁ hS₁ne
  have hx₁_le : x₁ ≤ u 1 := le_of_not_gt fun hlt =>
    wf_not_lt_min hS₁ne ⟨hu_sat.1 (by decide : (0 : Fin 3) < 1), hu3_01⟩ hlt
  have hx₁_lt_u2 : x₁ < u 2 := hx₁_le.trans_lt (hu_sat.1 (by decide : (1 : Fin 3) < 2))
  have hx₁_least : ∀ z, u 0 < z → z < x₁ → ¬ R 3 (u 0) z := fun z h0z hzx h3 =>
    wf_not_lt_min hS₁ne ⟨h0z, h3⟩ hzx
  let S₂ : Set O := { y : O | x₁ < y ∧ R 2 (u 0) y }
  have hS₂ne : S₂.Nonempty := ⟨u 2, hx₁_lt_u2, hu2_02⟩
  let y : O := WellFounded.min wellFounded_lt S₂ hS₂ne
  have hy_mem : y ∈ S₂ := WellFounded.min_mem wellFounded_lt S₂ hS₂ne
  have hy_le : y ≤ u 2 := le_of_not_gt fun hlt =>
    wf_not_lt_min hS₂ne ⟨hx₁_lt_u2, hu2_02⟩ hlt
  have hy_least : ∀ z, x₁ < z → z < y → ¬ R 2 (u 0) z := fun z hxz hzy h2 =>
    wf_not_lt_min hS₂ne ⟨hxz, h2⟩ hzy
  let v : Fin 3 → O := ![u 0, x₁, y]
  have hv_mono : StrictMono v := strictMono_vec3 hx₁_mem.1 hy_mem.1
  have hv_real : RealizesTbl R 3 2 T' v :=
    realizesTbl3_of_edgeLevel3_3 hR hw'_mono hw'_real hv_mono
      (((edgeLevel3_iff_rows hR _ _).1.mpr hx₁_mem.2).trans h01.symm)
      (((edgeLevel3_iff_rows hR _ _).2.1.mpr
        ⟨hy_mem.2, not_rowThree_of_least_rowTwo_above hR hx₁_mem.1 hy_mem.1 hy_least⟩).trans h02.symm)
      (((edgeLevel3_iff_rows hR _ _).2.2.2.mpr
        (not_rowOne_of_least_rowTarget_N hR (by decide) (by decide) hx₁_mem.1 hy_mem.1 hx₁_mem.2 hx₁_least)).trans h12.symm)
  exact (hy_le.trans_lt hu_lt).not_ge (by simpa [v] using hT'.2 v hv_real)

/-- **NEW Unconditional elimination of `(3, 2, 2)` in arbitrary 3-point signed minimal tables (`no_3pt_3_2_2`):**
From any `posPart` witness `u` with `u 2 < H₀`, taking `y` = least `> u 1` with `R 2 (u 1) y`
gives `(u 0, u 1, y)` realizing `(3, 2, 2)` at `y ≤ u 2 < H₀` via `not_rowThree_of_least_rowTwo_mid`. -/
theorem no_3pt_3_2_2 {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w') :
    ¬ (edgeLevel3 R (w' 0) (w' 1) = 3 ∧ edgeLevel3 R (w' 0) (w' 2) = 2 ∧ edgeLevel3 R (w' 1) (w' 2) = 2) := by
  rintro ⟨h01, h02, h12⟩
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  have hu3_01 : R 3 (u 0) (u 1) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h01)
  have hu2_12 : R 2 (u 1) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).2.1.mp h12).1
  let S : Set O := { y : O | u 1 < y ∧ R 2 (u 1) y }
  have hSne : S.Nonempty := ⟨u 2, hu_sat.1 (by decide : (1 : Fin 3) < 2), hu2_12⟩
  let y : O := WellFounded.min wellFounded_lt S hSne
  have hy_mem : y ∈ S := WellFounded.min_mem wellFounded_lt S hSne
  have hy_le : y ≤ u 2 := le_of_not_gt fun hlt =>
    wf_not_lt_min hSne ⟨hu_sat.1 (by decide : (1 : Fin 3) < 2), hu2_12⟩ hlt
  have hy_least : ∀ z, u 1 < z → z < y → ¬ R 2 (u 1) z := fun z h1z hzy h2 =>
    wf_not_lt_min hSne ⟨h1z, h2⟩ hzy
  have hnot3_0y : ¬ R 3 (u 0) y :=
    not_rowThree_of_least_rowTwo_mid hR (hu_sat.1 (by decide : (0 : Fin 3) < 1)) hy_mem.1 hy_mem.2 hy_least
  have h2_0y : R 2 (u 0) y :=
    rows_trans_p hR (by decide) (by decide)
      (rows_down_p hR (by decide) (by decide) (by decide) hu3_01) hy_mem.2
  have hnot3_1y : ¬ R 3 (u 1) y := fun h3_1y =>
    hnot3_0y (rows_trans_p hR (by decide) (by decide) hu3_01 h3_1y)
  let v : Fin 3 → O := ![u 0, u 1, y]
  have hv_mono : StrictMono v := strictMono_vec3 (hu_sat.1 (by decide : (0 : Fin 3) < 1)) hy_mem.1
  have hv_real : RealizesTbl R 3 2 T' v :=
    realizesTbl3_of_edgeLevel3_3 hR hw'_mono hw'_real hv_mono
      (((edgeLevel3_iff_rows hR _ _).1.mpr hu3_01).trans h01.symm)
      (((edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨h2_0y, hnot3_0y⟩).trans h02.symm)
      (((edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨hy_mem.2, hnot3_1y⟩).trans h12.symm)
  exact (hy_le.trans_lt hu_lt).not_ge (by simpa [v] using hT'.2 v hv_real)

end ThreePointSurgery

/-! ### 5. Unconditional `posPart`-Minimality Surgery Eliminating `(3,3,0)`, `(3,2,0)`, `(3,2,2)` (4-Point Pure-Block) -/

section FourPointSurgery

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

/-- **NEW Unconditional elimination of interior `(3, 3, 0)` in 4-point pure-block signed minimal tables.** -/
theorem no_4pt_pureBlock_3_3_0 {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1) :
    ¬ (edgeLevel3 R (w' 1) (w' 2) = 3 ∧ edgeLevel3 R (w' 1) (w' 3) = 3 ∧ edgeLevel3 R (w' 2) (w' 3) = 0) := by
  rintro ⟨h12, h13, h23⟩
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  have hu1_01 : R 1 (u 0) (u 1) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 1 (by decide))).1
  have hu1_03 : R 1 (u 0) (u 3) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 3 (by decide))).1
  have hu3_12 : R 3 (u 1) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h12)
  have hu3_13 : R 3 (u 1) (u 3) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h13)
  let S : Set O := { x : O | u 1 < x ∧ R 3 (u 1) x }
  have hSne : S.Nonempty := ⟨u 2, hu_sat.1 (by decide : (1 : Fin 4) < 2), hu3_12⟩
  let x₂ : O := WellFounded.min wellFounded_lt S hSne
  have hx₂_mem : x₂ ∈ S := WellFounded.min_mem wellFounded_lt S hSne
  have hx₂_le : x₂ ≤ u 2 := le_of_not_gt fun hlt =>
    wf_not_lt_min hSne ⟨hu_sat.1 (by decide : (1 : Fin 4) < 2), hu3_12⟩ hlt
  have hx₂_lt_u3 : x₂ < u 3 := hx₂_le.trans_lt (hu_sat.1 (by decide : (2 : Fin 4) < 3))
  have hx₂_least : ∀ z, u 1 < z → z < x₂ → ¬ R 3 (u 1) z := fun z h1z hzx h3 =>
    wf_not_lt_min hSne ⟨h1z, h3⟩ hzx
  have hL := rowOneLaws_N hR (by decide)
  have hroot_le : root (R 1) (u 0) ≤ u 0 := rows_le_p hR (by decide) (root_mem hL (u 0))
  have hu01 : u 0 < u 1 := hu_sat.1 (by decide : (0 : Fin 4) < 1)
  have hu1_0x2 : R 1 (u 0) x₂ :=
    rows_trans_p hR le_rfl (by decide) hu1_01
      (rows_down_p hR le_rfl (by decide) (by decide) hx₂_mem.2)
  let v : Fin 4 → O := ![root (R 1) (u 0), u 1, x₂, u 3]
  have hv_mono : StrictMono v := strictMono_vec4 (hroot_le.trans_lt hu01) hx₂_mem.1 hx₂_lt_u3
  have hv_real : RealizesTbl R 3 3 T' v :=
    realizesTbl3_of_edgeLevel3_4 hR hw'_mono hw'_real hv_mono
      ((root_bdry_edgeLevel3 hR hu1_01 hu01).trans (hbdry 1 (by decide)).symm)
      ((root_bdry_edgeLevel3 hR hu1_0x2 (hu01.trans hx₂_mem.1)).trans (hbdry 2 (by decide)).symm)
      ((root_bdry_edgeLevel3 hR hu1_03 (hu_sat.1 (by decide : (0 : Fin 4) < 3))).trans (hbdry 3 (by decide)).symm)
      (((edgeLevel3_iff_rows hR _ _).1.mpr hx₂_mem.2).trans h12.symm)
      (((edgeLevel3_iff_rows hR _ _).1.mpr hu3_13).trans h13.symm)
      (((edgeLevel3_iff_rows hR _ _).2.2.2.mpr
        (not_rowOne_of_least_rowTarget_N hR (by decide) (by decide) hx₂_mem.1 hx₂_lt_u3 hx₂_mem.2 hx₂_least)).trans h23.symm)
  exact hu_lt.not_ge (by simpa [v] using hT'.2 v hv_real)

/-- **NEW Unconditional elimination of interior `(3, 2, 0)` in 4-point pure-block signed minimal tables.** -/
theorem no_4pt_pureBlock_3_2_0 {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1) :
    ¬ (edgeLevel3 R (w' 1) (w' 2) = 3 ∧ edgeLevel3 R (w' 1) (w' 3) = 2 ∧ edgeLevel3 R (w' 2) (w' 3) = 0) := by
  rintro ⟨h12, h13, h23⟩
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  have hu1_01 : R 1 (u 0) (u 1) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 1 (by decide))).1
  have hu3_12 : R 3 (u 1) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h12)
  have hu2_13 : R 2 (u 1) (u 3) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).2.1.mp h13).1
  let S₁ : Set O := { x : O | u 1 < x ∧ R 3 (u 1) x }
  have hS₁ne : S₁.Nonempty := ⟨u 2, hu_sat.1 (by decide : (1 : Fin 4) < 2), hu3_12⟩
  let x₂ : O := WellFounded.min wellFounded_lt S₁ hS₁ne
  have hx₂_mem : x₂ ∈ S₁ := WellFounded.min_mem wellFounded_lt S₁ hS₁ne
  have hx₂_le : x₂ ≤ u 2 := le_of_not_gt fun hlt =>
    wf_not_lt_min hS₁ne ⟨hu_sat.1 (by decide : (1 : Fin 4) < 2), hu3_12⟩ hlt
  have hx₂_lt_u3 : x₂ < u 3 := hx₂_le.trans_lt (hu_sat.1 (by decide : (2 : Fin 4) < 3))
  have hx₂_least : ∀ z, u 1 < z → z < x₂ → ¬ R 3 (u 1) z := fun z h1z hzx h3 =>
    wf_not_lt_min hS₁ne ⟨h1z, h3⟩ hzx
  let S₂ : Set O := { y : O | x₂ < y ∧ R 2 (u 1) y }
  have hS₂ne : S₂.Nonempty := ⟨u 3, hx₂_lt_u3, hu2_13⟩
  let y : O := WellFounded.min wellFounded_lt S₂ hS₂ne
  have hy_mem : y ∈ S₂ := WellFounded.min_mem wellFounded_lt S₂ hS₂ne
  have hy_le : y ≤ u 3 := le_of_not_gt fun hlt =>
    wf_not_lt_min hS₂ne ⟨hx₂_lt_u3, hu2_13⟩ hlt
  have hy_least : ∀ z, x₂ < z → z < y → ¬ R 2 (u 1) z := fun z hxz hzy h2 =>
    wf_not_lt_min hS₂ne ⟨hxz, h2⟩ hzy
  have hL := rowOneLaws_N hR (by decide)
  have hroot_le : root (R 1) (u 0) ≤ u 0 := rows_le_p hR (by decide) (root_mem hL (u 0))
  have hu01 : u 0 < u 1 := hu_sat.1 (by decide : (0 : Fin 4) < 1)
  have hu1_0x2 : R 1 (u 0) x₂ :=
    rows_trans_p hR le_rfl (by decide) hu1_01
      (rows_down_p hR le_rfl (by decide) (by decide) hx₂_mem.2)
  have hu1_0y : R 1 (u 0) y :=
    rows_trans_p hR le_rfl (by decide) hu1_01
      (rows_down_p hR le_rfl (by decide) (by decide) hy_mem.2)
  let v : Fin 4 → O := ![root (R 1) (u 0), u 1, x₂, y]
  have hv_mono : StrictMono v := strictMono_vec4 (hroot_le.trans_lt hu01) hx₂_mem.1 hy_mem.1
  have hv_real : RealizesTbl R 3 3 T' v :=
    realizesTbl3_of_edgeLevel3_4 hR hw'_mono hw'_real hv_mono
      ((root_bdry_edgeLevel3 hR hu1_01 hu01).trans (hbdry 1 (by decide)).symm)
      ((root_bdry_edgeLevel3 hR hu1_0x2 (hu01.trans hx₂_mem.1)).trans (hbdry 2 (by decide)).symm)
      ((root_bdry_edgeLevel3 hR hu1_0y ((hu01.trans hx₂_mem.1).trans hy_mem.1)).trans (hbdry 3 (by decide)).symm)
      (((edgeLevel3_iff_rows hR _ _).1.mpr hx₂_mem.2).trans h12.symm)
      (((edgeLevel3_iff_rows hR _ _).2.1.mpr
        ⟨hy_mem.2, not_rowThree_of_least_rowTwo_above hR hx₂_mem.1 hy_mem.1 hy_least⟩).trans h13.symm)
      (((edgeLevel3_iff_rows hR _ _).2.2.2.mpr
        (not_rowOne_of_least_rowTarget_N hR (by decide) (by decide) hx₂_mem.1 hy_mem.1 hx₂_mem.2 hx₂_least)).trans h23.symm)
  exact (hy_le.trans_lt hu_lt).not_ge (by simpa [v] using hT'.2 v hv_real)

/-- **NEW Unconditional elimination of interior `(3, 2, 2)` in 4-point pure-block signed minimal tables.** -/
theorem no_4pt_pureBlock_3_2_2 {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1) :
    ¬ (edgeLevel3 R (w' 1) (w' 2) = 3 ∧ edgeLevel3 R (w' 1) (w' 3) = 2 ∧ edgeLevel3 R (w' 2) (w' 3) = 2) := by
  rintro ⟨h12, h13, h23⟩
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  have hu1_01 : R 1 (u 0) (u 1) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 1 (by decide))).1
  have hu1_02 : R 1 (u 0) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 2 (by decide))).1
  have hu3_12 : R 3 (u 1) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h12)
  have hu2_23 : R 2 (u 2) (u 3) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).2.1.mp h23).1
  let S : Set O := { y : O | u 2 < y ∧ R 2 (u 2) y }
  have hSne : S.Nonempty := ⟨u 3, hu_sat.1 (by decide : (2 : Fin 4) < 3), hu2_23⟩
  let y : O := WellFounded.min wellFounded_lt S hSne
  have hy_mem : y ∈ S := WellFounded.min_mem wellFounded_lt S hSne
  have hy_le : y ≤ u 3 := le_of_not_gt fun hlt =>
    wf_not_lt_min hSne ⟨hu_sat.1 (by decide : (2 : Fin 4) < 3), hu2_23⟩ hlt
  have hy_least : ∀ z, u 2 < z → z < y → ¬ R 2 (u 2) z := fun z h2z hzy h2 =>
    wf_not_lt_min hSne ⟨h2z, h2⟩ hzy
  have hnot3_1y : ¬ R 3 (u 1) y :=
    not_rowThree_of_least_rowTwo_mid hR (hu_sat.1 (by decide : (1 : Fin 4) < 2)) hy_mem.1 hy_mem.2 hy_least
  have h2_1y : R 2 (u 1) y :=
    rows_trans_p hR (by decide) (by decide)
      (rows_down_p hR (by decide) (by decide) (by decide) hu3_12) hy_mem.2
  have hnot3_2y : ¬ R 3 (u 2) y := fun h3_2y =>
    hnot3_1y (rows_trans_p hR (by decide) (by decide) hu3_12 h3_2y)
  have hL := rowOneLaws_N hR (by decide)
  have hroot_le : root (R 1) (u 0) ≤ u 0 := rows_le_p hR (by decide) (root_mem hL (u 0))
  have hu01 : u 0 < u 1 := hu_sat.1 (by decide : (0 : Fin 4) < 1)
  have hu12 : u 1 < u 2 := hu_sat.1 (by decide : (1 : Fin 4) < 2)
  have hu1_0y : R 1 (u 0) y :=
    rows_trans_p hR le_rfl (by decide) hu1_02
      (rows_down_p hR le_rfl (by decide) (by decide) hy_mem.2)
  let v : Fin 4 → O := ![root (R 1) (u 0), u 1, u 2, y]
  have hv_mono : StrictMono v := strictMono_vec4 (hroot_le.trans_lt hu01) hu12 hy_mem.1
  have hv_real : RealizesTbl R 3 3 T' v :=
    realizesTbl3_of_edgeLevel3_4 hR hw'_mono hw'_real hv_mono
      ((root_bdry_edgeLevel3 hR hu1_01 hu01).trans (hbdry 1 (by decide)).symm)
      ((root_bdry_edgeLevel3 hR hu1_02 (hu01.trans hu12)).trans (hbdry 2 (by decide)).symm)
      ((root_bdry_edgeLevel3 hR hu1_0y ((hu01.trans hu12).trans hy_mem.1)).trans (hbdry 3 (by decide)).symm)
      (((edgeLevel3_iff_rows hR _ _).1.mpr hu3_12).trans h12.symm)
      (((edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨h2_1y, hnot3_1y⟩).trans h13.symm)
      (((edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨hy_mem.2, hnot3_2y⟩).trans h23.symm)
  exact (hy_le.trans_lt hu_lt).not_ge (by simpa [v] using hT'.2 v hv_real)

end FourPointSurgery

/-! ### 6. Complete 64 → 4 (and 64 → 3 at Limit `H₀`) Reduction With Zero `hhas3` Hypothesis -/

section CompleteReduction

/-- The 4 surviving edge-level profiles out of all `4³ = 64` profiles for 3-point signed minimal
tables and 4-point pure-block interior triples at `IsLeastNonPosWall R 3 H₀`. -/
def FinalResidualProfile3 (p q r : ℕ) : Prop :=
  (p = 3 ∧ q = 1 ∧ r = 0) ∨
  (p = 3 ∧ q = 2 ∧ r = 1) ∨
  (p = 3 ∧ q = 3 ∧ r = 1) ∨
  (p = 3 ∧ q = 3 ∧ r = 2)

/-- The 3 limit-compatible surviving profiles (when `Order.IsSuccLimit H₀`). -/
def FinalLimitResidualProfile3 (p q r : ℕ) : Prop :=
  (p = 3 ∧ q = 2 ∧ r = 1) ∨
  (p = 3 ∧ q = 3 ∧ r = 1) ∨
  (p = 3 ∧ q = 3 ∧ r = 2)

/-- Basic structural constraints on any valid 3-point profile `(p, q, r)` in pure `R_3`. -/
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
    have h_ac : R (min (edgeLevel3 R a b) (edgeLevel3 R b c)) a c :=
      rows_trans_p hR h1 hm3 h_ab h_bc
    exact not_rows_of_edgeLevel3_lt hR h1 hm3 hlt h_ac
  · intro hq1
    have h1ac : R 1 a c := rows_of_edgeLevel3_ge hR le_rfl (by decide) hq1
    have h1ab : R 1 a b := rows_between1_p hR (by decide) hab.le hbc.le h1ac
    by_contra hlt; push Not at hlt
    exact not_rows_of_edgeLevel3_lt hR le_rfl (by decide) hlt h1ab
  · intro hq2 hr1
    have h2ac : R 2 a c := rows_of_edgeLevel3_ge hR (by decide) (by decide) hq2
    have h1bc : R 1 b c := rows_of_edgeLevel3_ge hR le_rfl (by decide) hr1
    have h2ab : R 2 a b := row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hab.le h2ac h1bc
    by_contra hlt; push Not at hlt
    exact not_rows_of_edgeLevel3_lt hR (by decide) (by decide) hlt h2ab
  · intro hq3 hr2
    have h3ac : R 3 a c := rows_of_edgeLevel3_ge hR (by decide) (by decide) hq3
    have h2bc : R 2 b c := rows_of_edgeLevel3_ge hR (by decide) (by decide) hr2
    have h3ab : R 3 a b := row_succ_respects (i := 2) hR (by decide) (by decide) (by decide) hab.le h3ac h2bc
    by_contra hlt; push Not at hlt
    exact not_rows_of_edgeLevel3_lt hR (by decide) (by decide) hlt h3ab

/-- Explicit 3-point witnesses below `T + 1` for the 6 elementary profiles
`(0,0,3)`, `(1,1,3)`, `(2,2,3)`, `(1,3,0)`, `(2,3,1)`, `(3,0,0)`. -/
private lemma elementary_3pt_witness {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    {p q r : ℕ}
    (hcase : (p = 0 ∧ q = 0 ∧ r = 3) ∨ (p = 1 ∧ q = 1 ∧ r = 3) ∨ (p = 2 ∧ q = 2 ∧ r = 3) ∨
             (p = 1 ∧ q = 3 ∧ r = 0) ∨ (p = 2 ∧ q = 3 ∧ r = 1) ∨ (p = 3 ∧ q = 0 ∧ r = 0)) :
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
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(0,0,3)`: `(1, a₀, T)`
    let x : Fin 3 → O := ![1, a₀, T]
    refine ⟨x, ?_, zero_lt_one, le_of_lt (lt_add_one T), ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]; exact h1_lt_a₀.trans ha
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr (h1_wall 1 le_rfl a₀ h1_lt_a₀)
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr (h1_wall 1 le_rfl T (h1_lt_a₀.trans ha))
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
  · -- `(1,1,3)`: `(root (R 1) a₀, a₀, T)`
    have hL := rowOneLaws_N hR (by decide)
    have hroot_mem : R 1 (root (R 1) a₀) a₀ := root_mem hL a₀
    have hroot_le : root (R 1) a₀ ≤ a₀ := rows_le_p hR (by decide) hroot_mem
    have hmin1 : Min1 (R 1) (root (R 1) a₀) := min1_root_N hR (by decide) a₀
    obtain ⟨v₀, _, hv₀a, hv2⟩ := third_source_rowTwo_cofinal hR (by decide) (by decide) (by decide) ha hr 1 h1_lt_a₀
    have hroot_lt : root (R 1) a₀ < a₀ := by
      rcases hroot_le.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        exact hmin1 v₀ (heq.symm ▸ hv₀a) (rows_down_p hR le_rfl (by decide) (by decide) (heq.symm ▸ hv2))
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
  · -- `(2,2,3)`: `(v₀, a₀, T)` with `R 2 v₀ a₀` via `third_source_rowTwo_cofinal`
    obtain ⟨v₀, h1v, hva, h2va⟩ := third_source_rowTwo_cofinal hR (by decide) (by decide) (by decide) ha hr 1 h1_lt_a₀
    have h2vT : R 2 v₀ T :=
      rows_trans_p hR (by decide) (by decide) h2va (rows_down_p hR (by decide) (by decide) (by decide) hr)
    let x : Fin 3 → O := ![v₀, a₀, T]
    refine ⟨x, ?_, zero_lt_one.trans h1v, le_of_lt (lt_add_one T), ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]; exact hva.trans ha
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨h2va, fun h3 => ha.not_ge (hT v₀ a₀ hva h3)⟩
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨h2vT, fun h3 =>
        ha.not_ge (hT v₀ a₀ hva (row_succ_respects (i := 2) hR (by decide) (by decide) (by decide) hva.le h3
          (rows_down_p hR (by decide) (by decide) (by decide) hr)))⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
  · -- `(1,3,0)`: `(a₀, a₀ + 1, T)`
    have ha1T : a₀ + 1 < T :=
      (Proofs.N61.strict_higher_row_target_isLimit hR (by decide) (by decide) ha hr).isSuccPrelimit.succ_lt ha
    let x : Fin 3 → O := ![a₀, a₀ + 1, T]
    refine ⟨x, ?_, ha0, le_of_lt (lt_add_one T), ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (le_of_lt (lt_add_one a₀)) ha1T.le
          (rows_down_p hR le_rfl (by decide) (by decide) hr),
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (lt_add_one a₀)⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr (not_rowOne_succ_left_N hR (by decide) ha1T)
  · -- `(2,3,1)`: `(a₀, y, T)` via `third_target_rowOne_cofinal`
    obtain ⟨y, hay, hyT, h1yT⟩ :=
      third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) ha hr a₀ ha
    have h2ay : R 2 a₀ y :=
      row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hay.le
        (rows_down_p hR (by decide) (by decide) (by decide) hr) h1yT
    let x : Fin 3 → O := ![a₀, y, T]
    refine ⟨x, ?_, ha0, le_of_lt (lt_add_one T), ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]
    · exact (edgeLevel3_iff_rows hR _ _).2.1.mpr ⟨h2ay, fun h3 => hyT.not_ge (hT a₀ y hay h3)⟩
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
    · exact (edgeLevel3_iff_rows hR _ _).2.2.1.mpr ⟨h1yT, fun h2 =>
        hyT.not_ge (hT a₀ y hay (row_succ_respects (i := 2) hR (by decide) (by decide) (by decide) hay.le hr h2))⟩
  · -- `(3,0,0)`: `(a₀, T, T + 1)`
    let x : Fin 3 → O := ![a₀, T, T + 1]
    refine ⟨x, ?_, ha0, le_rfl, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]; exact ha.le
    · exact (edgeLevel3_iff_rows hR _ _).1.mpr hr
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr (hT_wall a₀ ha.le (T + 1) (lt_add_one T))
    · exact (edgeLevel3_iff_rows hR _ _).2.2.2.mpr (hT_wall T le_rfl (T + 1) (lt_add_one T))

/-- Eliminate `(3, 3, 3)` (no negative edge). -/
private lemma no_3pt_3_3_3 {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀) (hw'_real : RealizesTbl R 3 2 T' w') :
    ¬ (edgeLevel3 R (w' 0) (w' 1) = 3 ∧ edgeLevel3 R (w' 0) (w' 2) = 3 ∧ edgeLevel3 R (w' 1) (w' 2) = 3) := by
  rintro ⟨h01, h02, h12⟩
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  obtain ⟨i, j, r, hij, hfalse, _⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').2 u hu_sat hu_lt
  have h3ij : R 3 (w' i) (w' j) := by
    fin_cases i <;> fin_cases j
    all_goals (try exact absurd hij (by decide)); all_goals dsimp only
    · exact (edgeLevel3_iff_rows hR _ _).1.mp h01
    · exact (edgeLevel3_iff_rows hR _ _).1.mp h02
    · exact (edgeLevel3_iff_rows hR _ _).1.mp h12
  have hrij : R (r.val + 1) (w' i) (w' j) := rows_down_p hR (by omega) r.isLt (by decide) h3ij
  have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw'_real i) j)) r
  simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte] at hEq
  have htrue : (T' i j).2 r = true := by rw [← hEq, decide_eq_true_eq]; exact hrij
  simp [htrue] at hfalse

/-- Eliminate `(3, 1, 1)` in arbitrary 3-point signed minimal tables via `(u 0, u 1, u 1 + 1)`. -/
private lemma no_3pt_3_1_1_aux {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w') :
    ¬ (edgeLevel3 R (w' 0) (w' 1) = 3 ∧ edgeLevel3 R (w' 0) (w' 2) = 1 ∧ edgeLevel3 R (w' 1) (w' 2) = 1) := by
  rintro ⟨h01, h02, h12⟩
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  have hu3_01 : R 3 (u 0) (u 1) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h01)
  have hu1_02 : R 1 (u 0) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide) ((edgeLevel3_iff_rows hR _ _).2.2.1.mp h02).1
  have hu1_12 : R 1 (u 1) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide) ((edgeLevel3_iff_rows hR _ _).2.2.1.mp h12).1
  have hu01 : u 0 < u 1 := hu_sat.1 (by decide : (0 : Fin 3) < 1)
  have hu12 : u 1 < u 2 := hu_sat.1 (by decide : (1 : Fin 3) < 2)
  have hu1_succ_le : u 1 + 1 ≤ u 2 := Order.add_one_le_of_lt hu12
  let v : Fin 3 → O := ![u 0, u 1, u 1 + 1]
  have hv_mono : StrictMono v := strictMono_vec3 hu01 (lt_add_one (u 1))
  have hv_real : RealizesTbl R 3 2 T' v :=
    realizesTbl3_of_edgeLevel3_3 hR hw'_mono hw'_real hv_mono
      (((edgeLevel3_iff_rows hR _ _).1.mpr hu3_01).trans h01.symm)
      (((edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (hu01.trans (lt_add_one (u 1))).le hu1_succ_le hu1_02,
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (hu01.trans (lt_add_one (u 1)))⟩).trans h02.symm)
      (((edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (le_of_lt (lt_add_one (u 1))) hu1_succ_le hu1_12,
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (lt_add_one (u 1))⟩).trans h12.symm)
  exact (hu1_succ_le.trans_lt hu_lt).not_ge (by simpa [v] using hT'.2 v hv_real)

/-- `(3, 1, 0)` forces `H₀` to be a successor ordinal `y + 1`. -/
theorem threePt_3_1_0_not_limit {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hlim : Order.IsSuccLimit H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w')
    (hw'_last : w' 2 = H₀) :
    ¬ (edgeLevel3 R (w' 0) (w' 1) = 3 ∧ edgeLevel3 R (w' 0) (w' 2) = 1 ∧ edgeLevel3 R (w' 1) (w' 2) = 0) := by
  rintro ⟨h01, h02, h12⟩
  have h1_02 : R 1 (w' 0) (w' 2) := ((edgeLevel3_iff_rows hR _ _).2.2.1.mp h02).1
  have hnot1_12 : ¬ R 1 (w' 1) (w' 2) := (edgeLevel3_iff_rows hR _ _).2.2.2.mp h12
  obtain ⟨y, hy1, hy1_le, _, hnot1_succ⟩ :=
    exists_succ_first_not_rowOne hR (by decide) (hw'_mono (by decide : (1 : Fin 3) < 2)) hnot1_12
  have hy1_lt : y + 1 < H₀ :=
    lt_of_le_of_ne (hw'_last ▸ hy1_le) fun hEq => not_succLimit_add_one y (hEq ▸ hlim)
  let v : Fin 3 → O := ![w' 0, w' 1, y + 1]
  have hv_mono : StrictMono v :=
    strictMono_vec3 (hw'_mono (by decide : (0 : Fin 3) < 1)) (hy1.trans_lt (lt_add_one y))
  have hv_real : RealizesTbl R 3 2 T' v :=
    realizesTbl3_of_edgeLevel3_3 hR hw'_mono hw'_real hv_mono
      rfl
      (((edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) ((hw'_mono (by decide : (0 : Fin 3) < 1)).trans (hy1.trans_lt (lt_add_one y))).le
          hy1_le h1_02,
         not_rows_ge_two_succ_right_N hR le_rfl (by decide)
          ((hw'_mono (by decide : (0 : Fin 3) < 1)).trans (hy1.trans_lt (lt_add_one y)))⟩).trans h02.symm)
      (((edgeLevel3_iff_rows hR _ _).2.2.2.mpr hnot1_succ).trans h12.symm)
  exact hy1_lt.not_ge (by simpa [v] using hT'.2 v hv_real)

/-- **MAIN SUMMARY THEOREM 1 (Arbitrary 3-Point Tables, Zero `hhas3` Hypothesis):**
Every 3-point signed minimal table for `IsLeastNonPosWall R 3 H₀` has edge-level profile in
`FinalResidualProfile3 := {(3,1,0), (3,2,1), (3,3,1), (3,3,2)}` (60 of 64 profiles eliminated unconditionally). -/
theorem threePoint_reduced_to_4_profiles {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w') :
    FinalResidualProfile3 (edgeLevel3 R (w' 0) (w' 1)) (edgeLevel3 R (w' 0) (w' 2))
      (edgeLevel3 R (w' 1) (w' 2)) := by
  have hhas3 := leastNonPosWall_three_has_row3_edge hR hmin hT' hw'_mono hw'_real
  have hmax3 : edgeLevel3 R (w' 0) (w' 1) = 3 ∨ edgeLevel3 R (w' 0) (w' 2) = 3 ∨
      edgeLevel3 R (w' 1) (w' 2) = 3 := by
    obtain ⟨i, j, hij, h3ij⟩ := hhas3
    fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    · exact Or.inl ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij)
    · exact Or.inr (Or.inl ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
    · exact Or.inr (Or.inr ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
  have hlaw := valid_3pt_edge_laws hR (hw'_mono (by decide : (0 : Fin 3) < 1))
    (hw'_mono (by decide : (1 : Fin 3) < 2))
  obtain ⟨hp3, hq3, hr3, htrans, hbet1, hbet2, hbet3⟩ := hlaw
  obtain ⟨_, _, hT1_lt, hH1_lt, _, _⟩ := first_row3_pair_bounds hR hT ha hr hmin
  have helim_elem : ∀ p q r,
      edgeLevel3 R (w' 0) (w' 1) = p → edgeLevel3 R (w' 0) (w' 2) = q →
      edgeLevel3 R (w' 1) (w' 2) = r →
      ((p = 0 ∧ q = 0 ∧ r = 3) ∨ (p = 1 ∧ q = 1 ∧ r = 3) ∨ (p = 2 ∧ q = 2 ∧ r = 3) ∨
       (p = 1 ∧ q = 3 ∧ r = 0) ∨ (p = 2 ∧ q = 3 ∧ r = 1) ∨ (p = 3 ∧ q = 0 ∧ r = 0)) → False := by
    intro p q r hp hq hr' hc
    obtain ⟨x, hx_mono, _, hx2, hx01, hx02, hx12⟩ := elementary_3pt_witness hR hT ha hr hc
    have hx_real : RealizesTbl R 3 2 T' x := by
      refine realizesTbl3_of_edgeLevel3 hR hw'_mono hw'_real hx_mono fun i j hij => ?_
      fin_cases i <;> fin_cases j <;> simp_all
    exact ((hx2.trans_lt hT1_lt).trans hH1_lt).not_ge (hT'.2 x hx_real)
  generalize hp : edgeLevel3 R (w' 0) (w' 1) = p at *
  generalize hq : edgeLevel3 R (w' 0) (w' 2) = q at *
  generalize hr' : edgeLevel3 R (w' 1) (w' 2) = r at *
  unfold FinalResidualProfile3
  interval_cases p <;> interval_cases q <;> interval_cases r
  all_goals first
    | omega
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    | (exfalso; exact helim_elem _ _ _ rfl rfl rfl (by decide))
    | (exfalso; exact no_3pt_2_3_0 hR hT ha hr hmin hT' hw'_mono hw'_real ⟨hp, hq, hr'⟩)
    | (exfalso; exact no_3pt_3_3_0 hR hmin hT' hw'_mono hw'_real ⟨hp, hq, hr'⟩)
    | (exfalso; exact no_3pt_3_2_0 hR hmin hT' hw'_mono hw'_real ⟨hp, hq, hr'⟩)
    | (exfalso; exact no_3pt_3_2_2 hR hmin hT' hw'_mono hw'_real ⟨hp, hq, hr'⟩)
    | (exfalso; exact no_3pt_3_1_1_aux hR hmin hT' hw'_mono hw'_real ⟨hp, hq, hr'⟩)
    | (exfalso; exact no_3pt_3_3_3 hR hmin hT' hw'_real ⟨hp, hq, hr'⟩)

/-- **MAIN SUMMARY THEOREM 2 (Arbitrary 3-Point Tables at Limit `H₀`):**
When `Order.IsSuccLimit H₀`, only the 3 profiles `{(3,2,1), (3,3,1), (3,3,2)}` survive (61 of 64 eliminated). -/
theorem threePoint_limit_reduced_to_3_profiles {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) (hlim : Order.IsSuccLimit H₀)
    {T' : TblN 3 3} {w' : Fin 3 → O}
    (hT' : IsSignedMinOf R 3 2 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 2 T' w')
    (hw'_last : w' 2 = H₀) :
    FinalLimitResidualProfile3 (edgeLevel3 R (w' 0) (w' 1)) (edgeLevel3 R (w' 0) (w' 2))
      (edgeLevel3 R (w' 1) (w' 2)) := by
  rcases threePoint_reduced_to_4_profiles hR hT ha hr hmin hT' hw'_mono hw'_real with h310 | hrest
  · exact absurd h310 (threePt_3_1_0_not_limit hR hlim hT' hw'_mono hw'_real hw'_last)
  · exact hrest

/-- Eliminate interior `(3, 3, 3)` in 4-point pure-block tables (replacing `u 0` by `root (R 1) (u 0)`). -/
private lemma no_4pt_pureBlock_3_3_3 {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1) :
    ¬ (edgeLevel3 R (w' 1) (w' 2) = 3 ∧ edgeLevel3 R (w' 1) (w' 3) = 3 ∧ edgeLevel3 R (w' 2) (w' 3) = 3) := by
  rintro ⟨h12, h13, h23⟩
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  have hu1_01 : R 1 (u 0) (u 1) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 1 (by decide))).1
  have hu1_02 : R 1 (u 0) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 2 (by decide))).1
  have hu1_03 : R 1 (u 0) (u 3) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 3 (by decide))).1
  have hu3_12 : R 3 (u 1) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h12)
  have hu3_13 : R 3 (u 1) (u 3) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h13)
  have hu3_23 : R 3 (u 2) (u 3) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h23)
  have hL := rowOneLaws_N hR (by decide)
  have hroot_le : root (R 1) (u 0) ≤ u 0 := rows_le_p hR (by decide) (root_mem hL (u 0))
  let v : Fin 4 → O := ![root (R 1) (u 0), u 1, u 2, u 3]
  have hv_mono : StrictMono v :=
    strictMono_vec4 (hroot_le.trans_lt (hu_sat.1 (by decide : (0 : Fin 4) < 1)))
      (hu_sat.1 (by decide : (1 : Fin 4) < 2)) (hu_sat.1 (by decide : (2 : Fin 4) < 3))
  have hv_real : RealizesTbl R 3 3 T' v :=
    realizesTbl3_of_edgeLevel3_4 hR hw'_mono hw'_real hv_mono
      ((root_bdry_edgeLevel3 hR hu1_01 (hu_sat.1 (by decide : (0 : Fin 4) < 1))).trans (hbdry 1 (by decide)).symm)
      ((root_bdry_edgeLevel3 hR hu1_02 (hu_sat.1 (by decide : (0 : Fin 4) < 2))).trans (hbdry 2 (by decide)).symm)
      ((root_bdry_edgeLevel3 hR hu1_03 (hu_sat.1 (by decide : (0 : Fin 4) < 3))).trans (hbdry 3 (by decide)).symm)
      (((edgeLevel3_iff_rows hR _ _).1.mpr hu3_12).trans h12.symm)
      (((edgeLevel3_iff_rows hR _ _).1.mpr hu3_13).trans h13.symm)
      (((edgeLevel3_iff_rows hR _ _).1.mpr hu3_23).trans h23.symm)
  exact hu_lt.not_ge (by simpa [v] using hT'.2 v hv_real)

/-- Eliminate interior `(3, 1, 1)` in 4-point pure-block tables via `(root (R 1) (u 0), u 1, u 2, u 2 + 1)`. -/
private lemma no_4pt_pureBlock_3_1_1_aux {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1) :
    ¬ (edgeLevel3 R (w' 1) (w' 2) = 3 ∧ edgeLevel3 R (w' 1) (w' 3) = 1 ∧ edgeLevel3 R (w' 2) (w' 3) = 1) := by
  rintro ⟨h12, h13, h23⟩
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  have hu1_01 : R 1 (u 0) (u 1) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 1 (by decide))).1
  have hu1_02 : R 1 (u 0) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 2 (by decide))).1
  have hu1_03 : R 1 (u 0) (u 3) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide)
      ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 3 (by decide))).1
  have hu3_12 : R 3 (u 1) (u 2) :=
    satPos_posPart_preserves hw'_real hu_sat (by decide) (by decide) ((edgeLevel3_iff_rows hR _ _).1.mp h12)
  have hu1_13 : R 1 (u 1) (u 3) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide) ((edgeLevel3_iff_rows hR _ _).2.2.1.mp h13).1
  have hu1_23 : R 1 (u 2) (u 3) :=
    satPos_posPart_preserves hw'_real hu_sat le_rfl (by decide) ((edgeLevel3_iff_rows hR _ _).2.2.1.mp h23).1
  have hu01 : u 0 < u 1 := hu_sat.1 (by decide : (0 : Fin 4) < 1)
  have hu12 : u 1 < u 2 := hu_sat.1 (by decide : (1 : Fin 4) < 2)
  have hu23 : u 2 < u 3 := hu_sat.1 (by decide : (2 : Fin 4) < 3)
  have hu2_succ_le : u 2 + 1 ≤ u 3 := Order.add_one_le_of_lt hu23
  have hL := rowOneLaws_N hR (by decide)
  have hroot_le : root (R 1) (u 0) ≤ u 0 := rows_le_p hR (by decide) (root_mem hL (u 0))
  let v : Fin 4 → O := ![root (R 1) (u 0), u 1, u 2, u 2 + 1]
  have hv_mono : StrictMono v := strictMono_vec4 (hroot_le.trans_lt hu01) hu12 (lt_add_one (u 2))
  have hv_real : RealizesTbl R 3 3 T' v :=
    realizesTbl3_of_edgeLevel3_4 hR hw'_mono hw'_real hv_mono
      ((root_bdry_edgeLevel3 hR hu1_01 hu01).trans (hbdry 1 (by decide)).symm)
      ((root_bdry_edgeLevel3 hR hu1_02 (hu01.trans hu12)).trans (hbdry 2 (by decide)).symm)
      ((root_bdry_edgeLevel3 hR
        (rows_between1_p hR (by decide) ((hu01.trans hu12).trans (lt_add_one (u 2))).le hu2_succ_le hu1_03)
        ((hu01.trans hu12).trans (lt_add_one (u 2)))).trans (hbdry 3 (by decide)).symm)
      (((edgeLevel3_iff_rows hR _ _).1.mpr hu3_12).trans h12.symm)
      (((edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (hu12.trans (lt_add_one (u 2))).le hu2_succ_le hu1_13,
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (hu12.trans (lt_add_one (u 2)))⟩).trans h13.symm)
      (((edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (le_of_lt (lt_add_one (u 2))) hu2_succ_le hu1_23,
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (lt_add_one (u 2))⟩).trans h23.symm)
  exact (hu2_succ_le.trans_lt hu_lt).not_ge (by simpa [v] using hT'.2 v hv_real)

/-- Interior `(3, 1, 0)` in 4-point pure-block tables forces `H₀` to be a successor ordinal. -/
theorem fourPt_pureBlock_3_1_0_not_limit {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hlim : Order.IsSuccLimit H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hw'_last : w' 3 = H₀)
    (hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1) :
    ¬ (edgeLevel3 R (w' 1) (w' 2) = 3 ∧ edgeLevel3 R (w' 1) (w' 3) = 1 ∧ edgeLevel3 R (w' 2) (w' 3) = 0) := by
  rintro ⟨h12, h13, h23⟩
  have h1_03 : R 1 (w' 0) (w' 3) := ((edgeLevel3_iff_rows hR _ _).2.2.1.mp (hbdry 3 (by decide))).1
  have h1_13 : R 1 (w' 1) (w' 3) := ((edgeLevel3_iff_rows hR _ _).2.2.1.mp h13).1
  have hnot1_23 : ¬ R 1 (w' 2) (w' 3) := (edgeLevel3_iff_rows hR _ _).2.2.2.mp h23
  obtain ⟨y, hy2, hy1_le, _, hnot1_succ⟩ :=
    exists_succ_first_not_rowOne hR (by decide) (hw'_mono (by decide : (2 : Fin 4) < 3)) hnot1_23
  have hy1_lt : y + 1 < H₀ :=
    lt_of_le_of_ne (hw'_last ▸ hy1_le) fun hEq => not_succLimit_add_one y (hEq ▸ hlim)
  have hw02 : w' 0 < w' 2 := hw'_mono (by decide : (0 : Fin 4) < 2)
  have hw12 : w' 1 < w' 2 := hw'_mono (by decide : (1 : Fin 4) < 2)
  let v : Fin 4 → O := ![w' 0, w' 1, w' 2, y + 1]
  have hv_mono : StrictMono v :=
    strictMono_vec4 (hw'_mono (by decide : (0 : Fin 4) < 1)) hw12 (hy2.trans_lt (lt_add_one y))
  have hv_real : RealizesTbl R 3 3 T' v :=
    realizesTbl3_of_edgeLevel3_4 hR hw'_mono hw'_real hv_mono
      rfl rfl
      (((edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (hw02.trans (hy2.trans_lt (lt_add_one y))).le hy1_le h1_03,
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (hw02.trans (hy2.trans_lt (lt_add_one y)))⟩).trans (hbdry 3 (by decide)).symm)
      rfl
      (((edgeLevel3_iff_rows hR _ _).2.2.1.mpr
        ⟨rows_between1_p hR (by decide) (hw12.trans (hy2.trans_lt (lt_add_one y))).le hy1_le h1_13,
         not_rows_ge_two_succ_right_N hR le_rfl (by decide) (hw12.trans (hy2.trans_lt (lt_add_one y)))⟩).trans h13.symm)
      (((edgeLevel3_iff_rows hR _ _).2.2.2.mpr hnot1_succ).trans h23.symm)
  exact hy1_lt.not_ge (by simpa [v] using hT'.2 v hv_real)

/-- **MAIN SUMMARY THEOREM 3 (4-Point Pure-Block Tables, Zero `hhas3` Hypothesis):**
Every 4-point pure-block signed minimal table starting at `w' 0 = prevWallSup R H₀` has
interior profile in `FinalResidualProfile3 := {(3,1,0), (3,2,1), (3,3,1), (3,3,2)}`
(60 of 64 interior profiles eliminated unconditionally). -/
theorem fourPoint_pureBlock_reduced_to_4_profiles {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hrow1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀) :
    FinalResidualProfile3 (edgeLevel3 R (w' 1) (w' 2)) (edgeLevel3 R (w' 1) (w' 3))
      (edgeLevel3 R (w' 2) (w' 3)) := by
  have hmin1_δ : Min1 (R 1) (prevWallSup R H₀) := leastNonPosWall_sup_min1 hR (by decide) hmin
  have hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1 := by
    intro j hj
    rw [(edgeLevel3_iff_rows hR _ _).2.2.1, hw'0]
    refine ⟨hrow1 j, not_rowTwo_of_min1 hR (by decide) (by decide) hmin1_δ ?_⟩
    rw [← hw'0]
    exact hw'_mono (show (0 : Fin 4) < j from hj)
  have hhas3 := leastNonPosWall_three_has_row3_edge hR hmin hT' hw'_mono hw'_real
  have hmax3 : edgeLevel3 R (w' 1) (w' 2) = 3 ∨ edgeLevel3 R (w' 1) (w' 3) = 3 ∨
      edgeLevel3 R (w' 2) (w' 3) = 3 := by
    obtain ⟨i, j, hij, h3ij⟩ := hhas3
    fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    · exfalso; dsimp only at h3ij; have h1 := hbdry 1 (by decide)
      have h3' : edgeLevel3 R (w' 0) (w' 1) = 3 := (edgeLevel3_iff_rows hR _ _).1.mpr h3ij; omega
    · exfalso; dsimp only at h3ij; have h1 := hbdry 2 (by decide)
      have h3' : edgeLevel3 R (w' 0) (w' 2) = 3 := (edgeLevel3_iff_rows hR _ _).1.mpr h3ij; omega
    · exfalso; dsimp only at h3ij; have h1 := hbdry 3 (by decide)
      have h3' : edgeLevel3 R (w' 0) (w' 3) = 3 := (edgeLevel3_iff_rows hR _ _).1.mpr h3ij; omega
    · exact Or.inl ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij)
    · exact Or.inr (Or.inl ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
    · exact Or.inr (Or.inr ((edgeLevel3_iff_rows hR _ _).1.mpr h3ij))
  have hlaw := valid_3pt_edge_laws hR (hw'_mono (by decide : (1 : Fin 4) < 2))
    (hw'_mono (by decide : (2 : Fin 4) < 3))
  obtain ⟨hp3, hq3, hr3, htrans, hbet1, hbet2, hbet3⟩ := hlaw
  have helim_elem : ∀ p q r,
      edgeLevel3 R (w' 1) (w' 2) = p → edgeLevel3 R (w' 1) (w' 3) = q →
      edgeLevel3 R (w' 2) (w' 3) = r →
      ((p = 0 ∧ q = 0 ∧ r = 3) ∨ (p = 1 ∧ q = 1 ∧ r = 3) ∨ (p = 2 ∧ q = 2 ∧ r = 3) ∨
       (p = 1 ∧ q = 3 ∧ r = 0) ∨ (p = 2 ∧ q = 3 ∧ r = 1) ∨ (p = 3 ∧ q = 0 ∧ r = 0)) → False := by
    intro p q r hp hq hr' hc
    obtain ⟨x, hx_mono, hx0, hx2, hx01, hx02, hx12⟩ := elementary_3pt_witness hR hT ha hr hc
    have hlift := lift_3pt_to_4pt_pureBlock hR hT ha hr hmin hx_mono hx0 hx2
    let u : Fin 4 → O := fun i =>
      if _h0 : i.val = 0 then T * ω else T * ω + x ⟨i.val - 1, by omega⟩
    have hu_real : RealizesTbl R 3 3 T' u :=
      realizesTbl3_of_edgeLevel3_4 hR hw'_mono hw'_real hlift.1
        ((hlift.2.2.1 1 (by decide)).trans (hbdry 1 (by decide)).symm)
        ((hlift.2.2.1 2 (by decide)).trans (hbdry 2 (by decide)).symm)
        ((hlift.2.2.1 3 (by decide)).trans (hbdry 3 (by decide)).symm)
        ((hlift.2.2.2 0 1 (by decide)).trans (hx01.trans hp.symm))
        ((hlift.2.2.2 0 2 (by decide)).trans (hx02.trans hq.symm))
        ((hlift.2.2.2 1 2 (by decide)).trans (hx12.trans hr'.symm))
    exact hlift.2.1.not_ge (hT'.2 u hu_real)
  generalize hp : edgeLevel3 R (w' 1) (w' 2) = p at *
  generalize hq : edgeLevel3 R (w' 1) (w' 3) = q at *
  generalize hr' : edgeLevel3 R (w' 2) (w' 3) = r at *
  unfold FinalResidualProfile3
  interval_cases p <;> interval_cases q <;> interval_cases r
  all_goals first
    | omega
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    | (exfalso; exact helim_elem _ _ _ rfl rfl rfl (by decide))
    | (exfalso; exact no_4pt_pureBlock_2_3_0 hR hT ha hr hmin hT' hw'_mono hw'_real hbdry ⟨hp, hq, hr'⟩)
    | (exfalso; exact no_4pt_pureBlock_3_3_0 hR hmin hT' hw'_mono hw'_real hbdry ⟨hp, hq, hr'⟩)
    | (exfalso; exact no_4pt_pureBlock_3_2_0 hR hmin hT' hw'_mono hw'_real hbdry ⟨hp, hq, hr'⟩)
    | (exfalso; exact no_4pt_pureBlock_3_2_2 hR hmin hT' hw'_mono hw'_real hbdry ⟨hp, hq, hr'⟩)
    | (exfalso; exact no_4pt_pureBlock_3_1_1_aux hR hmin hT' hw'_mono hw'_real hbdry ⟨hp, hq, hr'⟩)
    | (exfalso; exact no_4pt_pureBlock_3_3_3 hR hmin hT' hw'_mono hw'_real hbdry ⟨hp, hq, hr'⟩)

/-- **MAIN SUMMARY THEOREM 4 (4-Point Pure-Block Tables at Limit `H₀`):**
When `Order.IsSuccLimit H₀`, only the 3 interior profiles `{(3,2,1), (3,3,1), (3,3,2)}` survive. -/
theorem fourPoint_pureBlock_limit_reduced_to_3_profiles {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) (hlim : Order.IsSuccLimit H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀) (hw'_mono : StrictMono w') (hw'_real : RealizesTbl R 3 3 T' w')
    (hw'_last : w' 3 = H₀)
    (hrow1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀) :
    FinalLimitResidualProfile3 (edgeLevel3 R (w' 1) (w' 2)) (edgeLevel3 R (w' 1) (w' 3))
      (edgeLevel3 R (w' 2) (w' 3)) := by
  have hmin1_δ : Min1 (R 1) (prevWallSup R H₀) := leastNonPosWall_sup_min1 hR (by decide) hmin
  have hbdry : ∀ j : Fin 4, 0 < j.val → edgeLevel3 R (w' 0) (w' j) = 1 := by
    intro j hj
    rw [(edgeLevel3_iff_rows hR _ _).2.2.1, hw'0]
    refine ⟨hrow1 j, not_rowTwo_of_min1 hR (by decide) (by decide) hmin1_δ ?_⟩
    rw [← hw'0]
    exact hw'_mono (show (0 : Fin 4) < j from hj)
  rcases fourPoint_pureBlock_reduced_to_4_profiles hR hT ha hr hmin hT' hw'_mono hw'_real hrow1 hw'0 with h310 | hrest
  · exact absurd h310 (fourPt_pureBlock_3_1_0_not_limit hR hlim hT' hw'_mono hw'_real hw'_last hbdry)
  · exact hrest

end CompleteReduction

/-! ### 7. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def rOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def rTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def rOmega : NONote := ⟨ONote.oadd rOne.val 1 ONote.zero, by decide⟩
private def rOmegaPlus1 : NONote := ⟨ONote.oadd rOne.val 1 rOne.val, by decide⟩
private def rOmegaSq : NONote := ⟨ONote.oadd rTwo.val 1 ONote.zero, by decide⟩
private def rOmegaSqPlus1 : NONote := ⟨ONote.oadd rTwo.val 1 rOne.val, by decide⟩
private def rOmegaSqPlus2 : NONote := ⟨ONote.oadd rTwo.val 1 rTwo.val, by decide⟩
private def rOmegaPowOmega : NONote := ⟨ONote.oadd rOmega.val 1 ONote.zero, by decide⟩
private def rOmegaPowOmegaPlus1 : NONote := ⟨ONote.oadd rOmega.val 1 rOne.val, by decide⟩

/-- `< ε₀` `R₁`-only illustration of `not_rowOne_of_least_rowTarget_N` at `k = 1`:
for `a ∈ {ω, ω², ω^ω}`, the least `y > a` with `R 1 a y` is `a + 1`, and `endpoint (a + 1) = a + 1`
(so `¬ R 1 (a + 1) b` for all `b > a + 1`, even though `R 1 (ω²) (ω² + 2)` and `R 1 (ω^ω) (ω^ω + ω + 1)`). -/
theorem r1calc_least_rowOne_target_wall :
    endpoint rOmega.val = rOmegaPlus1.val ∧
    endpoint rOmegaPlus1.val = rOmegaPlus1.val ∧
    endpoint rOmegaSq.val = rOmegaSqPlus2.val ∧
    endpoint rOmegaSqPlus1.val = rOmegaSqPlus1.val ∧
    endpoint rOmegaPowOmegaPlus1.val = rOmegaPowOmegaPlus1.val := by
  decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3ResidualProfileElimination

#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.not_rowOne_of_least_rowTarget_N
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.not_rowThree_of_least_rowTwo_above
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.not_rowThree_of_least_rowTwo_mid
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.leastNonPosWall_three_has_row3_edge
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.witness_2_3_0
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.no_3pt_2_3_0
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.no_4pt_pureBlock_2_3_0
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.no_3pt_3_3_0
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.no_3pt_3_2_0
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.no_3pt_3_2_2
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.no_4pt_pureBlock_3_3_0
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.no_4pt_pureBlock_3_2_0
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.no_4pt_pureBlock_3_2_2
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.threePoint_reduced_to_4_profiles
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.threePoint_limit_reduced_to_3_profiles
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.fourPoint_pureBlock_reduced_to_4_profiles
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.fourPoint_pureBlock_limit_reduced_to_3_profiles
#print axioms LogicUnity.CrossRepo.Walls3ResidualProfileElimination.r1calc_least_rowOne_target_wall
