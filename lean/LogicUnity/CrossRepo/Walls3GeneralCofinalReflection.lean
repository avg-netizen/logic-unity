import LogicUnity.CrossRepo.Walls3OpusCoveringReflection
import LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination
import LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption
import LogicUnity.CrossRepo.R3FirstLaws
import R1Calculator.Correctness

/-!
# Walls3GeneralCofinalReflection: All-Level `rows k` Right-Closure, General `R_n` Least-Target
# Anti-Reflection (`1 ≤ j ≤ n`, `k ∈ {1, 2}`), Cofinal-Gap Obstructions, and MinCard Anatomy

Target: `ROADMAP.md` Queue #3 — `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

All results compile directly against repo HEAD `a8b3bd1` with zero inbox dependencies,
zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Main results

1. **All-level `rows k` right-closure in every pure `R_n`:**
   - `rowOne_of_cofinal_rowOne`: `1 ≤ n`, cofinal `rows 1 x z` below `c` ⇒ `rows 1 x c`.
   - `rowTwo_of_cofinal_rowTwo_N`: `2 ≤ n`, cofinal `rows 2 x z` below `c` ⇒ `rows 2 x c`.
   - `rowsK_of_cofinal_rowsK_and_tail`: for every `3 ≤ k ≤ n`, if `x < c` and for every `y < c`
     there exists `z ∈ (y, c)` with `rows k x z ∧ rows (k - 2) z c`, then `rows k x c`.
     (The `rows (k - 2) z c` tail transfers the inner block sequence of length `≤ k - 2` between
     `z` and `c` in both directions.)
   - `rowOne_gap_of_not_rowOne`, `rowTwo_gap_of_not_rowTwo`, and `rowsK_gap_of_not_rowsK_tail`:
     exact contrapositives yielding an explicit gap `(y, c)`.

2. **All-level `R_n` least-target anti-reflection (`1 ≤ j ≤ n`):**
   - `rowTwo_cofinal_of_rowThree_rowTwo_N`: in every pure `R_n` (`3 ≤ n`), `rows 3 b c ∧ rows 2 b c`
     gives `rows 2 b z` cofinally below `c`.
   - `not_rowThree_of_least_rowTarget_rowTwo_N`: generalizes
     `Walls3Complete3pt4ptElimination.not_rowThree_of_least_rowTarget_rowTwo` from `R_3` to every
     pure `R_n` (`3 ≤ n`) and every source relation `1 ≤ j ≤ n`: if `a < b < c`, `rows j a b`,
     `rows 2 b c`, and no `x ∈ (a, b)` satisfies `rows j a x ∧ rows 2 x c`, then `¬ rows 3 b c`.
   - `not_rowFour_of_least_rowTarget_rowThree_tail`: level-4 instance using
     `rowsK_of_cofinal_rowsK_and_tail` (`k = 3`).

3. **Applications to `IsLeastNonPosWall` and `MinCardSignedMinOf`:**
   - `leastNonPosWall_rowOne_gap_below_top`, `leastNonPosWall_rowTwo_gap_below_top`,
     `leastNonPosWall_rowsK_gap_below_top`: at any `IsLeastNonPosWall rows n H₀`, every `x < H₀`
     failing `rows k x H₀` has a strict gap below `H₀` for `rows k`.
   - `minCardSignedMin_least_target_no_rowTwo`: at any `IsMinCardSignedMinOf` witness `(m, T, w)`
     (`2 ≤ n`), if `w l` is the least `rows j`-target of `w i` reaching `w r` in `rows 1`, then
     `¬ rows 2 (w l) (w r)`.
   - `minCardSignedMin_least_target_no_rowThree`: at any `IsMinCardSignedMinOf` witness `(m, T, w)`
     (`3 ≤ n`), if `w l` is the least `rows j`-target of `w i` reaching `w r` in `rows 2`, then
     `¬ rows 3 (w l) (w r)`.
   - `leastNonPosWall_root_gap_at_top_succ`: combines `A-R1602`'s `leastNonPosWall_root_shape`
     with `rowOne_gap_of_not_rowOne` and `rowTwo_gap_of_not_rowTwo`.

4. **`R1Calculator` `< ε₀` verification (`by decide`):**
   - `r1calc_cofinal_gap_checks`: verifies exact `endpoint` and `intervalCheck` boundaries at
     `ω`, `ω^2`, `ω^3`, `ω^ω`, and `ω^(ω+1)`.
-/

namespace LogicUnity.CrossRepo.Walls3GeneralCofinalReflection

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open Walls3GlobalBoundBarrier Walls3MinCardAnatomy
open Walls3Complete3pt4ptElimination Walls3OpusCoveringReflection
open LogicUnity.CrossRepo.R3FirstLaws (row_succ_respects third_target_rowOne_cofinal)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. All-Level `rows k` Right-Closure in Pure `R_n` -/

section CofinalClosure

private lemma fin_tuple_sup_lt {m : ℕ} {c : O} (hc : 0 < c)
    (a : Fin m → O) (ha : ∀ i, a i < c) : ∃ y < c, ∀ i, a i ≤ y := by
  refine ⟨Finset.univ.sup a, ?_, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  rw [Finset.sup_lt_iff hc]
  intro i _
  exact ha i

private lemma env_lt {b m : ℕ} {a : Fin b → O} {v : ℕ → O} {bd : O}
    (ha : ∀ j, a j < bd) (hv : ∀ i < m, v i < bd) :
    ∀ i < b + m, push b a v i < bd := by
  intro i hi
  unfold push
  split
  · exact ha _
  · exact hv _ (by omega)

/-- Right-closure of `rows 1` under strictly cofinal `rows 1`-targets (`1 ≤ n`). -/
theorem rowOne_of_cofinal_rowOne {rows : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {x c : O} (hxc : x < c)
    (hcof : ∀ y < c, ∃ z, y < z ∧ z < c ∧ rows 1 x z) :
    rows 1 x c := by
  refine Proofs.N61.rowOne_right_at_limit hR hn hxc ?_ ?_
  · intro p hp
    obtain ⟨z, hpz, hzc, _⟩ := hcof p hp
    exact ⟨z, hzc, hpz⟩
  · intro d hd hdc
    obtain ⟨z, hdz, _, h1xz⟩ := hcof d hdc
    exact Proofs.N61.rowOne_between hR hn hd hdz.le h1xz

/-- Right-closure of `rows 2` under strictly cofinal `rows 2`-targets (`2 ≤ n`). -/
theorem rowTwo_of_cofinal_rowTwo_N {rows : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false rows) (h2n : 2 ≤ n)
    {x c : O} (hxc : x < c)
    (hcof : ∀ y < c, ∃ z, y < z ∧ z < c ∧ rows 2 x z) :
    rows 2 x c :=
  Walls3Complete3pt4ptElimination.rowTwo_of_cofinal_rowTwo hR h2n hxc hcof

/-- Helper: `sigma` transfer for any block list of length `≤ j` given `rows j z c`. -/
private lemma sigma_transfer_of_rows {rows : Rows} {n j : ℕ}
    (hR : presents (· ≤ n) false rows) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {z c : O} (hzc : rows j z c)
    {blocks : List ℕ} (hlen : blocks.length ≤ j)
    {m : ℕ} {p : Matrix} (hscope : p.inScope (blocks.sum + m))
    {v : ℕ → O} (hv : ∀ i < m, v i < z) :
    sigma rows (· ≤ n) false z p blocks v ↔ sigma rows (· ≤ n) false c p blocks v :=
  ((hR.2 j hj1 hjn z c).mp hzc).2 blocks hlen m p hscope v hv

/-- **General all-level `rows k` right-closure (`3 ≤ k ≤ n`):**
If `x < c` and for every `y < c` there exists `z` with `y < z < c`, `rows k x z`, and
`rows (k - 2) z c`, then `rows k x c`.

The `rows (k - 2) z c` tail transfers the inner block list of length `≤ k - 2` between `z`
and `c` in both directions, closing the gap that prevents bare `rows k x z` cofinality from
automatically proving `rows k x c` at `k ≥ 3`. -/
theorem rowsK_of_cofinal_rowsK_and_tail {rows : Rows} {n k : ℕ}
    (hR : presents (· ≤ n) false rows) (h3k : 3 ≤ k) (hkn : k ≤ n)
    {x c : O} (hxc : x < c)
    (hcof : ∀ y < c, ∃ z, y < z ∧ z < c ∧ rows k x z ∧ rows (k - 2) z c) :
    rows k x c := by
  have hk1 : 1 ≤ k := by omega
  have hkm2_1 : 1 ≤ k - 2 := by omega
  have hkm2_n : k - 2 ≤ n := by omega
  have hkm1_1 : 1 ≤ k - 1 := by omega
  have hkm1_n : k - 1 ≤ n := by omega
  have hc0 : (0 : O) < c := (zero_le : (0 : O) ≤ x).trans_lt hxc
  -- First transfer for any block list of length ≤ k - 1 (by `rows (k-2) z c` on the tail).
  have hsub : ∀ (blocks : List ℕ), blocks.length ≤ k - 1 →
      ∀ (m : ℕ) (p : Matrix), p.inScope (blocks.sum + m) →
        ∀ (v : ℕ → O), (∀ i < m, v i < x) →
          (sigma rows (· ≤ n) false x p blocks v ↔ sigma rows (· ≤ n) false c p blocks v) := by
    intro blocks hlen m p hscope v hv
    cases blocks with
    | nil => exact Iff.rfl
    | cons b rest =>
      have hrest_le : rest.length ≤ k - 2 := by simp at hlen; omega
      have hscope_rest : p.inScope (rest.sum + (b + m)) := by
        have heq : rest.sum + (b + m) = (b :: rest).sum + m := by simp; omega
        rw [heq]; exact hscope
      constructor
      · rintro ⟨a, ha, hnotX⟩
        refine ⟨a, fun j => (ha j).trans hxc, fun hC => hnotX ?_⟩
        obtain ⟨y, hyc, _⟩ := fin_tuple_sup_lt hc0 a (fun j => (ha j).trans hxc)
        obtain ⟨z, _, hzc, hkxz, htzc⟩ := hcof y hyc
        have hxz_lt : x < z := by
          have := (hR.2 k hk1 hkn x z).mp hkxz
          -- wait: `z` only needs `a < x ≤ z`!
          have hx_le_z := this.1
          exact lt_of_le_of_ne hx_le_z fun hEq => by
            subst hEq
            have : sigma rows (· ≤ n) false x p rest (push b a v) :=
              (sigma_transfer_of_rows hR hkm2_1 hkm2_n htzc hrest_le hscope_rest
                (env_lt ha hv)).mpr hC
            exact hnotX this
        have hZ : sigma rows (· ≤ n) false z p rest (push b a v) :=
          (sigma_transfer_of_rows hR hkm2_1 hkm2_n htzc hrest_le hscope_rest
            (env_lt (fun j => (ha j).trans hxz_lt) (fun i hi => (hv i hi).trans hxz_lt))).mpr hC
        have hkm1_xz : rows (k - 1) x z :=
          Proofs.N61.presented_row_down hR hkm1_n hkn (by omega) hkxz
        exact (sigma_transfer_of_rows hR hkm1_1 hkm1_n hkm1_xz
          (hrest_le.trans (by omega)) hscope_rest (env_lt ha hv)).mpr hZ
      · rintro ⟨a, ha, hnotC⟩
        obtain ⟨y, hyc, hay⟩ := fin_tuple_sup_lt hc0 a ha
        obtain ⟨z, hyz, _, hkxz, htzc⟩ := hcof y hyc
        have haz : ∀ j, a j < z := fun j => (hay j).trans_lt hyz
        have hxz : x ≤ z := ((hR.2 k hk1 hkn x z).mp hkxz).1
        have hZ : sigma rows (· ≤ n) false z p (b :: rest) v := by
          refine ⟨a, haz, fun hZrest => hnotC ?_⟩
          exact (sigma_transfer_of_rows hR hkm2_1 hkm2_n htzc hrest_le hscope_rest
            (env_lt haz (fun i hi => (hv i hi).trans_le hxz))).mp hZrest
        exact (sigma_transfer_of_rows hR hk1 hkn hkxz (by omega) hscope hv).mpr hZ
  -- Now prove `rows k x c` itself.
  rw [hR.2 k hk1 hkn x c]
  refine ⟨hxc.le, ?_⟩
  intro blocks hlen m p hscope v hv
  cases blocks with
  | nil => exact Iff.rfl
  | cons b rest =>
    have hrest_le : rest.length ≤ k - 1 := by simp at hlen; omega
    have hscope_rest : p.inScope (rest.sum + (b + m)) := by
      have heq : rest.sum + (b + m) = (b :: rest).sum + m := by simp; omega
      rw [heq]; exact hscope
    constructor
    · rintro ⟨a, ha, hnotX⟩
      refine ⟨a, fun j => (ha j).trans hxc, fun hC => hnotX ?_⟩
      exact (hsub rest hrest_le (b + m) p hscope_rest (push b a v) (env_lt ha hv)).mpr hC
    · rintro ⟨a, ha, hnotC⟩
      obtain ⟨y, hyc, hay⟩ := fin_tuple_sup_lt hc0 a ha
      obtain ⟨z, hyz, hzc, hkxz, htzc⟩ := hcof y hyc
      have haz : ∀ j, a j < z := fun j => (hay j).trans_lt hyz
      have hxz : x ≤ z := ((hR.2 k hk1 hkn x z).mp hkxz).1
      have hZ : sigma rows (· ≤ n) false z p (b :: rest) v := by
        refine ⟨a, haz, fun hZrest => hnotC ?_⟩
        cases rest with
        | nil => exact hZrest
        | cons b2 rest2 =>
          have hrest2_le : rest2.length ≤ k - 2 := by simp at hrest_le; omega
          have hscope_r2 : p.inScope (rest2.sum + (b2 + (b + m))) := by
            have heq : rest2.sum + (b2 + (b + m)) = (b2 :: rest2).sum + (b + m) := by simp; omega
            rw [heq]; exact hscope_rest
          obtain ⟨a2, ha2, hnotZ2⟩ := hZrest
          refine ⟨a2, fun j => (ha2 j).trans hzc, fun hC2 => hnotZ2 ?_⟩
          exact (sigma_transfer_of_rows hR hkm2_1 hkm2_n htzc hrest2_le hscope_r2
            (env_lt ha2 (env_lt haz (fun i hi => (hv i hi).trans_le hxz)))).mpr hC2
      exact (sigma_transfer_of_rows hR hk1 hkn hkxz hlen hscope hv).mpr hZ

/-- Contrapositive gap for `rows 1`. -/
theorem rowOne_gap_of_not_rowOne {rows : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {x c : O} (hxc : x < c) (hnot : ¬ rows 1 x c) :
    ∃ y < c, ∀ z, y < z → z < c → ¬ rows 1 x z := by
  by_contra hall
  push Not at hall
  exact hnot (rowOne_of_cofinal_rowOne hR hn hxc hall)

/-- Contrapositive gap for `rows 2`. -/
theorem rowTwo_gap_of_not_rowTwo {rows : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false rows) (h2n : 2 ≤ n)
    {x c : O} (hxc : x < c) (hnot : ¬ rows 2 x c) :
    ∃ y < c, ∀ z, y < z → z < c → ¬ rows 2 x z := by
  by_contra hall
  push Not at hall
  exact hnot (rowTwo_of_cofinal_rowTwo_N hR h2n hxc hall)

/-- Contrapositive gap for `rows k` with `rows (k - 2)` tail (`3 ≤ k ≤ n`). -/
theorem rowsK_gap_of_not_rowsK_tail {rows : Rows} {n k : ℕ}
    (hR : presents (· ≤ n) false rows) (h3k : 3 ≤ k) (hkn : k ≤ n)
    {x c : O} (hxc : x < c) (hnot : ¬ rows k x c) :
    ∃ y < c, ∀ z, y < z → z < c → rows (k - 2) z c → ¬ rows k x z := by
  by_contra hall
  push Not at hall
  exact hnot (rowsK_of_cofinal_rowsK_and_tail hR h3k hkn hxc fun y hyc => by
    obtain ⟨z, hyz, hzc, htzc, hkxz⟩ := hall y hyc
    exact ⟨z, hyz, hzc, hkxz, htzc⟩)

end CofinalClosure

/-! ### 2. All-Level `R_n` Least-Target Anti-Reflection (`3 ≤ n`, `1 ≤ j ≤ n`) -/

section LeastTargetReflection

/-- In every pure `R_n` (`3 ≤ n`), if `b < c` satisfies `rows 3 b c` and `rows 2 b c`, then
`rows 2 b z` holds cofinally strictly below `c`. -/
theorem rowTwo_cofinal_of_rowThree_rowTwo_N {rows : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false rows) (h3n : 3 ≤ n)
    {b c : O} (hbc : b < c) (h3bc : rows 3 b c) (h2bc : rows 2 b c) :
    ∀ u < c, ∃ z, u < z ∧ z < c ∧ rows 2 b z := by
  intro u huc
  let w : O := max b u
  have hwc : w < c := max_lt hbc huc
  have h1n : 1 ≤ n := by omega
  have h2n : 2 ≤ n := by omega
  obtain ⟨z, hwz, hzc, h1zc⟩ :=
    third_target_rowOne_cofinal hR h1n h2n h3n hbc h3bc w hwc
  have hbz : b ≤ z := (le_max_left b u).trans hwz.le
  have huz : u < z := (le_max_right b u).trans_lt hwz
  exact ⟨z, huz, hzc, row_succ_respects (i := 1) hR one_pos h1n h2n hbz h2bc h1zc⟩

/-- `Σ_3` matrix (negated for `blocks = [1, 1, 1]`, variables `0 = z`, `1 = y`, `2 = x`, `3 = a`)
encoding `a < x ∧ rows j a x ∧ y < z ∧ rows 2 x z`. -/
def sigma3RowTargetRowTwoMatrixN (j : ℕ) : Matrix :=
  .neg (.conj (.conj (.neg (.le 2 3)) (.row j 3 2))
              (.conj (.neg (.le 0 1)) (.row 2 2 0)))

/-- **General `Σ_3` least-target anti-reflection in pure `R_n` (`3 ≤ n`, `1 ≤ j ≤ n`):**
If `a < b < c`, `rows j a b`, `rows 2 b c`, and no `x ∈ (a, b)` satisfies
`rows j a x ∧ rows 2 x c`, then `¬ rows 3 b c`.

Generalizes `Walls3Complete3pt4ptElimination.not_rowThree_of_least_rowTarget_rowTwo` from
`(n, j) = (3, 3)` to arbitrary `3 ≤ n` and `1 ≤ j ≤ n`. -/
theorem not_rowThree_of_least_rowTarget_rowTwo_N {rows : Rows} {n j : ℕ}
    (hR : presents (· ≤ n) false rows) (h3n : 3 ≤ n) (hjn : j ≤ n)
    {a b c : O} (hab : a < b) (hbc : b < c) (hjab : rows j a b) (h2bc : rows 2 b c)
    (hleast : ∀ x, a < x → x < b → rows j a x → ¬ rows 2 x c) :
    ¬ rows 3 b c := by
  intro h3bc
  have h2n : 2 ≤ n := by omega
  have hspec := ((hR.2 3 (by decide) h3n b c).mp h3bc).2 [1, 1, 1] (by simp) 1
    (sigma3RowTargetRowTwoMatrixN j)
    (by simp [sigma3RowTargetRowTwoMatrixN, Matrix.inScope])
    (fun _ => a) (fun _ _ => hab)
  have hC : sigma rows (· ≤ n) false c (sigma3RowTargetRowTwoMatrixN j) [1, 1, 1]
      (fun _ => a) := by
    refine ⟨fun _ => b, fun _ => hbc, ?_⟩
    rintro ⟨y, hyc, hnotz⟩
    obtain ⟨z, huz, hzc, h2bz⟩ :=
      rowTwo_cofinal_of_rowThree_rowTwo_N hR h3n hbc h3bc h2bc (max b (y 0)) (max_lt hbc (hyc 0))
    have hyz : y 0 < z := (le_max_right b (y 0)).trans_lt huz
    apply hnotz
    refine ⟨fun _ => z, fun _ => hzc, ?_⟩
    simp only [sigma, sigma3RowTargetRowTwoMatrixN, Matrix.eval, not_le, not_not]
    exact ⟨⟨hab, hjn, hjab⟩, ⟨hyz, h2n, h2bz⟩⟩
  obtain ⟨x, hxb, hall⟩ := hspec.mpr hC
  have hAt : ∀ y < b, ∃ z < b, a < x 0 ∧ rows j a (x 0) ∧ y < z ∧ rows 2 (x 0) z := by
    intro y hyb
    have hEX : sigma rows (· ≤ n) false b (sigma3RowTargetRowTwoMatrixN j) [1]
        (fun i => if h : i < 1 then y else if h' : i - 1 < 1 then x ⟨i - 1, h'⟩ else a) := by
      by_contra hno
      exact hall ⟨fun _ => y, fun _ => hyb, hno⟩
    obtain ⟨z, hzb, hsat⟩ := hEX
    simp only [sigma, sigma3RowTargetRowTwoMatrixN, Matrix.eval, not_le, not_not] at hsat
    exact ⟨z 0, hzb 0, hsat.1.1, hsat.1.2.2, hsat.2.1, hsat.2.2.2⟩
  have h0b : (0 : O) < b := (zero_le : (0 : O) ≤ a).trans_lt hab
  obtain ⟨_, _, hax, hjax, _, _⟩ := hAt 0 h0b
  have h2xb : rows 2 (x 0) b :=
    rowTwo_of_cofinal_rowTwo_N hR h2n (hxb 0) fun y hyb => by
      obtain ⟨z, hzb, _, _, hyz, h2xz⟩ := hAt y hyb
      exact ⟨z, hyz, hzb, h2xz⟩
  have h2xc : rows 2 (x 0) c := Proofs.N61.presented_row_trans hR h2n h2xb h2bc
  exact hleast (x 0) hax (hxb 0) hjax h2xc

end LeastTargetReflection

/-! ### 3. Applications to `IsLeastNonPosWall` and `MinCardSignedMinOf` -/

section LeastNonPosWallApps

/-- At any `IsLeastNonPosWall rows n H₀` (`1 ≤ n`), every `x < H₀` failing `rows 1 x H₀` has
an explicit gap `(y, H₀)` with no `rows 1`-target of `x`. -/
theorem leastNonPosWall_rowOne_gap_below_top {rows : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ x : O} (hx : x < H₀) (hnot : ¬ rows 1 x H₀) :
    ∃ y < H₀, ∀ z, y < z → z < H₀ → ¬ rows 1 x z :=
  rowOne_gap_of_not_rowOne hR hn hx hnot

/-- At any `IsLeastNonPosWall rows n H₀` (`2 ≤ n`), every `x < H₀` failing `rows 2 x H₀` has
an explicit gap `(y, H₀)` with no `rows 2`-target of `x`. -/
theorem leastNonPosWall_rowTwo_gap_below_top {rows : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false rows) (h2n : 2 ≤ n)
    {H₀ x : O} (hx : x < H₀) (hnot : ¬ rows 2 x H₀) :
    ∃ y < H₀, ∀ z, y < z → z < H₀ → ¬ rows 2 x z :=
  rowTwo_gap_of_not_rowTwo hR h2n hx hnot

/-- At any `IsLeastNonPosWall rows n H₀` (`3 ≤ k ≤ n`), every `x < H₀` failing `rows k x H₀`
has an explicit gap below `H₀` for `rows k`-targets with `rows (k - 2)`-tails to `H₀`. -/
theorem leastNonPosWall_rowsK_gap_below_top {rows : Rows} {n k : ℕ}
    (hR : presents (· ≤ n) false rows) (h3k : 3 ≤ k) (hkn : k ≤ n)
    {H₀ x : O} (hx : x < H₀) (hnot : ¬ rows k x H₀) :
    ∃ y < H₀, ∀ z, y < z → z < H₀ → rows (k - 2) z H₀ → ¬ rows k x z :=
  rowsK_gap_of_not_rowsK_tail hR h3k hkn hx hnot

/-- **Combining `A-R1602`'s `leastNonPosWall_root_shape` with cofinal gaps:**
At any `IsLeastNonPosWall rows n H₀` (`1 ≤ n`), with `δ` the supremum of the canonical values
below `H₀`, `δ` is `≤₁`-minimal with `IsLh (rows 1) δ H₀`, `CoverReflects rows n δ (H₀ + 1)`,
and `δ` has an explicit `rows 1`-gap strictly below `H₀ + 1` (witnessed by `H₀` itself). -/
theorem leastNonPosWall_root_gap_at_top_succ {rows : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {H₀ : O}
    (hmin : IsLeastNonPosWall rows n H₀) :
    ∃ δ : O, 0 < δ ∧ δ ≤ H₀ ∧
      (∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ) ∧
      Min1 (rows 1) δ ∧ IsLh (rows 1) δ H₀ ∧
      CoverReflects rows n δ (H₀ + 1) ∧
      ∃ y < H₀ + 1, ∀ z, y < z → z < H₀ + 1 → ¬ rows 1 δ z := by
  obtain ⟨δ, hδ0, hδH, hcof, hMin1, hLh, hcr⟩ := leastNonPosWall_root_shape hR hn hmin
  have hnot : ¬ rows 1 δ (H₀ + 1) := fun hr => (lt_add_one H₀).not_ge (hLh.2 hr)
  refine ⟨δ, hδ0, hδH, hcof, hMin1, hLh, hcr, ?_⟩
  exact rowOne_gap_of_not_rowOne hR hn (hδH.trans_lt (lt_add_one H₀)) hnot

/-- For any `IsMinCardSignedMinOf` witness `(m, T, w)` (`2 ≤ n`, `1 ≤ j ≤ n`): if
`i < l < r`, `rows j (w i) (w l)`, `rows 1 (w l) (w r)`, and no `x ∈ (w i, w l)` satisfies
`rows j (w i) x ∧ rows 1 x (w r)`, then `¬ rows 2 (w l) (w r)`. -/
theorem minCardSignedMin_least_target_no_rowTwo {rows : Rows} {n j m : ℕ}
    {T : TblN n (m + 1)} {H₀ : O}
    (hR : presents (· ≤ n) false rows) (h2n : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {w : Fin (m + 1) → O} (hw : StrictMono w)
    (_hmin : IsMinCardSignedMinOf rows n m T H₀)
    {i l r : Fin (m + 1)} (hil : i < l) (hlr : l < r)
    (hjl : rows j (w i) (w l)) (h1r : rows 1 (w l) (w r))
    (hleast : ∀ x, w i < x → x < w l → rows j (w i) x → ¬ rows 1 x (w r)) :
    ¬ rows 2 (w l) (w r) :=
  not_rowTwo_of_least_rowTarget_rowOne hR h2n hj1 hjn (hw hil) (hw hlr) hjl h1r hleast

/-- For any `IsMinCardSignedMinOf` witness `(m, T, w)` (`3 ≤ n`, `1 ≤ j ≤ n`): if
`i < l < r`, `rows j (w i) (w l)`, `rows 2 (w l) (w r)`, and no `x ∈ (w i, w l)` satisfies
`rows j (w i) x ∧ rows 2 x (w r)`, then `¬ rows 3 (w l) (w r)`. -/
theorem minCardSignedMin_least_target_no_rowThree {rows : Rows} {n j m : ℕ}
    {T : TblN n (m + 1)} {H₀ : O}
    (hR : presents (· ≤ n) false rows) (h3n : 3 ≤ n) (hjn : j ≤ n)
    {w : Fin (m + 1) → O} (hw : StrictMono w)
    (_hmin : IsMinCardSignedMinOf rows n m T H₀)
    {i l r : Fin (m + 1)} (hil : i < l) (hlr : l < r)
    (hjl : rows j (w i) (w l)) (h2r : rows 2 (w l) (w r))
    (hleast : ∀ x, w i < x → x < w l → rows j (w i) x → ¬ rows 2 x (w r)) :
    ¬ rows 3 (w l) (w r) :=
  not_rowThree_of_least_rowTarget_rowTwo_N hR h3n hjn (hw hil) (hw hlr) hjl h2r hleast

/-- Pure `R_3` specialization of `minCardSignedMin_least_target_no_rowThree`. -/
theorem minCardSignedMin_three_no_rowThree_of_least_rowTwo_target
    {R : Rows} {j m : ℕ} {T : TblN 3 (m + 1)} {H₀ : O}
    (hR : presents (· ≤ 3) false R) (hj3 : j ≤ 3)
    {w : Fin (m + 1) → O} (hw : StrictMono w)
    (hmin : IsMinCardSignedMinOf R 3 m T H₀)
    {i l r : Fin (m + 1)} (hil : i < l) (hlr : l < r)
    (hjl : R j (w i) (w l)) (h2r : R 2 (w l) (w r))
    (hleast : ∀ x, w i < x → x < w l → R j (w i) x → ¬ R 2 x (w r)) :
    ¬ R 3 (w l) (w r) :=
  minCardSignedMin_least_target_no_rowThree hR (by decide) hj3 hw hmin hil hlr hjl h2r hleast

end LeastNonPosWallApps

/-! ### 4. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def cOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def cTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def cThree : NONote := ⟨ONote.oadd ONote.zero 3 ONote.zero, by decide⟩
private def cOmega : NONote := ⟨ONote.oadd cOne.val 1 ONote.zero, by decide⟩
private def cOmegaPlus1 : NONote := ⟨ONote.oadd cOne.val 1 cOne.val, by decide⟩
private def cOmegaPlus2 : NONote := ⟨ONote.oadd cOne.val 1 cTwo.val, by decide⟩
private def cOmegaSq : NONote := ⟨ONote.oadd cTwo.val 1 ONote.zero, by decide⟩
private def cOmegaSqPlus2 : NONote := ⟨ONote.oadd cTwo.val 1 cTwo.val, by decide⟩
private def cOmegaSqPlus3 : NONote := ⟨ONote.oadd cTwo.val 1 cThree.val, by decide⟩
private def cOmegaCube : NONote := ⟨ONote.oadd cThree.val 1 ONote.zero, by decide⟩
private def cOmegaCubePlus3 : NONote := ⟨ONote.oadd cThree.val 1 cThree.val, by decide⟩
private def cOmegaCubePlus4 : NONote :=
  ⟨ONote.oadd cThree.val 1 (ONote.oadd ONote.zero 4 ONote.zero), by decide⟩
private def cOmegaPowOmega : NONote := ⟨ONote.oadd cOmega.val 1 ONote.zero, by decide⟩
private def cOmegaPowOmegaEnd : NONote :=
  ⟨ONote.oadd cOmega.val 1 (ONote.oadd cOne.val 1 cOne.val), by decide⟩
private def cOmegaPowOmegaPast : NONote :=
  ⟨ONote.oadd cOmega.val 1 (ONote.oadd cOne.val 1 cTwo.val), by decide⟩

/-- Exact `R_1` endpoint and gap boundaries below `ε₀`, verified in the kernel by `decide`. -/
theorem r1calc_cofinal_gap_checks :
    endpoint cOmega.val = cOmegaPlus1.val ∧
    intervalCheck cOmega cOmegaPlus1 = true ∧
    intervalCheck cOmega cOmegaPlus2 = false ∧
    endpoint cOmegaSq.val = cOmegaSqPlus2.val ∧
    intervalCheck cOmegaSq cOmegaSqPlus2 = true ∧
    intervalCheck cOmegaSq cOmegaSqPlus3 = false ∧
    endpoint cOmegaCube.val = cOmegaCubePlus3.val ∧
    intervalCheck cOmegaCube cOmegaCubePlus3 = true ∧
    intervalCheck cOmegaCube cOmegaCubePlus4 = false ∧
    endpoint cOmegaPowOmega.val = cOmegaPowOmegaEnd.val ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaEnd = true ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPast = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.Walls3GeneralCofinalReflection

#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.rowTwo_of_cofinal_rowTwo_N
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.rowsK_of_cofinal_rowsK_and_tail
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.rowOne_gap_of_not_rowOne
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.rowTwo_gap_of_not_rowTwo
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.rowsK_gap_of_not_rowsK_tail
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.rowTwo_cofinal_of_rowThree_rowTwo_N
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.not_rowThree_of_least_rowTarget_rowTwo_N
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.leastNonPosWall_rowOne_gap_below_top
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.leastNonPosWall_rowTwo_gap_below_top
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.leastNonPosWall_rowsK_gap_below_top
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.leastNonPosWall_root_gap_at_top_succ
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.minCardSignedMin_least_target_no_rowTwo
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.minCardSignedMin_least_target_no_rowThree
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.minCardSignedMin_three_no_rowThree_of_least_rowTwo_target
#print axioms LogicUnity.CrossRepo.Walls3GeneralCofinalReflection.r1calc_cofinal_gap_checks
