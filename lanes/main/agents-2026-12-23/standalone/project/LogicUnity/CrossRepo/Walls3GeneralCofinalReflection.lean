-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3GeneralCofinalReflection; 21 of 474 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination

/-! (Text of the whole file in the library; not everything it names is kept here.)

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

open Walls3Complete3pt4ptElimination

open LogicUnity.CrossRepo.R3FirstLaws (row_succ_respects third_target_rowOne_cofinal)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. All-Level `rows k` Right-Closure in Pure `R_n` -/

section CofinalClosure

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

end CofinalClosure

end LogicUnity.CrossRepo.Walls3GeneralCofinalReflection
