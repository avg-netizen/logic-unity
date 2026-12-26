-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal; 13 of 1479 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3IsominimalCore

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Walls3IsoCoreDownwardCofinal: Pure-`R_n` Reflection Core, Downward-Closure Desert, and 3-Point Signed-Table Elimination for `WALLS3`

Advances Queue Target 2 (`WALLS3`: `HardWallConverseN 3`, downward closure and cofinality of
`IsoCoreN`) in `ROADMAP.md` (components 1, 3, 6, 9) without raising numerical thresholds alone:

1. **Exact `ReflectsInfN` Characterization of `wallSup` in Pure `R_n` (`n ≥ 1`):**
   - `IsIsoOnN rows n U f` (pure-`R_n` isomorphism on a finite set `U`) and `ReflectsInfN rows n κ`
     (pure-`R_n` `κ <₁ ∞`: every finite `X < κ`, `Y ≥ κ` reflects into `(X, κ)` via an
     `R_n`-isomorphism fixing `X`).
   - `reflectsInfN_iff_rowOne_all`: unconditionally for `presents (· ≤ n) false rows` (`1 ≤ n`),
     `ReflectsInfN rows n κ ↔ ∀ y, κ ≤ y → rows 1 κ y`.
   - `wallSup_isLeast_reflectsInfN`: `wallSup rows` is the exact least ordinal satisfying
     `ReflectsInfN rows n`, and `not_reflectsInfN_of_mem_isoCoreN` excludes all of `IsoCoreN`.

2. **Pure-`R_n` Carlson Theorem 5.12 & `EveryFinsetHasIsoCopyN` Bridge:**
   - `EveryFinsetHasIsoCopyN rows n`: every finite `U : Finset O` admits an `n`-isominimal
     isomorphic copy `U.image e`.
   - `everyFinsetHasIsoCopyN_implies_pointwiseLeast`: any such `e` is automatically the unique
     pointwise-least covering on `U`.
   - `everyFinsetHasIsoCopyN_implies_global_converse`: `EveryFinsetHasIsoCopyN rows n` ALONE
     (without assuming downward closure!) implies:
     * `∀ H, HardWall rows H → H ∈ IsoCoreN rows n`,
     * `∀ H, HardWall rows H → H ∈ PosMinSet rows n` (`HardWallConverseN n`),
     * `wallSup rows = coreBoundN n`,
     * `SignedMinSet rows n = PosMinSet rows n` (global equality),
     * `IsoCoreN rows n` is cofinal in `coreBoundN n`.
   - `core_least_outside_reflectsInfN`: pure-`R_n` Carlson Theorem 5.12 (downward closure +
     `EveryFinsetHasIsoCopyN` ⇒ `leastOutsideIsoCore` satisfies `ReflectsInfN`, hence
     `IsoCoreN rows n = Set.Iio (coreBoundN n)`).
   - `everyFinsetHasIsoCopyN_two`: unconditional verification at `n = 2` via `RnCarlson313.coord`.

3. **Unconditional Downward-Closure Obstruction & `[α₀, α₀ · ω)` Desert at `leastOutsideIsoCore`:**
   - `leastOutside_covering_drop`: for any `n`-isominimal `U` and `γ < α₀`, a covering of
     `U ∪ {α₀}` moves `α₀` into `(γ, α₀)` while keeping `u ≤ f u` on `U`.
   - `leastOutside_rowOne_cofinal_of_mem_isoCoreN`: if `β ∈ IsoCoreN rows n`, `α₀ < β`, and
     `rows 1 α₀ β`, then `α₀` has cofinal `rows 1`-predecessors below `α₀` (impossible if
     `Min1 (rows 1) α₀`).
   - `leastOutside_isPrincipal_add_of_isLimitOfHardWalls`: if `α₀` is least outside `IsoCoreN`
     and `IsLimitOfHardWalls rows α₀`, then `Ordinal.IsPrincipal (· + ·) α₀`.
   - `isoCoreN_disjoint_Ico_mul_omega_of_isLimitOfHardWalls`: if `α₀` is an additively principal
     limit of hard walls outside `IsoCoreN rows n`, then `IsoCoreN rows n` is completely disjoint
     from `[α₀, α₀ * ω)` (using `min1_shift_iff_N` + `shift_iff_N`).

4. **Unconditional Elimination of 3-Point Pure-Block Signed Tables in `WALLS3` (`size ≥ 4`):**
   - `leastNonPosWall_three_pureBlock_has_row3_edge`: any pure-block signed table for a least
     non-positive hard wall `H₀` in `R_3` must contain a strict `R 3`-edge (else `RnCarlson313`
     realizes it below `coreBound`).
   - `leastNonPosWall_pureBlock_has_interior_neg_edge`: for any `level ≥ 1`, any pure-block
     signed table starting at `prevWallSup rows H₀` must contain a negative edge strictly inside
     `{1, ..., m'}` (via `root (rows 1) (u 0)` replacement).
   - `leastNonPosWall_three_pureBlock_size_ge_four`: unconditionally in pure `R_3`, any
     pure-block signed table witnessing `IsLeastNonPosWall R 3 H₀` has `m' ≥ 3` (`size ≥ 4`),
     eliminating all 3-point pure-block signed tables.

5. **`R1Calculator` `< ε₀` Verification (`by decide`):**
   - Verifies the two 3-point `R₁` pure-block realizations `(ω², ω² + 1, ω² + 2)` and
     `(ω^ω, ω^ω + ω, ω^ω + ω + 1)`.
-/

namespace LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open LogicUnity.CrossRepo.RnKappaIndex (Wall)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.Walls3IsominimalCore

open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Exact `ReflectsInfN` Characterization of `wallSup` in Pure `R_n` (`n ≥ 1`) -/

section ReflectsInfN

variable {rows : Rows} {n : ℕ}

/-- A pure-`R_n` isomorphism on a finite set `U : Finset O`: strictly order-preserving,
preserving and reflecting `rows k` for all `1 ≤ k ≤ n`. -/
def IsIsoOnN (rows : Rows) (n : ℕ) (U : Finset O) (f : O → O) : Prop :=
  StrictMonoOn f U ∧
  ∀ x ∈ U, ∀ y ∈ U, ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (f x) (f y) ↔ rows k x y)

lemma IsIsoOnN.toCoveringN {U : Finset O} {f : O → O} (hf : IsIsoOnN rows n U f) :
    IsCoveringN rows n U f :=
  ⟨hf.1, fun x hx y hy k hk1 hkn hr => (hf.2 x hx y hy k hk1 hkn).mpr hr⟩

end ReflectsInfN

/-! ### 2. Pure-`R_n` Carlson Theorem 5.12 & `EveryFinsetHasIsoCopyN` Bridge -/

section IsoCopyBridge

variable {rows : Rows} {n : ℕ}

/-- Every finite subset `U` of `Ordinal` has a pointwise-least `R_n`-covering. -/
def EveryFinsetHasPointwiseLeastCovN (rows : Rows) (n : ℕ) : Prop :=
  ∀ U : Finset O, ∃ f : O → O, IsCoveringN rows n U f ∧
    ∀ g : O → O, IsCoveringN rows n U g → ∀ x ∈ U, f x ≤ g x

end IsoCopyBridge

end LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal
