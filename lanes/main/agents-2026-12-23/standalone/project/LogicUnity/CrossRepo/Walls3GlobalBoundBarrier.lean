-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3GlobalBoundBarrier; 31 of 939 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnSignedWallLemma

/-! (Text of the whole file in the library; not everything it names is kept here.)

# WALLS3 Global Bound, Limit-Wall Exclusion, Minimal Counterexample Structure, and `T · ω` Barrier

Target: `ROADMAP.md` Queue target `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (all sorry-free, standard axioms only):

1. **No strict limit of hard walls is a hard wall (`not_hardWall_of_isLimitOfHardWalls`):**
   Strengthens `RnHardWall.not_valueIs_of_limit_hardWalls` (which only excluded positive code
   values) to *all* hard walls (= signed minima) in every pure `presents (· ≤ level) false rows`
   (`level ≥ 1`). In particular, `H * ω` is never a hard wall for any hard wall `H > 0`, and
   `wallSup rows` is never a hard wall.
2. **Exact global `wallSup = coreBoundN` characterization (`wallSup_eq_coreBoundN_iff`,
   `wallSup_eq_coreBoundN_iff_rowOne_all`, `signedMinSet_eq_posMinSet_iff`):**
   For every `level ≥ 1`, `wallSup rows = coreBoundN level` iff no hard wall lies at or above
   `coreBoundN level` iff row 1 reflects everything from `coreBoundN level` upward. Global
   `SignedMinSet = PosMinSet` splits cleanly into `HardWallConverseN level` (below `coreBoundN`)
   plus `wallSup = coreBoundN` (no hard walls at or above `coreBoundN`).
3. **Additive closure of `PosMinSet` (`posMinSet_add_of_mem`, `posMinSet_mul_nat`):**
   For every `level ≥ 1`, `PosMinSet rows level` (= `canonicalRange level`) is closed under
   ordinal addition and right-multiplication by finite naturals.
4. **Minimal counterexample structure theorem (`IsLeastNonPosWall`):**
   If `H₀` is the least hard wall not in `PosMinSet rows level` and
   `δ := sSup { H | HardWall rows H ∧ H < H₀ }`, then:
   - `∀ H < H₀, HardWall rows H → H + H₀ = H₀` (left-absorption by all smaller hard walls),
   - `IsLimitOfHardWalls rows δ` and `δ < H₀` strictly,
   - no hard wall lies in `[δ, H₀)`,
   - `rows 1 δ H₀`, `Min1 (rows 1) δ`, `root (rows 1) H₀ = δ`, and `IsLh (rows 1) δ H₀`,
   - `Ordinal.IsPrincipal (· + ·) δ` (so `δ` is an additively principal limit of `canonicalRange`),
   - for any signed `level`-table `T` with `IsSignedMinOf rows level m T H₀`, its positive part
     `posPart T` has least top strictly below `δ`.
5. **`WALLS3` barrier pushed from `T` to strictly above `T · ω`:**
   Extending `DotWallsPositiveCode` (A-R1470), for the first proper row-3 target `T`, every hard
   wall `H ≤ T · ω` lies in `PosMinSet R 3 = canonicalRange 3`, and any least counterexample `H₀`
   to `HardWallConverseN 3` satisfies `T · ω ≤ root (R 1) H₀ < H₀`.
-/

namespace LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Wall)

open scoped Ordinal

/-! ### 2. Exact Global `wallSup = coreBoundN` Characterization -/

section GlobalBoundCharacterization

variable {rows : Rows} {level : ℕ}

/-- `wallSup rows = coreBoundN level` iff every hard wall lies strictly below `coreBoundN level`. -/
theorem wallSup_eq_coreBoundN_iff
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    wallSup rows = coreBoundN level ↔ ∀ H, HardWall rows H → H < coreBoundN level := by
  constructor
  · intro hEq H hH
    rw [← hEq]
    exact lt_wallSup_of_hardWall hR hl hH
  · intro hall
    apply le_antisymm
    · have h0W : HardWall rows 0 :=
        signedMinSet_subset_hardWall hR hl (zero_mem_signedMinSet rows level)
      exact csSup_le ⟨0, h0W⟩ fun H hH => (hall H hH).le
    · exact coreBoundN_le_wallSup hR hl

/-- `wallSup rows = coreBoundN level` iff row 1 reflects every ordinal `≥ coreBoundN level`
down to `coreBoundN level`. -/
theorem wallSup_eq_coreBoundN_iff_rowOne_all
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    wallSup rows = coreBoundN level ↔
      ∀ y, coreBoundN level ≤ y → rows 1 (coreBoundN level) y := by
  constructor
  · intro hEq y hy
    rw [← hEq] at hy ⊢
    exact wallSup_rowOne_all hR hl hy
  · intro hrow
    rw [wallSup_eq_coreBoundN_iff hR hl]
    intro H hH
    by_contra hge
    push Not at hge
    exact hH (coreBoundN level) hge (H + 1) (lt_add_one H)
      (hrow (H + 1) (hge.trans (lt_add_one H).le))

end GlobalBoundCharacterization

end LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
