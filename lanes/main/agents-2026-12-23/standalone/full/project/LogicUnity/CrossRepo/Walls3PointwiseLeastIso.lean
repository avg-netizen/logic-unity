-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3PointwiseLeastIso; 62 of 819 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination
import LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal
import LogicUnity.CrossRepo.Walls3MinCardAnatomy
import LogicUnity.CrossRepo.Walls3OpusCoveringReflection

/-! # Walls3PointwiseLeastIso

5 of the 49 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3PointwiseLeastIso:
`O`, `IsPointwiseLeastCov`, `HasIsoPointwiseLeastCov`, `leastNonPosWall_pointwiseLeast_obstruction`.
-/

namespace LogicUnity.CrossRepo.Walls3PointwiseLeastIso

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

open LogicUnity.CrossRepo.Walls3IsominimalCore

open LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal

open LogicUnity.CrossRepo.Walls3OpusCoveringReflection

open LogicUnity.CrossRepo.Walls3MinCardAnatomy

open LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination

open scoped Ordinal

abbrev O := Ordinal.{0}

section PointwiseLeast

variable {rows : Rows} {n : ℕ}

/-- `f` is a pointwise-least `R_n`-covering of the finite set `U`. -/
def IsPointwiseLeastCov (rows : Rows) (n : ℕ) (U : Finset O) (f : O → O) : Prop :=
  IsCoveringN rows n U f ∧ ∀ g : O → O, IsCoveringN rows n U g → ∀ x ∈ U, f x ≤ g x

/-- `U` admits a pointwise-least `R_n`-covering that is an `R_n`-isomorphism on `U`. -/
def HasIsoPointwiseLeastCov (rows : Rows) (n : ℕ) (U : Finset O) : Prop :=
  ∃ f : O → O, IsPointwiseLeastCov rows n U f ∧ IsIsoOnN rows n U f

/-- If `U` admits any `R_n`-covering strictly below `δ`, then its pointwise-least covering maps
all of `U` strictly below `δ`. -/
theorem pointwiseLeastCov_lt_of_exists_covering_lt {U : Finset O} {f : O → O} {δ : O}
    (hf : IsPointwiseLeastCov rows n U f)
    (hcov : ∃ g : O → O, IsCoveringN rows n U g ∧ ∀ x ∈ U, g x < δ) :
    ∀ x ∈ U, f x < δ := by
  obtain ⟨g, hg, hlt⟩ := hcov
  intro x hx
  exact (hf.2 g hg x hx).trans_lt (hlt x hx)

end PointwiseLeast

section LocalizedBridge

variable {rows : Rows} {n : ℕ}

/-- **Explicit Pointwise-Least Obstruction on Any Non-Iso-Reflectable `Y ⊆ [δ, H₀]`:**
At `IsLeastNonPosWall rows n H₀` (`δ := prevWallSup rows H₀`), for EVERY finite `Y ⊆ [δ, H₀]`
that admits no `R_n`-isomorphism into `Iio δ`:
1. `Y` admits a covering strictly below `δ`,
2. `¬ HasIsoPointwiseLeastCov rows n Y` (`Y` has no `n`-isominimal `R_n`-isomorphic copy anywhere
   in `Ordinal`),
3. Every pointwise-least covering `f` of `Y` maps `Y` strictly below `δ` and is NOT an
   `R_n`-isomorphism on `Y`. -/
theorem leastNonPosWall_pointwiseLeast_obstruction
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : ∀ y ∈ Y, prevWallSup rows H₀ ≤ y ∧ y ≤ H₀)
    (hno_iso : ¬ ∃ f : O → O, IsIsoOnN rows n Y f ∧ ∀ y ∈ Y, f y < prevWallSup rows H₀) :
    (∃ g : O → O, IsCoveringN rows n Y g ∧ ∀ y ∈ Y, g y < prevWallSup rows H₀) ∧
    ¬ HasIsoPointwiseLeastCov rows n Y ∧
    (∀ f : O → O, IsPointwiseLeastCov rows n Y f →
      (∀ y ∈ Y, f y < prevWallSup rows H₀) ∧ ¬ IsIsoOnN rows n Y f) := by
  let δ : O := prevWallSup rows H₀
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin
  have hδ_lt_H₀ : δ < H₀ := leastNonPosWall_sup_lt hR hn hmin
  have hcof_pos : ∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ := by
    intro β hβ
    obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
    exact ⟨W, hmin.2.2 W (hWδ.trans hδ_lt_H₀) hWW, hβW, hWδ⟩
  have hno_pos : ∀ W ∈ PosMinSet rows n, W < H₀ + 1 → W < δ := by
    intro W hWP hWlt
    have hWltH₀ : W < H₀ := lt_of_le_of_ne (Order.le_of_lt_add_one hWlt)
      (fun hEq => hmin.2.1 (hEq ▸ hWP))
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hn hmin hge hWltH₀
      (signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hWP))
  have hcr : CoverReflects rows n δ (H₀ + 1) :=
    coverReflects_of_cofinal_posMin hR hn hlim.1 hcof_pos hno_pos
  have hcov : ∃ g : O → O, IsCoveringN rows n Y g ∧ ∀ y ∈ Y, g y < δ := by
    obtain ⟨g, hg_cov, _, hg_lt⟩ :=
      hcr ∅ Y (by simp) (fun y hy => ⟨(hY y hy).1, Order.lt_add_one_iff.mpr (hY y hy).2⟩)
    exact ⟨g, hg_cov.mono Finset.subset_union_right, hg_lt⟩
  have hpl_obs : ∀ f : O → O, IsPointwiseLeastCov rows n Y f →
      (∀ y ∈ Y, f y < δ) ∧ ¬ IsIsoOnN rows n Y f := by
    intro f hf
    have hlt := pointwiseLeastCov_lt_of_exists_covering_lt hf hcov
    exact ⟨hlt, fun hiso => hno_iso ⟨f, hiso, hlt⟩⟩
  refine ⟨hcov, ?_, hpl_obs⟩
  rintro ⟨f, hf_pl, hf_iso⟩
  exact (hpl_obs f hf_pl).2 hf_iso

end LocalizedBridge

end LogicUnity.CrossRepo.Walls3PointwiseLeastIso
