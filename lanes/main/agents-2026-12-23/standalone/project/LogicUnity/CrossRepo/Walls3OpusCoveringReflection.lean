-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3OpusCoveringReflection; 55 of 457 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3IsominimalCore

/-! # Walls3OpusCoveringReflection

9 of the 24 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3OpusCoveringReflection:
`posMin_hardWall`, `covering_comp`, `isCoveringN_id`, `TopMinimal`, `posMin_of_topMinimal`,
`mem_canonicalRange_iff_witnessed`.
-/

namespace LogicUnity.CrossRepo.Walls3OpusCoveringReflection

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion DotWallsPositiveCode

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.Walls3IsominimalCore (IsCoveringN max_mem_posMinSet_of_topMinimal)

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {rows : Rows} {n : ℕ}

theorem posMin_hardWall (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {W : O}
    (hW : W ∈ PosMinSet rows n) : HardWall rows W :=
  signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hW)

theorem covering_comp {U : Finset O} {f g : O → O} (hf : IsCoveringN rows n U f)
    (hg : IsCoveringN rows n (U.image f) g) : IsCoveringN rows n U (g ∘ f) :=
  ⟨fun x hx y hy h => hg.1 _ (Finset.mem_image_of_mem f hx) _ (Finset.mem_image_of_mem f hy)
      (hf.1 x hx y hy h),
    fun x hx y hy k hk1 hkn h => hg.2 _ (Finset.mem_image_of_mem f hx) _
      (Finset.mem_image_of_mem f hy) k hk1 hkn (hf.2 x hx y hy k hk1 hkn h)⟩

theorem isCoveringN_id (U : Finset O) : IsCoveringN rows n U id :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩

/-! ### 1. Witnessed walls are exactly the canonical values -/

/-- `H` is *witnessed* by the finite set `U`: `H` is the greatest element of `U` and no
`R_n`-covering of `U` moves `H` down.  (The pure form of `RelativeWallWitness.RelWitnessed`.) -/
def TopMinimal (rows : Rows) (n : ℕ) (U : Finset O) (H : O) : Prop :=
  H ∈ U ∧ (∀ x ∈ U, x ≤ H) ∧ ∀ f : O → O, IsCoveringN rows n U f → H ≤ f H

theorem topMinimal_of_posMin {H : O} (hH : H ∈ PosMinSet rows n) :
    ∃ U : Finset O, TopMinimal rows n U H := by
  obtain ⟨m, D, ⟨w, hsat, hlast⟩, hmin⟩ := hH
  have hmem : ∀ i, w i ∈ Finset.univ.image w := fun i =>
    Finset.mem_image_of_mem w (Finset.mem_univ i)
  refine ⟨Finset.univ.image w, ?_, ?_, ?_⟩
  · rw [← hlast]
    exact hmem _
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [← hlast]
    exact hsat.1.monotone (Fin.le_last i)
  · intro f hf
    have hs : SatPos rows n m D (f ∘ w) := by
      refine ⟨fun i j hij => hf.1 _ (hmem i) _ (hmem j) (hsat.1 hij), fun i j r hr => ?_⟩
      have hr' := r.isLt
      exact hf.2 _ (hmem i) _ (hmem j) (r.val + 1) (by omega) (by omega) (hsat.2 i j r hr)
    have h := hmin _ hs
    simp only [Function.comp, hlast] at h
    exact h

theorem posMin_of_topMinimal {U : Finset O} {H : O} (h : TopMinimal rows n U H) :
    H ∈ PosMinSet rows n := by
  have hU : U.Nonempty := ⟨H, h.1⟩
  have hmax : U.max' hU = H :=
    le_antisymm (Finset.max'_le U hU H h.2.1) (Finset.le_max' U H h.1)
  have key := max_mem_posMinSet_of_topMinimal (rows := rows) (n := n) hU
    (by rw [hmax]; exact h.2.2)
  rwa [hmax] at key

/-- **Witnessed = positive minimum.** -/
theorem posMin_iff_witnessed {H : O} :
    H ∈ PosMinSet rows n ↔ ∃ U : Finset O, TopMinimal rows n U H :=
  ⟨topMinimal_of_posMin, fun ⟨_, h⟩ => posMin_of_topMinimal h⟩

/-- **Witnessed = canonical value of a code**, in every pure presentation, for every `n ≥ 1`.
The pure code value is defined by coverings, so a covering-minimal finite witness is exactly a
code; no isomorphic (signed) least copy enters. -/
theorem mem_canonicalRange_iff_witnessed (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} : H ∈ canonicalRange n ↔ ∃ U : Finset O, TopMinimal rows n U H := by
  rw [← posMinSet_eq_canonicalRange hn hR]
  exact posMin_iff_witnessed

end LogicUnity.CrossRepo.Walls3OpusCoveringReflection
