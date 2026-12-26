-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3OpusCoveringReflection; 141 of 457 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3IsominimalCore

/-! # Walls3OpusCoveringReflection

13 of the 24 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3OpusCoveringReflection:
`hardWall_not_rowsK`, `posMin_hardWall`, `covering_comp`, `isCoveringN_id`, `TopMinimal`,
`posMin_of_topMinimal`, `mem_canonicalRange_iff_witnessed`, `CoverReflects`,
`coverReflects_of_cofinal_posMin`.
-/

namespace LogicUnity.CrossRepo.Walls3OpusCoveringReflection

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion DotWallsPositiveCode

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.Walls3IsominimalCore (IsCoveringN max_mem_posMinSet_of_topMinimal)

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {rows : Rows} {n : ℕ}

/-! ### Basic facts -/

theorem hardWall_not_rowsK (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {H u y : O}
    (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hu : u ≤ H) (hy : H < y) :
    ¬ rows k u y := fun h =>
  hH u hu y hy (presented_row_down hR (show 1 ≤ n from hn) hkn hk1 h)

theorem posMin_hardWall (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {W : O}
    (hW : W ∈ PosMinSet rows n) : HardWall rows W :=
  signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hW)

private theorem sup_lt_of_forall {s : Finset O} {δ : O} (hδ0 : 0 < δ) (hs : ∀ x ∈ s, x < δ) :
    s.sup id < δ :=
  (Finset.sup_lt_iff (by rw [Ordinal.bot_eq_zero]; exact hδ0)).2 hs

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

/-! ### 2. Covering reflection from cofinal values (the witness argument) -/

/-- Covering reflection of `[δ, b)` below `δ`: every finite `X < δ` and `Y ⊆ [δ, b)` have an
`R_n`-covering of `X ∪ Y` fixing `X` and sending `Y` below `δ`.  This is the right-hand side of
Carlson's relative characterization `rel1_spec`, read in the pure rows. -/
def CoverReflects (rows : Rows) (n : ℕ) (δ b : O) : Prop :=
  ∀ X Y : Finset O, (∀ x ∈ X, x < δ) → (∀ y ∈ Y, δ ≤ y ∧ y < b) →
    ∃ f : O → O, IsCoveringN rows n (X ∪ Y) f ∧ (∀ x ∈ X, f x = x) ∧ (∀ y ∈ Y, f y < δ)

/-- **The pure witness argument.**  If the positive minima (= canonical values) are cofinal
below `δ > 0` and none lies in `[δ, b)`, then `[δ, b)` reflects below `δ` by coverings. -/
theorem coverReflects_of_cofinal_posMin (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ b : O} (hδ0 : 0 < δ)
    (hcof : ∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ)
    (hno : ∀ W ∈ PosMinSet rows n, W < b → W < δ) :
    CoverReflects rows n δ b := by
  intro X Y hX hY
  obtain ⟨W, hWP, hβW, hWδ⟩ := hcof _ (sup_lt_of_forall hδ0 hX)
  have hWwall : HardWall rows W := posMin_hardWall hR hn hWP
  have hXW : ∀ x ∈ X, x < W := fun x hx => (Finset.le_sup (f := id) hx).trans_lt hβW
  rcases Finset.eq_empty_or_nonempty Y with rfl | hYne
  · refine ⟨id, isCoveringN_id _, fun _ _ => rfl, fun y hy => ?_⟩
    simp at hy
  obtain ⟨V, hWV, hVle, hVmin⟩ := topMinimal_of_posMin hWP
  let Z : Finset O := V ∪ Y
  let M : O := Y.max' hYne
  have hMY : M ∈ Y := Finset.max'_mem Y hYne
  have hMZ : M ∈ Z := Finset.mem_union_right V hMY
  have hWlt : ∀ y ∈ Y, W < y := fun y hy => hWδ.trans_le (hY y hy).1
  have hleM : ∀ z ∈ Z, z ≤ M := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · exact (hVle z hz).trans (hWlt M hMY).le
    · exact Finset.le_max' Y z hz
  -- the least top of a covering of `V ∪ Y`
  let T : Set O := {t | ∃ f : O → O, IsCoveringN rows n Z f ∧ f M = t}
  have hTne : T.Nonempty := ⟨M, id, isCoveringN_id Z, rfl⟩
  obtain ⟨f₀, hf₀, hf₀M⟩ := csInf_mem hTne
  replace hf₀ : IsCoveringN rows n Z f₀ := hf₀
  have hTle : ∀ f : O → O, IsCoveringN rows n Z f → sInf T ≤ f M := fun f hf =>
    csInf_le (OrderBot.bddBelow T) ⟨f, hf, rfl⟩
  -- the least top is a positive minimum
  have hy₀P : sInf T ∈ PosMinSet rows n := by
    refine posMin_of_topMinimal (U := Z.image f₀) ⟨?_, ?_, ?_⟩
    · rw [← hf₀M]
      exact Finset.mem_image_of_mem f₀ hMZ
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      rw [← hf₀M]
      exact (hf₀.le_iff hx hMZ).2 (hleM x hx)
    · intro g hg
      have h := hTle _ (covering_comp hf₀ hg)
      rw [Function.comp_apply, hf₀M] at h
      exact h
  have hy₀b : sInf T < b := (hTle id (isCoveringN_id Z)).trans_lt (hY M hMY).2
  have hy₀δ : sInf T < δ := hno _ hy₀P hy₀b
  -- the copy of `Y` lies in `(W, δ)`
  have hWf : W ≤ f₀ W := hVmin f₀ (hf₀.mono Finset.subset_union_left)
  have hWZ : W ∈ Z := Finset.mem_union_left Y hWV
  have hYZ : ∀ y ∈ Y, y ∈ Z := fun y hy => Finset.mem_union_right V hy
  have hfY_gt : ∀ y ∈ Y, W < f₀ y := fun y hy =>
    hWf.trans_lt (hf₀.1 W hWZ y (hYZ y hy) (hWlt y hy))
  have hfY_lt : ∀ y ∈ Y, f₀ y < δ := fun y hy =>
    (lt_of_le_of_lt ((hf₀.le_iff (hYZ y hy) hMZ).2 (Finset.le_max' Y y hy)) (hf₀M ▸ hy₀δ))
  -- glue the identity on `X`
  let f : O → O := fun z => if z < δ then z else f₀ z
  have hfX : ∀ x ∈ X, f x = x := fun x hx => if_pos (hX x hx)
  have hfYe : ∀ y ∈ Y, f y = f₀ y := fun y hy => if_neg (not_lt.2 (hY y hy).1)
  refine ⟨f, ⟨?_, ?_⟩, hfX, fun y hy => (hfYe y hy).symm ▸ hfY_lt y hy⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · rw [hfX x hx, hfX y hy]; exact hxy
    · rw [hfX x hx, hfYe y hy]; exact (hXW x hx).trans (hfY_gt y hy)
    · exact absurd hxy (not_lt.2 ((hX y hy).le.trans (hY x hx).1))
    · rw [hfYe x hx, hfYe y hy]; exact hf₀.1 x (hYZ x hx) y (hYZ y hy) hxy
  · intro x hx y hy k hk1 hkn hr
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · rw [hfX x hx, hfX y hy]; exact hr
    · exact absurd hr (hardWall_not_rowsK hR hn hWwall hk1 hkn (hXW x hx).le (hWlt y hy))
    · exact absurd (presented_row_le hR (show k ≤ n from hkn) hr)
        (not_le.2 ((hX y hy).trans_le (hY x hx).1))
    · rw [hfYe x hx, hfYe y hy]; exact hf₀.2 x (hYZ x hx) y (hYZ y hy) k hk1 hkn hr

end LogicUnity.CrossRepo.Walls3OpusCoveringReflection
