-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3OpusCoveringReflection; 55 of 457 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3IsominimalCore

/-! (Text of the whole file in the library; not everything it names is kept here.)

# WALLS3: the relative wall-witness argument on the pure side, and where it stops

`RelativeWallWitness.relWitnessed_wall` (A-R1590) shows that every bounded wall of Carlson's
relative rows is *witnessed*: a finite set with greatest element the wall has no covering that
moves the wall down.  This module carries that argument to the pure rows
`presents (· ≤ n) false rows`, for every `n ≥ 1`.

1. **Witnessed = canonical value (no definitional gap).**  `TopMinimal rows n U H`: `H` is the
   greatest element of the finite set `U` and every `R_n`-covering of `U` (order and rows
   `1..n` preserved one way) sends `H` to something `≥ H`.
   `mem_canonicalRange_iff_witnessed`: `H ∈ canonicalRange n ↔ ∃ U, TopMinimal rows n U H`.
   The pure code value `valueIs` is itself defined by coverings, so no isomorphic or signed
   least copy is needed.

2. **The witness argument, pure version (`coverReflects_of_cofinal_posMin`).**  If the
   canonical values are cofinal below `δ > 0` and none lies in `[δ, b)`, then every finite
   `X < δ`, `Y ⊆ [δ, b)` has a covering of `X ∪ Y` that fixes `X` and sends `Y` below `δ`
   (`CoverReflects rows n δ b`).  Proof: put a witness `V` of a value `W` between `X` and `δ`
   under `Y`, take a covering of `V ∪ Y` with least top; that top is a value, hence `< δ`;
   the copy of `V` stays `≥ W` by minimality of `W`, so the copy of `Y` lies in `(W, δ)`;
   the hard wall `W` separates `X` from both `Y` and its copy, so the identity on `X` glues.

3. **Where it stops.**  The relative proof ends by contradicting `¬ K ≤₁ W + 1` with a covering,
   which is legitimate there because Carlson's relative `≤₁` is characterized by coverings
   (`DotAnswerCoreWall.rel1_spec`).  Pure `rows 1` is `Σ₁`-elementarity: refuting it needs a
   *signed* configuration, and a covering copy carries only the positive part.
   `CoverRowOneN n` is the missing pure statement: at every limit `δ` of canonical values below
   `coreBoundN n`, covering reflection up to `b` gives `rows 1 δ b`.
   **`hardWallConverseN_iff_coverRowOneN`: `HardWallConverseN n ↔ CoverRowOneN n` for every
   `n ≥ 1`.**  So the route proves `HardWallConverseN n` exactly when the covering
   characterization of pure row one holds at limits of values; at `n = 1, 2` it does
   (`coverRowOneN_one`, `coverRowOneN_two`), and at `n = 3` it is the open content of WALLS3.
   `not_hardWallConverseN_iff`: a counterexample to `HardWallConverseN n` is the same thing as a
   limit `δ` of values and a hard wall `H ≥ δ` below the core such that `[δ, H]` reflects below
   `δ` by coverings but `rows 1 δ (H + 1)` fails.
   `coverReflects_of_rowOne` gives the other direction at limits of values, so
   `coverRowOneN_iff`: `CoverRowOneN n` says that there `rows 1 δ b ↔ CoverReflects δ b`.

4. **The least counterexample (`leastNonPosWall_root_shape`).**  At a least non-value hard wall
   `H`, the supremum `δ` of the values below `H` is `≤₁`-minimal, `H` is its greatest reach, the
   values (hence `≤₁`-minimal translation points) are cofinal below `δ`, and `[δ, H]` reflects
   below `δ` by coverings.  Every hypothesis of the relative argument holds there except the
   covering refutation of `δ ≤₁ H + 1`, which cannot exist.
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
