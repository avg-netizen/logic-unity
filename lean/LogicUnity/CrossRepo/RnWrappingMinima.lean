import LogicUnity.CrossRepo.RnFirstPairMinima

/-!
# Simultaneous coordinate minima for finite ordinary wrapping

For every coverable finite positive diagram, the separately attained coordinate
minima are strictly increasing. They need not be assumed to preserve relations.
For the finite ancestor stacks around the first strict row-two pair, right
convexity proves precisely that missing preservation statement. The resulting
minimum map realizes the exact two-relation signature and is pointwise least
among all its positive covers and among all its exact realizations.

The pointwise order below is the function order on `Fin (n+2) → Ord`.
No joint-attainment claim is made for other finite diagrams.
-/

namespace LogicUnity.CrossRepo.RnWrappingMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnAncestorSupply
open LogicUnity.CrossRepo.RnFirstPairMinima

/-- The vector of separately defined coordinate minima. -/
noncomputable def minimumMap (rows : Rows) (P : Pat2) : Fin P.n → Ord :=
  fun i => leastVal rows P i

/-- Every cover is pointwise above the coordinate-minimum vector. -/
theorem minimumMap_le {rows : Rows} {P : Pat2} {f : Fin P.n → Ord}
    (hf : Cov rows P f) : minimumMap rows P ≤ f :=
  fun i => leastVal_le i hf

/-- Coordinate minima of strict finite covers remain strictly increasing.
A cover attaining the later coordinate supplies the strict inequality. -/
theorem minimumMap_strictMono {rows : Rows} {P : Pat2}
    (hne : ∃ f, Cov rows P f) : StrictMono (minimumMap rows P) := by
  intro i j hij
  obtain ⟨f, hf, hfj⟩ := leastVal_attained j hne
  exact (minimumMap_le hf i).trans_lt ((hf.1 hij).trans_eq hfj)

/-- Once relation preservation is proved, joint attainment gives a
pointwise least cover. This lemma does not assert that preservation in general. -/
theorem minimumMap_isLeast_of_cov {rows : Rows} {P : Pat2}
    (hmu : Cov rows P (minimumMap rows P)) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  ⟨hmu, fun _ hf => minimumMap_le hf⟩

/-- Every exact wrapped realization satisfies the positive diagram. -/
theorem cov_of_exactWrapped {rows : Rows} {n : ℕ}
    {g : Fin (pairWithRoots n).n → Ord} (hg : ExactWrapped rows n g) :
    Cov rows (pairWithRoots n) g := by
  refine ⟨hg.1, ?_⟩
  intro k _ i j hij
  rcases hij with ⟨rfl, _, hj⟩ | ⟨rfl, hi, hj⟩
  · have hj' : j = pairTop n := Fin.ext hj
    subst j
    exact (hg.2.1 i (pairTop n)).2 (Fin.le_last i)
  · exact (hg.2.2 i j).2 (Or.inr ⟨Fin.ext hi, Fin.ext hj⟩)

/-- The first pair admits a cover with both endpoint coordinates fixed.
The ancestor values are supplied by the actual proper pair itself. -/
theorem wrapped_cover_at_firstPair
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c T : Ord} (h : FirstPair rows c T) (n : ℕ) :
    ∃ f, Cov rows (pairWithRoots n) f ∧
      f (pairSource n) = c ∧ f (pairTop n) = T := by
  obtain ⟨f, hf, hc, hreach⟩ := ancestorSupply_of_second hR h1 h2 h.lt h.rel n
  exact ⟨pairLabel f c T, pairLabel_cov hf hc h.lt h.rel hreach,
    pairLabel_source f c T, pairLabel_top f c T⟩

/-- The source coordinate's minimum is the globally first pair source. -/
theorem wrapped_minimum_source_of_firstPair
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c T : Ord} (h : FirstPair rows c T) (n : ℕ) :
    minimumMap rows (pairWithRoots n) (pairSource n) = c := by
  obtain ⟨f, hf, hfc, _⟩ := wrapped_cover_at_firstPair hR h1 h2 h n
  apply le_antisymm
  · exact (minimumMap_le hf (pairSource n)).trans_eq hfc
  · obtain ⟨g, hg, hgc⟩ := leastVal_attained (pairSource n) ⟨f, hf⟩
    have hcg := h.source_min _ _
      (hg.1 (show pairSource n < pairTop n from Nat.lt_succ_self n))
      (hg.2 2 (Or.inr rfl) _ _ (Or.inr ⟨rfl, rfl, rfl⟩))
    exact hcg.trans_eq hgc

/-- The greatest coordinate's minimum is the globally first pair target. -/
theorem wrapped_minimum_top_of_firstPair
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c T : Ord} (h : FirstPair rows c T) (n : ℕ) :
    minimumMap rows (pairWithRoots n) (pairTop n) = T :=
  pairWithRoots_leastTop_of_second hR h1 h2 h.target_min h.lt h.rel n

/-- Every required relation survives simultaneous coordinate minimization.
For each ancestor, its own minimizing cover reaches a top at least T;
right convexity restricts that reach to T. -/
theorem wrapped_minimum_cov_of_firstPair
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c T : Ord} (h : FirstPair rows c T) (n : ℕ) :
    Cov rows (pairWithRoots n) (minimumMap rows (pairWithRoots n)) := by
  obtain ⟨f, hf, _, _⟩ := wrapped_cover_at_firstPair hR h1 h2 h n
  have hne : ∃ g, Cov rows (pairWithRoots n) g := ⟨f, hf⟩
  have hmono := minimumMap_strictMono hne
  have hsource := wrapped_minimum_source_of_firstPair hR h1 h2 h n
  have htop := wrapped_minimum_top_of_firstPair hR h1 h2 h n
  refine ⟨hmono, ?_⟩
  intro k _ i j hij
  rcases hij with ⟨rfl, hi, hj⟩ | ⟨rfl, hi, hj⟩
  · have hj' : j = pairTop n := Fin.ext hj
    rw [hj', htop]
    obtain ⟨g, hg, hgi⟩ := leastVal_attained i hne
    have hreach : rows 1 (minimumMap rows (pairWithRoots n) i) (g (pairTop n)) := by
      change rows 1 (leastVal rows (pairWithRoots n) i) (g (pairTop n))
      rw [← hgi]
      exact hg.2 1 (Or.inl rfl) i (pairTop n) (Or.inl ⟨rfl, hi, rfl⟩)
    have hiT : minimumMap rows (pairWithRoots n) i ≤ T :=
      (hmono.monotone (Fin.le_last i)).trans_eq htop
    have hTg : T ≤ g (pairTop n) :=
      htop.symm.trans_le (minimumMap_le hg (pairTop n))
    exact Proofs.N61.rowOne_between hR h1 hiT hTg hreach
  · have hi' : i = pairSource n := Fin.ext hi
    have hj' : j = pairTop n := Fin.ext hj
    rw [hi', hj', hsource, htop]
    exact h.rel

/-- The minimum vector has the exact two-relation signature. Its ancestors
are below the minimal source, so no extra proper row-two edge can occur. -/
theorem wrapped_minimum_exact_of_firstPair
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c T : Ord} (h : FirstPair rows c T) (n : ℕ) :
    ExactWrapped rows n (minimumMap rows (pairWithRoots n)) := by
  have hg := wrapped_minimum_cov_of_firstPair hR h1 h2 h n
  refine ⟨hg.1, pairWithRoots_first_exact hR h1 h2 hg, ?_⟩
  apply pairWithRoots_second_exact hR h2 h.source_min hg
  intro i
  have hi : ancestor n i < pairSource n := i.isLt
  exact (hg.1 hi).trans_eq (wrapped_minimum_source_of_firstPair hR h1 h2 h n)

/-- Joint attainment is pointwise least among all positive covers. -/
theorem wrapped_isLeast_positive_of_firstPair
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c T : Ord} (h : FirstPair rows c T) (n : ℕ) :
    IsLeast {f | Cov rows (pairWithRoots n) f}
      (minimumMap rows (pairWithRoots n)) :=
  minimumMap_isLeast_of_cov (wrapped_minimum_cov_of_firstPair hR h1 h2 h n)

/-- The same vector is pointwise least among all exact realizations. -/
theorem wrapped_isLeast_exact_of_firstPair
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c T : Ord} (h : FirstPair rows c T) (n : ℕ) :
    IsLeast {f | ExactWrapped rows n f} (minimumMap rows (pairWithRoots n)) :=
  ⟨wrapped_minimum_exact_of_firstPair hR h1 h2 h n,
    fun _ hf => minimumMap_le (cov_of_exactWrapped hf)⟩

/-- The canonical pointwise least positive realization needs only a
presenting signature and the existence of some proper second-row pair. -/
theorem wrapped_isLeast_positive
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ) :
    IsLeast {f | Cov rows (pairWithRoots n) f}
      (minimumMap rows (pairWithRoots n)) :=
  wrapped_isLeast_positive_of_firstPair hR h1 h2 (firstPair_minima hR h1 h2 hne) n

/-- The canonical pointwise least exact realization has the same hypotheses. -/
theorem wrapped_isLeast_exact
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ) :
    IsLeast {f | ExactWrapped rows n f} (minimumMap rows (pairWithRoots n)) :=
  wrapped_isLeast_exact_of_firstPair hR h1 h2 (firstPair_minima hR h1 h2 hne) n

/-- Any pointwise least positive cover equals the coordinate-minimum map. -/
theorem wrapped_unique_positive
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ)
    {g : Fin (pairWithRoots n).n → Ord}
    (hg : IsLeast {f | Cov rows (pairWithRoots n) f} g) :
    g = minimumMap rows (pairWithRoots n) :=
  hg.unique (wrapped_isLeast_positive hR h1 h2 hne n)

/-- Uniqueness also holds within the exact-realization class. -/
theorem wrapped_unique_exact
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ)
    {g : Fin (pairWithRoots n).n → Ord}
    (hg : IsLeast {f | ExactWrapped rows n f} g) :
    g = minimumMap rows (pairWithRoots n) :=
  hg.unique (wrapped_isLeast_exact hR h1 h2 hne n)

end LogicUnity.CrossRepo.RnWrappingMinima

#print axioms LogicUnity.CrossRepo.RnWrappingMinima.minimumMap_strictMono
#print axioms LogicUnity.CrossRepo.RnWrappingMinima.wrapped_isLeast_positive
#print axioms LogicUnity.CrossRepo.RnWrappingMinima.wrapped_isLeast_exact
#print axioms LogicUnity.CrossRepo.RnWrappingMinima.wrapped_unique_exact
