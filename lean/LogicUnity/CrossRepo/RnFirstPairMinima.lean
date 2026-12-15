import LogicUnity.CrossRepo.RnAncestorSupply

/-!
# The first strict second-row pair minimizes both coordinates

Coordinate minima of arbitrary finite diagrams need not be simultaneously
attained. For the two-point strict row-2 diagram, the pair cap forces joint
attainment: a minimum-source witness cannot lie past the minimum target.

The result assumes only a presentation with rows 1 and 2 available and the
existence of some proper row-2 pair. No numerical first-pair classification
or ancestor supplier is used. Exact finite wrappers inherit this pair's
least maximum, without a pointwise-minimum assertion for their ancestors.
-/

namespace LogicUnity.CrossRepo.RnFirstPairMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnAncestorSupply

def HasStrictSecond (rows : Rows) : Prop :=
  ∃ c b, c < b ∧ rows 2 c b

/-- The global least source coordinate of a proper second-row pair. -/
noncomputable def firstSource (rows : Rows) : Ord :=
  leastVal rows (pairWithRoots 0) (pairSource 0)

/-- The global least target coordinate of a proper second-row pair. -/
noncomputable def firstTarget (rows : Rows) : Ord :=
  leastVal rows (pairWithRoots 0) (pairTop 0)

/-- A realized pair that minimizes both coordinates among all strict pairs. -/
structure FirstPair (rows : Rows) (c b : Ord) : Prop where
  lt : c < b
  rel : rows 2 c b
  source_min : PairSourcesAbove rows c
  target_min : PairTargetsAbove rows b

theorem pair_cov_of_edge {rows : Rows} {c b : Ord}
    (hcb : c < b) (hpair : rows 2 c b) :
    Cov rows (pairWithRoots 0) (pairLabel (fun i : Fin 0 => i.elim0) c b) :=
  pairLabel_cov (fun i => i.elim0) (fun i => i.elim0) hcb hpair (fun i => i.elim0)

theorem strict_second_iff_pair_cover {rows : Rows} :
    HasStrictSecond rows ↔ ∃ f, Cov rows (pairWithRoots 0) f := by
  constructor
  · rintro ⟨c, b, hcb, hpair⟩
    exact ⟨_, pair_cov_of_edge hcb hpair⟩
  · rintro ⟨f, hf⟩
    exact ⟨f (pairSource 0), f (pairTop 0), hf.1 (by decide),
      hf.2 2 (Or.inr rfl) _ _ (Or.inr ⟨rfl, rfl, rfl⟩)⟩

theorem firstSource_le {rows : Rows} {c b : Ord}
    (hcb : c < b) (hpair : rows 2 c b) : firstSource rows ≤ c := by
  have h := leastVal_le (pairSource 0) (pair_cov_of_edge hcb hpair)
  simpa only [firstSource, pairLabel_source] using h

theorem firstTarget_le {rows : Rows} {c b : Ord}
    (hcb : c < b) (hpair : rows 2 c b) : firstTarget rows ≤ b := by
  have h := leastVal_le (pairTop 0) (pair_cov_of_edge hcb hpair)
  simpa only [firstTarget, pairLabel_top] using h

/-- **Joint attainment of the two minima.** The first target is below any
later source-minimizing target; the pair cap rules out that later target. -/
theorem firstPair_minima {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) :
    FirstPair rows (firstSource rows) (firstTarget rows) := by
  have hP := strict_second_iff_pair_cover.mp hne
  obtain ⟨g, hg, hgT⟩ := leastVal_attained (pairTop 0) hP
  obtain ⟨f, hf, hfc⟩ := leastVal_attained (pairSource 0) hP
  have hst : pairSource 0 < pairTop 0 := by decide
  have hcT : firstSource rows < firstTarget rows := by
    calc
      firstSource rows ≤ g (pairSource 0) := leastVal_le _ hg
      _ < g (pairTop 0) := hg.1 hst
      _ = firstTarget rows := hgT
  have hgpair : rows 2 (g (pairSource 0)) (g (pairTop 0)) :=
    hg.2 2 (Or.inr rfl) _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
  have hfpair : rows 2 (f (pairSource 0)) (f (pairTop 0)) :=
    hf.2 2 (Or.inr rfl) _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
  have hTf : firstTarget rows ≤ f (pairTop 0) := leastVal_le _ hf
  have hfT : f (pairTop 0) = firstTarget rows := by
    apply le_antisymm ?_ hTf
    by_contra hnot
    have hTF : firstTarget rows < f (pairTop 0) := lt_of_not_ge hnot
    have hbad : firstTarget rows < f (pairSource 0) :=
      root_above_pair hR h1 h2 (fun _ _ hpq h => firstTarget_le hpq h)
        (first_of_second hR h1 h2 hfpair) (hg.1 hst) (hgT.trans_lt hTF) hgpair
    exact (hbad.trans_eq hfc).not_ge hcT.le
  refine ⟨hcT, ?_, fun _ _ hpq h => firstSource_le hpq h,
    fun _ _ hpq h => firstTarget_le hpq h⟩
  simpa only [firstSource, hfc, hfT] using hfpair

theorem firstPair_unique {rows : Rows} {c b c' b' : Ord}
    (h : FirstPair rows c b) (h' : FirstPair rows c' b') : c = c' ∧ b = b' :=
  ⟨le_antisymm (h.source_min _ _ h'.lt h'.rel) (h'.source_min _ _ h.lt h.rel),
    le_antisymm (h.target_min _ _ h'.lt h'.rel) (h'.target_min _ _ h.lt h.rel)⟩

/-- Pointwise leastness is asserted here for the strict two-point pair only. -/
theorem firstPair_isLeast {rows : Rows} {c b : Ord} (h : FirstPair rows c b) :
    IsLeast {p : Ord × Ord | p.1 < p.2 ∧ rows 2 p.1 p.2} (c, b) := by
  refine ⟨⟨h.lt, h.rel⟩, ?_⟩
  intro p hp
  exact ⟨h.source_min _ _ hp.1 hp.2, h.target_min _ _ hp.1 hp.2⟩

/-- A source at most the first target can have no different proper second-row
target. This does not claim that every such source has a second-row edge. -/
theorem pair_target_eq_of_source_le {rows : Rows} {allowed : ℕ → Prop}
    {additive : Bool} (hR : presents allowed additive rows)
    (h1 : allowed 1) (h2 : allowed 2)
    {c T p q : Ord} (h : FirstPair rows c T)
    (hpT : p ≤ T) (hpq : p < q) (hpqr : rows 2 p q) : q = T := by
  apply le_antisymm ?_ (h.target_min _ _ hpq hpqr)
  by_contra hnot
  have hTq : T < q := lt_of_not_ge hnot
  exact (root_above_pair hR h1 h2 h.target_min
    (first_of_second hR h1 h2 hpqr) h.lt hTq h.rel).not_ge hpT

/-- The shared least positive extent of every finite ordinary stack is the
symbolic first target, without a numerical or ancestor hypothesis. -/
theorem wrapped_leastTop {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ) :
    leastVal rows (pairWithRoots n) (pairTop n) = firstTarget rows := by
  have h := firstPair_minima hR h1 h2 hne
  exact pairWithRoots_leastTop_of_second hR h1 h2 h.target_min h.lt h.rel n

/-- Exact finite signatures attain the same first target as their least
maximum. No simultaneous minima for the added ancestors are claimed. -/
theorem wrapped_exact_isLeast {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ) :
    IsLeast {x | ∃ g, ExactWrapped rows n g ∧ g (pairTop n) = x}
      (firstTarget rows) := by
  have h := firstPair_minima hR h1 h2 hne
  exact exactWrapped_isLeast_top_of_second hR h1 h2 h.source_min h.target_min
    h.lt h.rel n

/-- Rank equality and target-extent equality for the entire finite-wrapper
family, under only the presentation and existence of a proper row-2 pair. -/
theorem unit_wrapping_at_firstTarget {rows : Rows} {allowed : ℕ → Prop}
    {additive : Bool} (hR : presents allowed additive rows)
    (h1 : allowed 1) (h2 : allowed 2) (hne : HasStrictSecond rows) (n : ℕ) :
    HasRankU (wrap n pEp) ε₀ ∧ NoEmptyUnit (wrap n pEp) ∧
      leastVal rows (pairWithRoots (n + 1)) (pairTop (n + 1)) = firstTarget rows :=
  ⟨wrap_pEp_rank n, noEmptyUnit_wrap n noEmptyUnit_pEp,
    wrapped_leastTop hR h1 h2 hne (n + 1)⟩

end LogicUnity.CrossRepo.RnFirstPairMinima
