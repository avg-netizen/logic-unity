-- Origin: logic-unity, module LogicUnity.CrossRepo.RnFirstPairMinima; 69 of 154 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnUnitWrapping

/-! # RnFirstPairMinima

10 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnFirstPairMinima:
`HasStrictSecond`, `firstSource`, `firstTarget`, `FirstPair`, `firstSource_le`, `firstTarget_le`,
`firstPair_minima`, `firstPair_unique`.
-/

namespace LogicUnity.CrossRepo.RnFirstPairMinima

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnExtentSuccessor

open LogicUnity.CrossRepo.RnUnitWrapping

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

end LogicUnity.CrossRepo.RnFirstPairMinima
