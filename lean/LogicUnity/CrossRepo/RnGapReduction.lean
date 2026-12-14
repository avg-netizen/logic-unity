import LogicUnity.CrossRepo.RnInitialReduct
import LogicUnity.CrossRepo.RnSemanticPresentation
import LogicUnity.CrossRepo.RnLowChains
import LogicUnity.CrossRepo.RnExtentContinuity

/-!
# RnGapReduction

The first pure-R₂ least-extent gap needs only the first strict row-2 target
bound. Low realizations are derived from the verified semantic pure-R₁
chains, the presentation bridge, and the initial reduct theorem.

The numerical first-target bound remains an explicit hypothesis.
All diagrams in this file are finite positive `Pat2` diagrams, and every
designated coordinate in a least-extent statement is greatest.
-/

namespace LogicUnity.CrossRepo.RnGapReduction

open Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnInitialReduct
open LogicUnity.CrossRepo.RnSemanticPresentation
open LogicUnity.CrossRepo.RnLowChains
open LogicUnity.CrossRepo.RnExtentContinuity

/-- The initial row-1 reduct agrees with the calculator's actual semantic
pure-R₁ relation, including the threshold endpoint. -/
theorem first_iff_pureR1_upto {rows : Rows} {T : Ord}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (b : Ord) (hb : b ≤ T) (a : Ord) :
    rows 1 a b ↔ R1Calculator.PureR1.R1 a b :=
  (first_agreement_canon hR hT b hb a).trans (canonical_first_iff a b)

/-- **Sharp first-row cutoff.** Once a strict row-2 pair actually ends at T,
every source at most T has exactly its pure-R₁ reach truncated at T.
The pair ending at T is invisible inside T and visible inside every larger bound. -/
theorem first_iff_cutoff {rows : Rows} {T c a b : Ord}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (hc : c < T) (hpair : rows 2 c T) (ha : a ≤ T) :
    rows 1 a b ↔ b ≤ T ∧ R1Calculator.PureR1.R1 a b := by
  constructor
  · intro h
    have hb : b ≤ T := le_of_not_gt fun hTb =>
      (root_above_pair hR (by decide) (by decide) hT h hc hTb hpair).not_ge ha
    exact ⟨hb, (first_iff_pureR1_upto hR hT b hb a).1 h⟩
  · rintro ⟨hb, h⟩
    exact (first_iff_pureR1_upto hR hT b hb a).2 h

/-- The former low-realization supplier follows from the threshold bound
alone, whenever that threshold is at least ε₀. -/
theorem lowWithoutSecond_of_pairTargets {rows : Rows} {T : Ord}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (he : (ε₀ : Ord) ≤ T) : LowWithoutSecond rows ε₀ :=
  lowWithoutSecond_of_pureR1 hR (by decide) (by decide)
    (fun a b hb h => (first_iff_pureR1_upto hR hT b (hb.le.trans he) a).2 h)

/-- General threshold version of the first extent gap, with no independent
initial-agreement or low-realization premise. -/
theorem leastExtent_gap_of_pairTargets {rows : Rows} {T : Ord} {P : Pat2}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (he : (ε₀ : Ord) ≤ T)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ∨ T ≤ leastVal rows P d :=
  leastExtent_gap
    (fun a b hab => ((hR.2 2 (by decide) (by decide) a b).1 hab).1)
    hT (lowWithoutSecond_of_pairTargets hR hT he) hP d hd

/-- Exact classification of the low side for coverable positive diagrams:
the least maximum is below ε₀ exactly when every row-2 constraint is diagonal. -/
theorem low_extent_iff_diagonalSecond {rows : Rows} {T : Ord} {P : Pat2}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (he : (ε₀ : Ord) ≤ T)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ↔ DiagonalSecond P := by
  constructor
  · intro hsmall i j hrel
    obtain ⟨f, hf⟩ := hP
    have hle : i ≤ j := by
      have hrows := hf.2 2 (Or.inr rfl) i j hrel
      have hvalues := ((hR.2 2 (by decide) (by decide) _ _).1 hrows).1
      exact le_of_not_gt (fun hji => (hf.1 hji).not_ge hvalues)
    by_contra hne
    have hij : i < j := lt_of_le_of_ne hle hne
    exact hsmall.not_ge (he.trans (pairTarget_le_leastVal hT ⟨f, hf⟩ hij hrel (hd j)))
  · intro hdiag
    obtain ⟨f, hf, hlow⟩ := lowWithoutSecond_of_pairTargets hR hT he P hP hdiag
    exact (leastVal_le_of_cov hf d).trans_lt (hlow d)

/-- Exact classification of the high side under the same hypotheses. -/
theorem high_extent_iff_strictSecond {rows : Rows} {T : Ord} {P : Pat2}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (he : (ε₀ : Ord) ≤ T)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    T ≤ leastVal rows P d ↔ ∃ i j, i < j ∧ P.rel 2 i j := by
  classical
  constructor
  · intro hhigh
    by_contra hno
    have hdiag : DiagonalSecond P := by
      obtain ⟨f, hf⟩ := hP
      intro i j hrel
      have hle : i ≤ j := by
        have hrows := hf.2 2 (Or.inr rfl) i j hrel
        have hvalues := ((hR.2 2 (by decide) (by decide) _ _).1 hrows).1
        exact le_of_not_gt (fun hji => (hf.1 hji).not_ge hvalues)
      by_contra hne
      exact hno ⟨i, j, lt_of_le_of_ne hle hne, hrel⟩
    have hsmall := (low_extent_iff_diagonalSecond hR hT he hP d hd).2 hdiag
    exact hsmall.not_ge (he.trans hhigh)
  · rintro ⟨i, j, hij, hrel⟩
    exact pairTarget_le_leastVal hT hP hij hrel (hd j)

/-- **First pure-R₂ least-extent gap with one semantic supplier.**
The value ε₀·(ω+1) is retained as a hypothesis about strict row-2 targets. -/
theorem epsilon_gap_of_pairTargets {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hT : PairTargetsAbove rows (ε₀ * (ω + 1)))
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ∨ ε₀ * (ω + 1) ≤ leastVal rows P d :=
  leastExtent_gap_of_pairTargets hR hT epsilon_lt_pairTarget.le hP d hd

theorem epsilon_probe_extents_excluded_of_pairTargets {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hT : PairTargetsAbove rows (ε₀ * (ω + 1)))
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠ ε₀ + 1 ∧ leastVal rows P d ≠ ε₀ * ω :=
  epsilon_probe_extents_excluded hR hT
    (lowWithoutSecond_of_pairTargets hR hT epsilon_lt_pairTarget.le) hP d hd

/-- The ε₀ forest-extent limit obstruction also needs only the first-target
bound. This concerns the stated least-extent cofinality requirement. -/
theorem no_epsilon_extent_limit_of_pairTargets {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hT : PairTargetsAbove rows (ε₀ * (ω + 1)))
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠
      ⨆ m, forestExtent (LogicUnity.TrackA.PhiW (2 ^ (m + 1) - 1)) :=
  no_epsilon_extent_limit
    (fun a b hab => ((hR.2 2 (by decide) (by decide) a b).1 hab).1)
    hT (lowWithoutSecond_of_pairTargets hR hT epsilon_lt_pairTarget.le) hP d hd

end LogicUnity.CrossRepo.RnGapReduction
