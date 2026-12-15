import LogicUnity.CrossRepo.RnGapReduction
import Proofs.N61.HigherIncoming

/-!
# A supplier-free epsilon lower bound for proper pure-R₂ pairs

A proper semantic pure-R₁ edge between represented ordinals strictly
decreases the final Cantor-normal-form exponent. This rules out cofinal
pure-R₁ incoming predecessors at every positive ordinal at most ε₀.
Initial reducts then exclude every proper pure-R₂ source at most ε₀.

The full Wilken bounds ε₀·ω and ε₀·(ω+1) are not asserted here.
-/

namespace LogicUnity.CrossRepo.RnEpsilonLowerBound

open Ordinal OriginalProblems.Patterns R1Calculator R1Calculator.OrderedForest
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCorrespondenceCap LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnLowChains LogicUnity.CrossRepo.RnExtentContinuity

/-- Actual ordinals below ε₀ have normal notes. The bound is supplied by
the already verified cofinal PhiW forest subsequence. -/
theorem exists_note_of_lt_epsilon {α : Ord} (hα : α < ε₀) :
    ∃ a : NONote, a.repr = α := by
  rw [← iSup_PhiW_fund] at hα
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hα
  have hm' : α < (toUp (PhiW (2 ^ (m + 1) - 1))).weight.repr := by
    rw [toUp_weight]
    exact hm
  exact exists_nonote_repr_of_lt
    ⟨(toUp (PhiW (2 ^ (m + 1) - 1))).weight, Forest.weight_nf _⟩ hm'

/-- Every proper pure-R₁ edge between normal notes strictly decreases its
final CNF exponent. This is an ordinal rank for increasing proper edges. -/
theorem lastExponent_lt_of_strict_pureR1 {a b : NONote}
    (hab : a.repr < b.repr) (hR : PureR1.R1 a.repr b.repr) :
    (lastExponent b.val).repr < (lastExponent a.val).repr := by
  by_contra hn
  have hround : a.repr + ω ^ (lastExponent a.val).repr ≤ b.repr :=
    principal_rounding b.property hab (le_of_not_gt hn)
  have hend := ((PureR1.endpoint_semantic a b.repr).1 hR).2
  have hsmall : (endpointNF a).repr < a.repr + ω ^ (lastExponent a.val).repr := by
    haveI : ONote.NF a.val := a.property
    haveI : ONote.NF (principalSum (lastExponent a.val)) :=
      principalSum_nf (lastExponent_nf a.property)
    change (a.val + principalSum (lastExponent a.val)).repr < _
    rw [ONote.repr_add]
    exact (add_lt_add_iff_left a.repr).2
      (principalSum_repr_lt_omega_opow (lastExponent_nf a.property))
  exact hsmall.not_ge (hround.trans hend)

/-- Cofinal incoming pure-R₁ predecessors below a represented bound would
produce an infinite descent in the final CNF exponent. -/
theorem no_cofinal_pureR1_predecessors_of_lt_epsilon {c : Ord}
    (h0 : 0 < c) (hc : c < ε₀) :
    ¬ ∀ p < c, ∃ x < c, p < x ∧ PureR1.R1 x c := by
  intro hC
  have hAll : ∀ a : NONote, a.repr < c → PureR1.R1 a.repr c → False := by
    intro a
    refine (InvImage.wf (fun x : NONote => (lastExponent x.val).repr) Ordinal.lt_wf).induction
      (C := fun x => x.repr < c → PureR1.R1 x.repr c → False) a ?_
    intro a ih ha hR
    obtain ⟨y, hy, hay, hyr⟩ := hC a.repr ha
    obtain ⟨b, hb⟩ := exists_note_of_lt_epsilon (hy.trans hc)
    have hab : a.repr < b.repr := by simpa only [hb] using hay
    have habR : PureR1.R1 a.repr b.repr := by
      simpa only [hb] using PureR1.R1_between hR hay.le hy.le
    exact ih b (lastExponent_lt_of_strict_pureR1 hab habR)
      (by simpa only [hb] using hy) (by simpa only [hb] using hyr)
  obtain ⟨x, hx, _, hxr⟩ := hC 0 h0
  obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon (hx.trans hc)
  exact hAll a (by simpa only [ha] using hx) (by simpa only [ha] using hxr)

/-- Every source below ε₀ has its entire pure-R₁ interval below ε₀. -/
theorem no_pureR1_predecessor_epsilon {x : Ord} (hx : x < ε₀) :
    ¬ PureR1.R1 x ε₀ := by
  obtain ⟨a, rfl⟩ := exists_note_of_lt_epsilon hx
  intro hR
  have hend := ((PureR1.endpoint_semantic a ε₀).1 hR).2
  exact (note_repr_lt_epsilon (endpointNF a).val).not_ge hend

/-- Uniform endpoint-inclusive obstruction used by the row-2 source
induction. -/
theorem no_cofinal_pureR1_predecessors_of_le_epsilon {c : Ord}
    (h0 : 0 < c) (hc : c ≤ ε₀) :
    ¬ ∀ p < c, ∃ x < c, p < x ∧ PureR1.R1 x c := by
  rcases hc.lt_or_eq with hlt | rfl
  · exact no_cofinal_pureR1_predecessors_of_lt_epsilon h0 hlt
  · intro hC
    obtain ⟨x, hx, _, hR⟩ := hC 0 h0
    exact no_pureR1_predecessor_epsilon hx hR

/-- Every proper pure-R₂ source lies strictly above ε₀. The induction
eliminates proper row-2 pairs below the current source before invoking
the initial pure-R₁ reduct; no first-pair bound is assumed. -/
theorem epsilon_lt_second_source {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (hab : a < b) (h : rows 2 a b) : (ε₀ : Ord) < a := by
  have hnone : ∀ a : Ord, a ≤ ε₀ → ∀ b, a < b → rows 2 a b → False := by
    intro a
    refine WellFoundedLT.induction
      (motive := fun a => a ≤ ε₀ → ∀ b, a < b → rows 2 a b → False) a ?_
    intro a ih ha b hab h
    have hT : PairTargetsAbove rows a := by
      intro x y hxy hrel
      by_contra hn
      have hya : y < a := lt_of_not_ge hn
      exact ih x (hxy.trans hya) ((hxy.trans hya).le.trans ha) y hxy hrel
    have h0 := (Proofs.N61.strict_row_source_isLimit hR
      (by decide : 0 < 2) (by decide) hab h).bot_lt
    have hC := Proofs.N61.strict_higher_incoming_rowOne hR
      (by decide) (by decide : 2 ≤ 2) (by decide) hab h
    apply no_cofinal_pureR1_predecessors_of_le_epsilon h0 ha
    intro p hp
    obtain ⟨x, hx, hpx, hxa⟩ := hC p hp
    exact ⟨x, hx, hpx,
      (RnGapReduction.first_iff_pureR1_upto hR hT a le_rfl x).1 hxa⟩
  by_contra hn
  exact hnone a (le_of_not_gt hn) b hab h

/-- Source limitness turns the strict ε₀ lower bound into an explicit
closed bound without introducing a new semantic supplier. -/
theorem second_source_ge_epsilon_add_omega {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (hab : a < b) (h : rows 2 a b) : ε₀ + ω ≤ a := by
  have hlim := Proofs.N61.strict_row_source_isLimit hR
    (by decide : 0 < 2) (by decide) hab h
  have hdvd : (ω : Ord) ∣ a :=
    isSuccPrelimit_iff_omega0_dvd.mp hlim.isSuccPrelimit
  simpa only [opow_one] using add_principal_le_of_dvd
    (d := (1 : Ord)) (epsilon_lt_second_source hR hab h)
    (by simpa only [opow_one] using hdvd)

/-- A corresponding unconditional target bound. This is weaker than
the literature's exact first target ε₀·(ω+1). -/
theorem second_target_ge_epsilon_add_omega_add_one {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (hab : a < b) (h : rows 2 a b) : ε₀ + ω + 1 ≤ b :=
  Order.add_one_le_of_lt
    ((second_source_ge_epsilon_add_omega hR hab h).trans_lt hab)

theorem pairTargets_epsilon_add_omega_add_one {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    PairTargetsAbove rows (ε₀ + ω + 1) :=
  fun _ _ hab h => second_target_ge_epsilon_add_omega_add_one hR hab h

/-- Arbitrary coverable positive diagrams with only diagonal row-2
constraints now have low covers under the presentation hypothesis alone. -/
theorem lowWithoutSecond_of_presents {rows : Rows}
    (hR : presents (· ≤ 2) false rows) : LowWithoutSecond rows ε₀ :=
  RnGapReduction.lowWithoutSecond_of_pairTargets hR
    (pairTargets_epsilon_add_omega_add_one hR)
    ((le_self_add : (ε₀ : Ord) ≤ ε₀ + ω).trans le_self_add)

/-- The first supplier-free finite positive least-extent gap. -/
theorem epsilon_gap_of_presents {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ∨ ε₀ + ω + 1 ≤ leastVal rows P d :=
  RnGapReduction.leastExtent_gap_of_pairTargets hR
    (pairTargets_epsilon_add_omega_add_one hR)
    ((le_self_add : (ε₀ : Ord) ≤ ε₀ + ω).trans le_self_add) hP d hd

/-- The low-side classification has no independent numerical premise. -/
theorem low_extent_iff_diagonalSecond_of_presents {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ↔ DiagonalSecond P :=
  RnGapReduction.low_extent_iff_diagonalSecond hR
    (pairTargets_epsilon_add_omega_add_one hR)
    ((le_self_add : (ε₀ : Ord) ≤ ε₀ + ω).trans le_self_add) hP d hd

/-- The high side for the proved weaker threshold is exactly the presence
of a proper row-2 constraint. -/
theorem high_extent_iff_strictSecond_of_presents {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    ε₀ + ω + 1 ≤ leastVal rows P d ↔ ∃ i j, i < j ∧ P.rel 2 i j :=
  RnGapReduction.high_extent_iff_strictSecond hR
    (pairTargets_epsilon_add_omega_add_one hR)
    ((le_self_add : (ε₀ : Ord) ≤ ε₀ + ω).trans le_self_add) hP d hd

/-- Both the unit rank ε₀ and the positive successor probe ε₀+1 are
excluded as untransformed least maxima, with no first-pair supplier. -/
theorem epsilon_and_successor_extents_excluded {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠ ε₀ ∧ leastVal rows P d ≠ ε₀ + 1 := by
  have hlt : (ε₀ : Ord) + 1 < ε₀ + ω + 1 := by
    simpa only [add_assoc] using
      (add_lt_add_iff_left (ε₀ : Ord)).2 (one_lt_omega0.trans (lt_add_one ω))
  rcases epsilon_gap_of_presents hR hP d hd with hsmall | hbig
  · exact ⟨ne_of_lt hsmall, ne_of_lt (hsmall.trans (lt_add_one ε₀))⟩
  · exact ⟨ne_of_gt ((lt_add_one ε₀).trans (hlt.trans_le hbig)),
      ne_of_gt (hlt.trans_le hbig)⟩

/-- The specific ε₀ forest-extent cofinality obstruction no longer needs
the literature's numerical first-pair theorem. -/
theorem no_epsilon_extent_limit_of_presents {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠
      ⨆ m, forestExtent (PhiW (2 ^ (m + 1) - 1)) := by
  rw [iSup_forestExtent_PhiW_fund]
  exact (epsilon_and_successor_extents_excluded hR hP d hd).1

end LogicUnity.CrossRepo.RnEpsilonLowerBound

#print axioms LogicUnity.CrossRepo.RnEpsilonLowerBound.lastExponent_lt_of_strict_pureR1
#print axioms LogicUnity.CrossRepo.RnEpsilonLowerBound.no_cofinal_pureR1_predecessors_of_le_epsilon

#print axioms LogicUnity.CrossRepo.RnEpsilonLowerBound.epsilon_lt_second_source
#print axioms LogicUnity.CrossRepo.RnEpsilonLowerBound.epsilon_gap_of_presents
#print axioms LogicUnity.CrossRepo.RnEpsilonLowerBound.epsilon_and_successor_extents_excluded
#print axioms LogicUnity.CrossRepo.RnEpsilonLowerBound.no_epsilon_extent_limit_of_presents
