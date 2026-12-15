import LogicUnity.CrossRepo.RnSharpSourceBound
import Proofs.N61.PureHigherTargetWidth

/-!
# A full epsilon tail below the first pure-R₂ target

Arbitrarily long first-row chains cannot fit below a bound below ε₀.
The proof uses the semantic calculator bridge only on its proved notation
horizon. At a minimal proper row-two target, reached-tail locality transfers
late chains to that semantic relation. This forces a full epsilon tail
between the first source and the first target.
-/

namespace LogicUnity.CrossRepo.RnSharpTargetBound

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open R1Calculator R1Calculator.OrderedForest
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnLowChains
open LogicUnity.CrossRepo.RnEpsilonLowerBound
open LogicUnity.CrossRepo.RnSharpSourceBound
open LogicUnity.CrossRepo.RnFirstPairMinima
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentGap
open scoped Ordinal

/-- The chain-forest weights are the finite iterates of exponentiation by ω. -/
theorem chainForest_weight (n : ℕ) :
    (chainForest n).weight.repr = (fun a : Ord => ω ^ a)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [chainForest, Forest.weight_cons_repr, ih]
      simp only [Forest.weight, ONote.repr, add_zero, Function.iterate_succ_apply']

/-- A strictly increasing semantic first-row chain realizes its nested forest. -/
theorem chainForest_realizes_of_chain :
    ∀ n (f : Fin (chainForest n).size → Ord),
      StrictMono f → (∀ i j, i < j → R1Calculator.PureR1.R1 (f i) (f j)) →
      RealizesR1 (chainForest n) f
  | 0, _, _, _ => True.intro
  | n + 1, f, hmono, hrel => by
      let fc : Fin (chainForest n).size → Ord :=
        fun i => f (Fin.castAdd 0 i).succ
      have hc : StrictMono fc := by
        intro i j hij
        apply hmono
        change i.val + 1 < j.val + 1
        exact Nat.succ_lt_succ hij
      have hr : ∀ i j, i < j → R1Calculator.PureR1.R1 (fc i) (fc j) := by
        intro i j hij
        apply hrel
        change i.val + 1 < j.val + 1
        exact Nat.succ_lt_succ hij
      refine ⟨chainForest_realizes_of_chain n fc hc hr, True.intro, ?_, ?_, ?_⟩
      · intro i
        exact ⟨hmono (show (0 : Fin ((chainForest n).size + 0 + 1)) <
          (Fin.castAdd 0 i).succ by exact Nat.succ_pos _),
          hrel _ _ (show (0 : ℕ) < i.val + 1 from Nat.succ_pos _)⟩
      · intro j
        exact Fin.elim0 j
      · intro i j
        exact Fin.elim0 j

/-- A uniform sub-epsilon bound cannot contain semantic row-one chains of
all finite lengths. Positivity is essential for the forest cut at zero. -/
theorem no_unbounded_pureR1_chains_below_epsilon {c : Ord} (hc : c < ε₀) :
    ¬ (∀ n : ℕ, ∃ f : Fin n → Ord, StrictMono f ∧
      (∀ i, 0 < f i ∧ f i < c) ∧
      ∀ i j, i < j → R1Calculator.PureR1.R1 (f i) (f j)) := by
  intro hchains
  obtain ⟨n, hn⟩ := lt_epsilon_zero.mp hc
  obtain ⟨f, hf, hb, hrel⟩ := hchains (chainForest n).size
  obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon hc
  have hreal := chainForest_realizes_of_chain n f hf hrel
  have hmin := (bridge_level1_semantic (chainForest n) ONote.NF.zero).2.2.1 a f hreal
    (fun i => (hb i).1) (fun i => by rw [ha]; exact (hb i).2)
  have hbound : Forest.extent (chainForest n) 0 f ≤ c := by
    apply max_le zero_le
    exact Finset.sup_le (fun i _ => (hb i).2.le)
  have hmin' : (principalSum (chainForest n).weight).repr ≤
      Forest.extent (chainForest n) 0 f := by
    simpa only [ONote.repr, zero_add] using hmin
  have hweight : (chainForest n).weight.repr ≤ c :=
    (repr_le_principalSum (Forest.weight_nf _)).trans (hmin'.trans hbound)
  rw [chainForest_weight] at hweight
  exact hn.not_ge hweight

/-- Adjacent first-row edges determine every forward edge of a finite chain. -/
theorem rowOne_chain_all {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) {n : ℕ}
    (f : Fin (n + 1) → Ord)
    (he : ∀ i : Fin n, rows 1 (f i.castSucc) (f i.succ)) :
    ∀ j i, i < j → rows 1 (f i) (f j) := by
  intro j
  induction j using Fin.induction with
  | zero =>
      intro i hij
      exact False.elim (Nat.not_lt_zero i.val hij)
  | succ j ih =>
      intro i hij
      have hij' : i ≤ j.castSucc := by
        change i.val ≤ j.val
        change i.val < j.val + 1 at hij
        omega
      rcases hij'.lt_or_eq with hlt | rfl
      · exact rowOne_transitive hR h1 (ih i hlt) (he j)
      · exact he j

/-- Before a minimal row-two target, the interior of a reached tail agrees
with semantic pure R₁. The target endpoint itself is deliberately excluded. -/
theorem first_row_tail_before_minimal_target {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (hab : a < b) (hfirst : rows 1 a b) (hT : PairTargetsAbove rows b) :
    ∀ c < b - a, ∀ x, 0 < x →
      (rows 1 (a + x) (a + c) ↔ R1Calculator.PureR1.R1 x c) := by
  intro c hc x hx
  have hshift : a + (b - a) = b := Ordinal.add_sub_cancel_of_le hab.le
  have hac : a + c < b := by
    rw [← hshift]
    exact (add_lt_add_iff_left a).2 hc
  have hroot : rows 1 a (a + c) := rowOne_between hR (by decide)
    le_self_add hac.le hfirst
  have hno : ∀ u v, a < v → v ≤ a + c →
      ∀ k, 2 ≤ k → k ≤ 2 → (rows k u v ↔ u = v) := by
    intro u v _ hv k hk hk'
    have hk2 : k = 2 := by omega
    subst k
    constructor
    · intro he
      have huv := presented_row_le hR (by decide : 2 ≤ 2) he
      by_contra hne
      exact (hv.trans_lt hac).not_ge (hT u v (lt_of_le_of_ne huv hne) he)
    · rintro rfl
      exact row_reflexive hR (by decide : 0 < 2) (by decide) u
  have hlocal := interior_first_row_agreement_finite hR (by decide)
    (presents_canon (· ≤ 1) false) hroot hno c le_rfl x hx
  exact hlocal.trans (RnSemanticPresentation.canonical_first_iff x c)

/-- A minimal proper row-two target lies at least a full epsilon tail above
any of its proper row-two sources. No numerical pair witness is assumed. -/
theorem source_add_epsilon_le_minimal_target {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (hab : a < b) (hpair : rows 2 a b) (hT : PairTargetsAbove rows b) :
    a + ε₀ ≤ b := by
  by_contra hn
  have hsmall : b - a < ε₀ := by
    apply (add_lt_add_iff_left a).1
    rw [Ordinal.add_sub_cancel_of_le hab.le]
    exact lt_of_not_ge hn
  have hfirst := presented_row_down hR (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)
    (by decide : 1 ≤ 2) hpair
  have hagree := first_row_tail_before_minimal_target hR hab hfirst hT
  apply no_unbounded_pureR1_chains_below_epsilon hsmall
  intro n
  obtain ⟨f, hf, haf, hedge⟩ :=
    higher_target_late_chains hR (by decide : 1 ≤ 2)
      (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) hab hpair n a hab
  have hmono : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (fun i => (hedge i).1)
  have ha (i : Fin (n + 1)) : a < f i :=
    haf.trans_le (hmono.monotone (Fin.zero_le i))
  have hshift (i : Fin (n + 1)) : a + (f i - a) = f i :=
    Ordinal.add_sub_cancel_of_le (ha i).le
  have hbshift : a + (b - a) = b := Ordinal.add_sub_cancel_of_le hab.le
  have hbound (i : Fin (n + 1)) : f i - a < b - a := by
    apply (add_lt_add_iff_left a).1
    rw [hshift, hbshift]
    exact hf i
  let g : Fin n → Ord := fun i => f i.castSucc - a
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i j hij
    apply (add_lt_add_iff_left a).1
    change a + (f i.castSucc - a) < a + (f j.castSucc - a)
    rw [hshift, hshift]
    exact hmono hij
  · intro i
    exact ⟨pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr (ha i.castSucc)), hbound i.castSucc⟩
  · intro i j hij
    have hpos : 0 < f i.castSucc - a :=
      pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr (ha i.castSucc))
    have he := hagree (f j.castSucc - a) (hbound j.castSucc) (f i.castSucc - a) hpos
    rw [hshift, hshift] at he
    exact he.1 (rowOne_chain_all hR (by decide : 1 ≤ 2) f
      (fun i => (hedge i).2) j.castSucc i.castSucc hij)

/-- The two simultaneous first-pair minima are separated by at least ε₀. -/
theorem firstSource_add_epsilon_le_firstTarget {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (hne : HasStrictSecond rows) :
    firstSource rows + ε₀ ≤ firstTarget rows := by
  have h := firstPair_minima hR (by decide) (by decide) hne
  exact source_add_epsilon_le_minimal_target hR h.lt h.rel h.target_min

/-- The sharp candidate first-target lower bound follows from pure-R₂
semantics. Equality and existence at that bound remain separate obligations. -/
theorem second_target_ge_epsilon_mul_omega_add_epsilon {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (hab : a < b) (hpair : rows 2 a b) : ε₀ * ω + ε₀ ≤ b := by
  have hne : HasStrictSecond rows := ⟨a, b, hab, hpair⟩
  exact ((add_le_add (firstSource_ge_epsilon_mul_omega hR hne) le_rfl).trans
    (firstSource_add_epsilon_le_firstTarget hR hne)).trans (firstTarget_le hab hpair)

theorem second_target_ge_epsilon_mul_omega_succ {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (hab : a < b) (hpair : rows 2 a b) : ε₀ * (ω + 1) ≤ b := by
  simpa only [mul_add_one] using
    second_target_ge_epsilon_mul_omega_add_epsilon hR hab hpair

/-- Every proper target obeys the sharp numerical lower bound. -/
theorem pairTargets_epsilon_mul_omega_succ {rows : Rows}
    (hR : presents (· ≤ 2) false rows) : PairTargetsAbove rows (ε₀ * (ω + 1)) :=
  fun _ _ hab hpair => second_target_ge_epsilon_mul_omega_succ hR hab hpair

/-- The original numerical lower-bound supplier for the unit encoding is
now a theorem. Its name does not assert pair existence or equality. -/
theorem leastPair_of_presents {rows : Rows}
    (hR : presents (· ≤ 2) false rows) : RnTopPoint.LeastPair rows := by
  intro a b hab hpair
  exact ⟨second_source_ge_epsilon_mul_omega hR hab hpair,
    second_target_ge_epsilon_mul_omega_add_epsilon hR hab hpair⟩

theorem firstTarget_ge_epsilon_mul_omega_succ {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (hne : HasStrictSecond rows) :
    ε₀ * (ω + 1) ≤ firstTarget rows := by
  have h := firstPair_minima hR (by decide) (by decide) hne
  exact second_target_ge_epsilon_mul_omega_succ hR h.lt h.rel

/-- If the proposed numerical pair is supplied, both canonical coordinates
are exactly its coordinates. Only the pair witness remains a premise. -/
theorem firstPair_eq_of_numerical_witness {rows : Rows}
    (hR : presents (· ≤ 2) false rows)
    (hpair : rows 2 RnTopPoint.w (RnTopPoint.w + RnTopPoint.e)) :
    firstSource rows = RnTopPoint.w ∧
      firstTarget rows = RnTopPoint.w + RnTopPoint.e := by
  have hL := leastPair_of_presents hR
  have hnum : FirstPair rows RnTopPoint.w (RnTopPoint.w + RnTopPoint.e) :=
    ⟨RnTopPoint.w_lt_we, hpair, fun a b hab h => (hL a b hab h).1,
      fun a b hab h => (hL a b hab h).2⟩
  exact firstPair_unique
    (firstPair_minima hR (by decide) (by decide) ⟨_, _, hnum.lt, hnum.rel⟩) hnum

/-- The unit-wrapper calibration no longer needs either numerical lower
bounds or ancestor supply as independent assumptions. Pair existence at the
proposed coordinates is the sole remaining numerical premise. -/
theorem unit_wrapping_calibration_of_numerical_witness {rows : Rows}
    (hR : presents (· ≤ 2) false rows)
    (hpair : rows 2 RnTopPoint.w (RnTopPoint.w + RnTopPoint.e)) (n : ℕ) :
    HasRankU (wrap n pEp) ε₀ ∧ NoEmptyUnit (wrap n pEp) ∧
      leastVal rows (RnUnitWrapping.pairWithRoots (n + 1))
        (RnUnitWrapping.pairTop (n + 1)) = RnTopPoint.w + RnTopPoint.e :=
  RnAncestorSupply.unit_wrapping_consistent_of_presents hR (by decide) (by decide)
    (leastPair_of_presents hR) hpair n

theorem epsilon_le_sharp_target : (ε₀ : Ord) ≤ ε₀ * (ω + 1) := by
  rw [mul_add_one]
  exact epsilon_le_epsilon_mul_omega.trans le_self_add

/-- Every coverable positive finite diagram, designated at its greatest
point, has least maximum below ε₀ or at least ε₀·(ω+1). -/
theorem epsilon_mul_omega_succ_gap {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ∨ ε₀ * (ω + 1) ≤ leastVal rows P d :=
  RnGapReduction.leastExtent_gap_of_pairTargets hR
    (pairTargets_epsilon_mul_omega_succ hR) epsilon_le_sharp_target hP d hd

/-- The high side of the sharp gap is exactly a proper row-two constraint.
The theorem concerns least maxima, not possible internal coordinates. -/
theorem high_extent_iff_strictSecond_at_sharp_target {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    ε₀ * (ω + 1) ≤ leastVal rows P d ↔ ∃ i j, i < j ∧ P.rel 2 i j :=
  RnGapReduction.high_extent_iff_strictSecond hR
    (pairTargets_epsilon_mul_omega_succ hR) epsilon_le_sharp_target hP d hd

/-- All sub-epsilon offsets above ε₀·ω are excluded as least maxima. -/
theorem epsilon_mul_omega_tail_extents_excluded {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d)
    {δ : Ord} (hδ : δ < ε₀) :
    leastVal rows P d ≠ ε₀ * ω + δ := by
  rcases epsilon_mul_omega_succ_gap hR hP d hd with hsmall | hbig
  · exact ne_of_lt (hsmall.trans_le (epsilon_le_epsilon_mul_omega.trans le_self_add))
  · have hlt : ε₀ * ω + δ < ε₀ * (ω + 1) := by
      rw [mul_add_one]
      exact (add_lt_add_iff_left (ε₀ * ω)).2 hδ
    exact ne_of_gt (hlt.trans_le hbig)

end LogicUnity.CrossRepo.RnSharpTargetBound

#print axioms LogicUnity.CrossRepo.RnSharpTargetBound.no_unbounded_pureR1_chains_below_epsilon
#print axioms LogicUnity.CrossRepo.RnSharpTargetBound.source_add_epsilon_le_minimal_target
#print axioms LogicUnity.CrossRepo.RnSharpTargetBound.firstSource_add_epsilon_le_firstTarget
#print axioms LogicUnity.CrossRepo.RnSharpTargetBound.second_target_ge_epsilon_mul_omega_succ
