import LogicUnity.CrossRepo.RnSerialMinima
import Proofs.N61.StrictRows

/-!
# Minima for common-target units with crossing row-one tails

All proper row-two requirements end at one pivot. Points after the pivot
have no proper required outgoing row-one edge, but incoming edges may cross
the unit. Finite tail compression preserves positive covers. Proper row-two
targets are limit ordinals, so a compressed lower-pivot cover fits strictly
below a competing target and reflects below its source. This proves joint
coordinate attainment, including anchored covers.
-/

namespace LogicUnity.CrossRepo.RnLimitRowMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnTopTargetMinima
open LogicUnity.CrossRepo.RnSerialMinima
open Proofs.N61

/-- A common row-two target with an antichain tail of row-one leaves.
The row-one source may equal the pivot or precede it. -/
structure CrossingTailTop (P : Pat2) (d : Fin P.n) : Prop where
  second : SecondTargetsTop P d
  first : ∀ i j, i < j → d < j → P.rel 1 i j → i ≤ d

/-- Strict increase on a finite carrier forces the finite ordinal spacing. -/
theorem strictMono_add_sub_le {n : ℕ} {f : Fin n → Ord}
    (hf : StrictMono f) (i j : Fin n) (hij : i ≤ j) :
    f i + ((j.val - i.val : ℕ) : Ord) ≤ f j := by
  have hstep : ∀ m : ℕ, ∀ hm : i.val + m < n,
      f i + (m : Ord) ≤ f ⟨i.val + m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp
    | succ m ih =>
      intro hm
      have hm' : i.val + m < n := by omega
      have hnext := Order.add_one_le_of_lt
        (hf (show (⟨i.val + m, hm'⟩ : Fin n) < ⟨i.val + (m+1), hm⟩ by
          change i.val + m < i.val + (m+1)
          omega))
      calc
        f i + ((m+1 : ℕ) : Ord) = (f i + (m : Ord)) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, add_assoc]
        _ ≤ f ⟨i.val + m, hm'⟩ + 1 := add_le_add (ih hm') le_rfl
        _ ≤ f ⟨i.val + (m+1), hm⟩ := hnext
  have heq : i.val + (j.val - i.val) = j.val := by
    have : i.val ≤ j.val := hij
    omega
  simpa only [heq] using hstep (j.val-i.val) (by rw [heq]; exact j.isLt)

/-- Keep the pivot and its prefix; place all later points consecutively. -/
def truncateTail {P : Pat2} (d : Fin P.n) (f : Fin P.n → Ord)
    (i : Fin P.n) : Ord :=
  if i ≤ d then f i else f d + ((i.val-d.val : ℕ) : Ord)

theorem truncateTail_prefix {P : Pat2} (d : Fin P.n) (f : Fin P.n → Ord)
    {i : Fin P.n} (hi : i ≤ d) : truncateTail d f i = f i := by
  simp [truncateTail, hi]

theorem truncateTail_tail {P : Pat2} (d : Fin P.n) (f : Fin P.n → Ord)
    {i : Fin P.n} (hi : d ≤ i) :
    truncateTail d f i = f d + ((i.val-d.val : ℕ) : Ord) := by
  rcases hi.eq_or_lt with rfl | hi
  · simp [truncateTail]
  · simp [truncateTail, hi.not_ge]

theorem truncateTail_le {P : Pat2} (d : Fin P.n) {f : Fin P.n → Ord}
    (hf : StrictMono f) : truncateTail d f ≤ f := by
  intro i
  by_cases hi : i ≤ d
  · simp [truncateTail, hi]
  · rw [truncateTail, if_neg hi]
    exact strictMono_add_sub_le hf d i (le_of_not_ge hi)

theorem truncateTail_strictMono {P : Pat2} (d : Fin P.n) {f : Fin P.n → Ord}
    (hf : StrictMono f) : StrictMono (truncateTail d f) := by
  intro i j hij
  by_cases hi : i ≤ d
  · by_cases hj : j ≤ d
    · simpa [truncateTail, hi, hj] using hf hij
    · rw [truncateTail, if_pos hi, truncateTail, if_neg hj]
      have hpos : (0 : Ord) < ((j.val-d.val : ℕ) : Ord) := by
        have : 0 < j.val-d.val := by
          have : d.val < j.val := lt_of_not_ge hj
          omega
        exact_mod_cast this
      exact (hf.monotone hi).trans_lt (lt_add_of_pos_right _ hpos)
  · have hj : ¬ j ≤ d := fun h => hi (hij.le.trans h)
    rw [truncateTail, if_neg hi, truncateTail, if_neg hj]
    apply (add_lt_add_iff_left _).2
    have hd : d.val < i.val := lt_of_not_ge hi
    have hij' : i.val < j.val := hij
    exact_mod_cast (show i.val-d.val < j.val-d.val by omega)

theorem cov_truncateTail
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {d : Fin P.n} (ht : CrossingTailTop P d)
    {f : Fin P.n → Ord} (hf : Cov rows P f) :
    Cov rows P (truncateTail d f) := by
  refine ⟨truncateTail_strictMono d hf.1, ?_⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · rcases eq_or_lt_of_le (first_index_le hR h1 ⟨f,hf⟩ hij) with rfl | hlt
    · exact first_of_second hR h1 h2 (second_refl_of_presents hR h2 _)
    · by_cases hj : j ≤ d
      · simpa only [truncateTail_prefix d f (hlt.le.trans hj),
          truncateTail_prefix d f hj] using hf.2 1 (Or.inl rfl) i j hij
      · have hi : i ≤ d := ht.first i j hlt (lt_of_not_ge hj) hij
        rw [truncateTail_prefix d f hi]
        exact rowOne_between hR h1
          ((hf.1.monotone hi).trans (by
            rw [truncateTail_tail d f (le_of_not_ge hj)]
            exact le_self_add))
          (truncateTail_le d hf.1 j) (hf.2 1 (Or.inl rfl) i j hij)
  · rcases eq_or_lt_of_le (second_index_le hR h2 ⟨f,hf⟩ hij) with rfl | hlt
    · exact second_refl_of_presents hR h2 _
    · have hj : j = d := ht.second i j hlt hij
      subst j
      simpa only [truncateTail_prefix d f hlt.le, truncateTail_prefix d f le_rfl]
        using hf.2 2 (Or.inr rfl) i d hij

theorem covAbove_truncateTail
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {d : Fin P.n} (ht : CrossingTailTop P d)
    {a : Ord} {f : Fin P.n → Ord} (hf : CovAbove rows P a f) :
    CovAbove rows P a (truncateTail d f) := by
  refine ⟨cov_truncateTail hR h1 h2 ht hf.1, ?_⟩
  intro i
  by_cases hi : i ≤ d
  · simpa only [truncateTail_prefix d f hi] using hf.2 i
  · rw [truncateTail_tail d f (le_of_not_ge hi)]
    exact (hf.2 d).trans_le le_self_add

/-- A finite tail over a lower pivot lies strictly below a limit ordinal. -/
theorem truncateTail_lt_of_isLimit {P : Pat2} (d : Fin P.n)
    {f : Fin P.n → Ord} (hf : StrictMono f) {B : Ord}
    (hB : Order.IsSuccLimit B) (hd : f d < B) :
    ∀ i, truncateTail d f i < B := by
  intro i
  by_cases hi : i ≤ d
  · rw [truncateTail_prefix d f hi]
    exact (hf.monotone hi).trans_lt hd
  · rw [truncateTail_tail d f (le_of_not_ge hi)]
    exact hB.add_natCast_lt hd _

/-- The source-minimizing cover also minimizes the common row-two target. -/
theorem minimizing_source_attains_pivot
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {d : Fin P.n} (ht : CrossingTailTop P d)
    {f : Fin P.n → Ord} (hf : Cov rows P f) {i : Fin P.n}
    (hid : i < d) (hpair : rows 2 (f i) (f d))
    (hfi : f i = minimumMap rows P i) :
    f d = minimumMap rows P d := by
  apply le_antisymm ?_ (minimumMap_le hf d)
  by_contra hnot
  have hlt : minimumMap rows P d < f d := lt_of_not_ge hnot
  obtain ⟨g,hg,hgd⟩ := leastVal_attained d ⟨f,hf⟩
  have hglt : g d < f d := hgd.trans_lt hlt
  have hL := strict_higher_row_target_isLimit hR (by decide : 2 ≤ 2) h2 (hf.1 hid) hpair
  obtain ⟨q,hq,hqf⟩ := cover_reflect_below hR h1 h2 (by decide : 0 < 2) h2
    hpair (cov_truncateTail hR h1 h2 ht hg) (truncateTail_lt_of_isLimit d hg.1 hL hglt)
  exact ((hqf i).trans_eq hfi).not_ge (minimumMap_le hq i)

theorem minimumMap_cov_of_crossingTailTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {d : Fin P.n}
    (ht : CrossingTailTop P d) : Cov rows P (minimumMap rows P) := by
  refine ⟨minimumMap_strictMono hne, ?_⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · exact minimumMap_preserves_first hR h1 hne hij
  · rcases eq_or_lt_of_le (second_index_le hR h2 hne hij) with rfl | hlt
    · exact second_refl_of_presents hR h2 _
    · have hj : j = d := ht.second i j hlt hij
      subst j
      obtain ⟨f,hf,hfi⟩ := leastVal_attained i hne
      have hpair := hf.2 2 (Or.inr rfl) i d hij
      have hfd := minimizing_source_attains_pivot hR h1 h2 ht hf hlt hpair hfi
      simpa only [hfi, hfd, minimumMap] using hpair

theorem isLeast_of_crossingTailTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {d : Fin P.n}
    (ht : CrossingTailTop P d) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  minimumMap_isLeast_of_cov (minimumMap_cov_of_crossingTailTop hR h1 h2 hne ht)

theorem minimumMap_tail_eq
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {d : Fin P.n}
    (ht : CrossingTailTop P d) (i : Fin P.n) (hi : d ≤ i) :
    minimumMap rows P i = minimumMap rows P d + ((i.val-d.val : ℕ) : Ord) := by
  have hm := minimumMap_cov_of_crossingTailTop hR h1 h2 hne ht
  apply le_antisymm
  · simpa only [truncateTail_tail d _ hi] using
      minimumMap_le (cov_truncateTail hR h1 h2 ht hm) i
  · exact strictMono_add_sub_le hm.1 d i hi

/-- Anchors survive the same finite tail compression and reflection argument. -/
theorem minimumAbove_cov_of_crossingTailTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f) {d : Fin P.n}
    (ht : CrossingTailTop P d) : CovAbove rows P a (minimumAbove rows P a) := by
  refine ⟨⟨minimumAbove_strictMono hne, ?_⟩, anchor_lt_minimumAbove hne⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · exact minimumAbove_preserves_first hR h1 hne hij
  · have hplain : ∃ f, Cov rows P f := by
      obtain ⟨f,hf⟩ := hne
      exact ⟨f,hf.1⟩
    rcases eq_or_lt_of_le (second_index_le hR h2 hplain hij) with rfl | hlt
    · exact second_refl_of_presents hR h2 _
    · have hj : j = d := ht.second i j hlt hij
      subst j
      obtain ⟨f,hf,hfi⟩ := minimumAbove_attained hne i
      have hpair := hf.1.2 2 (Or.inr rfl) i d hij
      have hfd : f d = minimumAbove rows P a d := by
        apply le_antisymm ?_ (minimumAbove_le hf d)
        by_contra hnot
        obtain ⟨g,hg,hgd⟩ := minimumAbove_attained hne d
        have hglt : g d < f d := hgd.trans_lt (lt_of_not_ge hnot)
        have hL := strict_higher_row_target_isLimit hR (by decide : 2 ≤ 2) h2
          (hf.1.1 hlt) hpair
        obtain ⟨q,hq,hqf⟩ := coverAbove_reflect_below hR h1 h2
          (by decide : 0 < 2) h2 hpair (hf.2 i)
          (covAbove_truncateTail hR h1 h2 ht hg)
          (truncateTail_lt_of_isLimit d hg.1.1 hL hglt)
        exact ((hqf i).trans_eq hfi).not_ge (minimumAbove_le hq i)
      simpa only [hfi,hfd] using hpair

theorem isLeastAbove_of_crossingTailTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f) {d : Fin P.n}
    (ht : CrossingTailTop P d) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) :=
  ⟨minimumAbove_cov_of_crossingTailTop hR h1 h2 hne ht,
    fun _ hf => minimumAbove_le hf⟩

theorem minimumAbove_tail_eq
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f) {d : Fin P.n}
    (ht : CrossingTailTop P d) (i : Fin P.n) (hi : d ≤ i) :
    minimumAbove rows P a i =
      minimumAbove rows P a d + ((i.val-d.val : ℕ) : Ord) := by
  have hm := minimumAbove_cov_of_crossingTailTop hR h1 h2 hne ht
  apply le_antisymm
  · simpa only [truncateTail_tail d _ hi] using
      minimumAbove_le (covAbove_truncateTail hR h1 h2 ht hm) i
  · exact strictMono_add_sub_le hm.1.1 d i hi

end LogicUnity.CrossRepo.RnLimitRowMinima

#print axioms LogicUnity.CrossRepo.RnLimitRowMinima.isLeast_of_crossingTailTop
#print axioms LogicUnity.CrossRepo.RnLimitRowMinima.minimumMap_tail_eq
#print axioms LogicUnity.CrossRepo.RnLimitRowMinima.isLeastAbove_of_crossingTailTop
#print axioms LogicUnity.CrossRepo.RnLimitRowMinima.minimumAbove_tail_eq
