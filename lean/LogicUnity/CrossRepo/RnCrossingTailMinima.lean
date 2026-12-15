import LogicUnity.CrossRepo.RnSerialMinima
import Proofs.N61.StrictRows
import Proofs.N61.IV6Levels

/-!
# Crossing-tail common-top minima

A pivot `d` of a positive diagram is a *crossing-tail common-top pivot* when
every proper required row-two edge ends at `d`, and no required row-one edge
runs between two distinct points strictly above `d`. Row-one edges from points
at or below `d` into the tail are unrestricted; they may jump over the
row-two pairs ending at `d`.

Main results (positive covers; absent edges are not negations):

* `covAbove_truncateTail` — replacing the tail of any anchored cover by the
  finite successors `g d + 1, g d + 2, …` keeps it an anchored cover
  (right convexity of row one).
* `minimumAbove_cov_of_crossingTailTop` / `minimumMap_cov_of_crossingTailTop` —
  the coordinate minima form a cover, hence the unique pointwise least one.
  A proper row-two target is a limit, so a truncated tail stays below it and
  finite-diagram reflection applies.
* `minimumAbove_tail_eq` / `minimumMap_tail_eq` — the exact tail formula
  `μ x = μ d + (x - d)`.
* `SerialCrossing` and its serial-sum laws, extending `RnSerialMinima.Serial`.
-/

namespace LogicUnity.CrossRepo.RnCrossingTailMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnTopTargetMinima
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnSerialMinima
open Proofs.N61

/-! ### 1. The class -/

/-- No required row-one edge joins two distinct points strictly above `d`. -/
def TailFree (P : Pat2) (d : Fin P.n) : Prop :=
  ∀ i j, d < i → i < j → ¬ P.rel 1 i j

/-- Crossing-tail common-top pivot: proper row-two edges end at `d`, and the
points above `d` carry no row-one edges among themselves. -/
def CrossingTailTop (P : Pat2) (d : Fin P.n) : Prop :=
  SecondTargetsTop P d ∧ TailFree P d

/-- Every common-top block with its pivot greatest belongs to the class. -/
theorem crossingTailTop_of_secondTargetsTop {P : Pat2} {d : Fin P.n}
    (hd : ∀ j, j ≤ d) (ht : SecondTargetsTop P d) : CrossingTailTop P d :=
  ⟨ht, fun i _ hdi _ _ => (hd i).not_gt hdi⟩

/-- An isolated greatest point preserves the class at the same pivot. -/
theorem crossingTailTop_appendIsolated {P : Pat2} {d : Fin P.n}
    (ht : CrossingTailTop P d) : CrossingTailTop (appendIsolated P) d.castSucc := by
  refine ⟨?_, ?_⟩
  · rintro i j hij ⟨a, b, rfl, rfl, hab⟩
    have hab' : a < b := Fin.castSucc_lt_castSucc_iff.mp hij
    rw [ht.1 a b hab' hab]
  · rintro i j hdi hij ⟨a, b, rfl, rfl, hab⟩
    exact ht.2 a b (Fin.castSucc_lt_castSucc_iff.mp hdi)
      (Fin.castSucc_lt_castSucc_iff.mp hij) hab

/-! ### 2. Tail truncation -/

/-- Keep the labels at or below `d`; send the tail to `g d + (x - d)`. -/
def truncateTail {n : ℕ} (d : Fin n) (g : Fin n → Ord) (x : Fin n) : Ord :=
  if x ≤ d then g x else g d + ((x.val - d.val : ℕ) : Ord)

theorem truncateTail_of_le {n : ℕ} {d x : Fin n} (g : Fin n → Ord) (h : x ≤ d) :
    truncateTail d g x = g x := by
  simp [truncateTail, h]

theorem truncateTail_of_not_le {n : ℕ} {d x : Fin n} (g : Fin n → Ord) (h : ¬ x ≤ d) :
    truncateTail d g x = g d + ((x.val - d.val : ℕ) : Ord) := by
  simp [truncateTail, h]

/-- A strictly increasing finite label sequence grows at least by one per step. -/
theorem add_sub_le_of_strictMono {n : ℕ} {g : Fin n → Ord} (hg : StrictMono g)
    {d x : Fin n} (hx : d ≤ x) : g d + ((x.val - d.val : ℕ) : Ord) ≤ g x := by
  suffices key : ∀ k : ℕ, ∀ y : Fin n, y.val = d.val + k → g d + (k : Ord) ≤ g y by
    exact key _ x (by have : d.val ≤ x.val := hx; omega)
  intro k
  induction k with
  | zero =>
    intro y hy
    have : y = d := Fin.ext (by simpa using hy)
    subst this
    simp
  | succ k ih =>
    intro y hy
    have hyl : d.val + k < n := by have := y.isLt; omega
    have hprev := ih ⟨d.val + k, hyl⟩ rfl
    have hlt : g ⟨d.val + k, hyl⟩ < g y := hg (by
      change d.val + k < y.val
      omega)
    rw [Nat.cast_succ, ← add_assoc]
    exact Order.add_one_le_of_lt (hprev.trans_lt hlt)

theorem truncateTail_strictMono {n : ℕ} {d : Fin n} {g : Fin n → Ord}
    (hg : StrictMono g) : StrictMono (truncateTail d g) := by
  intro x y hxy
  by_cases hx : x ≤ d
  · by_cases hy : y ≤ d
    · rw [truncateTail_of_le g hx, truncateTail_of_le g hy]
      exact hg hxy
    · rw [truncateTail_of_le g hx, truncateTail_of_not_le g hy]
      have hpos : (0 : Ord) < ((y.val - d.val : ℕ) : Ord) := by
        have : d.val < y.val := lt_of_not_ge hy
        exact_mod_cast (by omega : 0 < y.val - d.val)
      calc g x ≤ g d := hg.monotone hx
        _ < g d + ((y.val - d.val : ℕ) : Ord) := by
          simpa using (add_lt_add_iff_left (g d)).2 hpos
  · have hy : ¬ y ≤ d := fun hy => hx (hxy.le.trans hy)
    rw [truncateTail_of_not_le g hx, truncateTail_of_not_le g hy]
    apply (add_lt_add_iff_left (g d)).2
    have : x.val < y.val := hxy
    exact_mod_cast (by omega : x.val - d.val < y.val - d.val)

/-- **Lemma 1 (plain form).** Tail truncation preserves positive covers. -/
theorem cov_truncateTail
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {d : Fin P.n} (ht : CrossingTailTop P d)
    {g : Fin P.n → Ord} (hg : Cov rows P g) : Cov rows P (truncateTail d g) := by
  refine ⟨truncateTail_strictMono hg.1, ?_⟩
  intro k hk i j hij
  have hgij := hg.2 k hk i j hij
  have hle : i ≤ j := by
    have := orderedRows_of_presents hR h1 h2 k hk _ _ hgij
    exact le_of_not_gt (fun hji => (hg.1 hji).not_ge this)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rcases hk with rfl | rfl
    · exact first_of_second hR h1 h2 (second_refl_of_presents hR h2 _)
    · exact second_refl_of_presents hR h2 _
  · by_cases hj : j ≤ d
    · rw [truncateTail_of_le g (hle.trans hj), truncateTail_of_le g hj]
      exact hgij
    · rcases hk with rfl | rfl
      · have hi : i ≤ d := le_of_not_gt (fun hdi => ht.2 i j hdi hlt hij)
        rw [truncateTail_of_le g hi, truncateTail_of_not_le g hj]
        exact rowOne_between hR h1
          ((hg.1.monotone hi).trans le_self_add)
          (add_sub_le_of_strictMono hg.1 (lt_of_not_ge hj).le) hgij
      · exact absurd (ht.1 i j hlt hij ▸ le_refl d) hj

/-- **Lemma 1 (anchored form).** -/
theorem covAbove_truncateTail
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {d : Fin P.n} (ht : CrossingTailTop P d) {a : Ord}
    {g : Fin P.n → Ord} (hg : CovAbove rows P a g) :
    CovAbove rows P a (truncateTail d g) := by
  refine ⟨cov_truncateTail hR h1 h2 ht hg.1, fun x => ?_⟩
  by_cases hx : x ≤ d
  · rw [truncateTail_of_le g hx]; exact hg.2 x
  · rw [truncateTail_of_not_le g hx]; exact (hg.2 d).trans_le le_self_add

/-- Finite successors of a point below a limit stay below it. -/
theorem add_natCast_lt_of_isSuccLimit {B c : Ord} (hB : Order.IsSuccLimit B)
    (hc : c < B) (k : ℕ) : c + (k : Ord) < B := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    exact hB.succ_lt ih

/-- A truncated cover lies wholly below any limit above its pivot label. -/
theorem truncateTail_lt_of_isSuccLimit {n : ℕ} {d : Fin n} {g : Fin n → Ord}
    (hg : StrictMono g) {B : Ord} (hB : Order.IsSuccLimit B) (hdB : g d < B) (x : Fin n) :
    truncateTail d g x < B := by
  by_cases hx : x ≤ d
  · rw [truncateTail_of_le g hx]; exact (hg.monotone hx).trans_lt hdB
  · rw [truncateTail_of_not_le g hx]; exact add_natCast_lt_of_isSuccLimit hB hdB _

/-! ### 3. Coordinate minima form a cover -/

/-- **Theorem 2 (anchored).** -/
theorem minimumAbove_cov_of_crossingTailTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (ht : CrossingTailTop P d) :
    CovAbove rows P a (minimumAbove rows P a) := by
  refine ⟨⟨minimumAbove_strictMono hne, ?_⟩, anchor_lt_minimumAbove hne⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · exact minimumAbove_preserves_first hR h1 hne hij
  · have hplain : ∃ g, Cov rows P g := by
      obtain ⟨g, hg⟩ := hne
      exact ⟨g, hg.1⟩
    rcases eq_or_lt_of_le (second_index_le hR h2 hplain hij) with rfl | hlt
    · exact second_refl_of_presents hR h2 _
    · have hj : j = d := ht.1 i j hlt hij
      rw [hj] at hij hlt ⊢
      obtain ⟨f, hf, hfi⟩ := minimumAbove_attained hne i
      have hpair := hf.1.2 2 (Or.inr rfl) i d hij
      have hfd : f d = minimumAbove rows P a d := by
        refine le_antisymm ?_ (minimumAbove_le hf d)
        by_contra hnot
        have hgt : minimumAbove rows P a d < f d := lt_of_not_ge hnot
        obtain ⟨g, hg, hgd⟩ := minimumAbove_attained hne d
        have hlim := strict_higher_row_target_isLimit hR (le_refl 2) h2 (hf.1.1 hlt) hpair
        have hbound : ∀ x, truncateTail d g x < f d :=
          truncateTail_lt_of_isSuccLimit hg.1.1 hlim (hgd.trans_lt hgt)
        obtain ⟨h, hh, hha⟩ := coverAbove_reflect_below hR h1 h2 (by decide : 0 < 2) h2
          hpair (hf.2 i) (covAbove_truncateTail hR h1 h2 ht hg) hbound
        exact lt_irrefl _ ((minimumAbove_le hh i).trans_lt ((hha i).trans_eq hfi))
      rw [← hfi, ← hfd]
      exact hpair

theorem isLeastAbove_of_crossingTailTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (ht : CrossingTailTop P d) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) :=
  ⟨minimumAbove_cov_of_crossingTailTop hR h1 h2 hne d ht,
    fun _ hf => minimumAbove_le hf⟩

/-- **Theorem 2(2), anchored tail formula.** -/
theorem minimumAbove_tail_eq
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (ht : CrossingTailTop P d) {x : Fin P.n} (hx : d ≤ x) :
    minimumAbove rows P a x =
      minimumAbove rows P a d + ((x.val - d.val : ℕ) : Ord) := by
  have hmu := minimumAbove_cov_of_crossingTailTop hR h1 h2 hne d ht
  refine le_antisymm ?_ (add_sub_le_of_strictMono hmu.1.1 hx)
  have hle := minimumAbove_le (covAbove_truncateTail hR h1 h2 ht hmu) x
  by_cases hxd : x ≤ d
  · have hxe : x = d := le_antisymm hxd hx
    subst hxe
    simp
  · rwa [truncateTail_of_not_le _ hxd] at hle

/-- **Theorem 2 (plain).** -/
theorem minimumMap_cov_of_crossingTailTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (ht : CrossingTailTop P d) :
    Cov rows P (minimumMap rows P) := by
  refine ⟨minimumMap_strictMono hne, ?_⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · exact minimumMap_preserves_first hR h1 hne hij
  · rcases eq_or_lt_of_le (second_index_le hR h2 hne hij) with rfl | hlt
    · exact second_refl_of_presents hR h2 _
    · have hj : j = d := ht.1 i j hlt hij
      rw [hj] at hij hlt ⊢
      obtain ⟨f, hf, hfi⟩ := leastVal_attained i hne
      have hpair := hf.2 2 (Or.inr rfl) i d hij
      have hfd : f d = minimumMap rows P d := by
        refine le_antisymm ?_ (minimumMap_le hf d)
        by_contra hnot
        have hgt : minimumMap rows P d < f d := lt_of_not_ge hnot
        obtain ⟨g, hg, hgd⟩ := leastVal_attained d hne
        have hlim := strict_higher_row_target_isLimit hR (le_refl 2) h2 (hf.1 hlt) hpair
        have hbound : ∀ x, truncateTail d g x < f d :=
          truncateTail_lt_of_isSuccLimit hg.1 hlim (hgd.trans_lt hgt)
        obtain ⟨h, hh, hha⟩ := cover_reflect_below hR h1 h2 (by decide : 0 < 2) h2
          hpair (cov_truncateTail hR h1 h2 ht hg) hbound
        exact lt_irrefl _ ((minimumMap_le hh i).trans_lt ((hha i).trans_eq hfi))
      change rows 2 (leastVal rows P i) (minimumMap rows P d)
      rw [← hfi, ← hfd]
      exact hpair

theorem isLeast_of_crossingTailTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (ht : CrossingTailTop P d) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  minimumMap_isLeast_of_cov (minimumMap_cov_of_crossingTailTop hR h1 h2 hne d ht)

/-- Uniqueness of the pointwise least cover. -/
theorem unique_of_crossingTailTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (ht : CrossingTailTop P d)
    {g : Fin P.n → Ord} (hg : IsLeast {f | Cov rows P f} g) :
    g = minimumMap rows P :=
  hg.unique (isLeast_of_crossingTailTop hR h1 h2 hne d ht)

/-- **Theorem 2(2), plain tail formula.** -/
theorem minimumMap_tail_eq
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (ht : CrossingTailTop P d) {x : Fin P.n} (hx : d ≤ x) :
    minimumMap rows P x = minimumMap rows P d + ((x.val - d.val : ℕ) : Ord) := by
  have hmu := minimumMap_cov_of_crossingTailTop hR h1 h2 hne d ht
  refine le_antisymm ?_ (add_sub_le_of_strictMono hmu.1 hx)
  have hle := minimumMap_le (cov_truncateTail hR h1 h2 ht hmu) x
  by_cases hxd : x ≤ d
  · have hxe : x = d := le_antisymm hxd hx
    subst hxe
    simp
  · rwa [truncateTail_of_not_le _ hxd] at hle

/-! ### 4. Serial closure -/

/-- Finite nonempty serial sums of crossing-tail common-top blocks. -/
inductive SerialCrossing : Pat2 → Prop where
  | block {P : Pat2} (d : Fin P.n) (ht : CrossingTailTop P d) : SerialCrossing P
  | sum {P Q : Pat2} (hp : SerialCrossing P) (hq : SerialCrossing Q) :
      SerialCrossing (sumPat P Q)

theorem SerialCrossing.nonempty {P : Pat2} (h : SerialCrossing P) : 0 < P.n := by
  induction h with
  | block d _ => exact (Nat.zero_le d.val).trans_lt d.isLt
  | sum _ _ ih _ => exact ih.trans_le (Nat.le_add_right _ _)

theorem SerialCrossing.greatest {P : Pat2} (h : SerialCrossing P) :
    ∃ d : Fin P.n, ∀ i, i ≤ d := by
  have hp := h.nonempty
  refine ⟨⟨P.n - 1, by omega⟩, ?_⟩
  intro i
  have hi := i.isLt
  change i.val ≤ P.n - 1
  omega

/-- The previous serial class is contained in the new one. -/
theorem Serial.toCrossing {P : Pat2} (h : Serial P) : SerialCrossing P := by
  induction h with
  | block d hd ht => exact .block d (crossingTailTop_of_secondTargetsTop hd ht)
  | sum _ _ ihP ihQ => exact .sum ihP ihQ

theorem serialCrossing_exists_isLeastAbove
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : SerialCrossing P) {a : Ord}
    (hne : ∃ f, CovAbove rows P a f) :
    ∃ f, IsLeast {f | CovAbove rows P a f} f := by
  induction hS generalizing a with
  | block d ht =>
    exact ⟨_, isLeastAbove_of_crossingTailTop hR h1 h2 hne d ht⟩
  | @sum P Q hP _ ihP ihQ =>
    obtain ⟨h, hh⟩ := hne
    obtain ⟨f, hf⟩ := ihP ⟨h ∘ Fin.castAdd Q.n, cov_sum_left hh.1, fun i => hh.2 _⟩
    obtain ⟨d, hd⟩ := hP.greatest
    have hright : ∃ g, CovAbove rows Q (f d) g :=
      ⟨h ∘ Fin.natAdd P.n, cov_sum_right hh.1,
        fun j => (hf.2 ⟨cov_sum_left hh.1, fun i => hh.2 _⟩ d).trans_lt
          (cov_sum_separated hh.1 d j)⟩
    obtain ⟨g, hg⟩ := ihQ hright
    exact ⟨_, isLeastAbove_sum_of_isLeastAbove d hd hf hg⟩

theorem serialCrossing_exists_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : SerialCrossing P) (hne : ∃ f, Cov rows P f) :
    ∃ f, IsLeast {f | Cov rows P f} f := by
  induction hS with
  | block d ht => exact ⟨_, isLeast_of_crossingTailTop hR h1 h2 hne d ht⟩
  | @sum P Q hP hQ ihP _ =>
    obtain ⟨h, hh⟩ := hne
    obtain ⟨f, hf⟩ := ihP ⟨_, cov_sum_left hh⟩
    obtain ⟨d, hd⟩ := hP.greatest
    have hright : ∃ g, CovAbove rows Q (f d) g :=
      ⟨h ∘ Fin.natAdd P.n, cov_sum_right hh,
        fun j => (hf.2 (cov_sum_left hh) d).trans_lt (cov_sum_separated hh d j)⟩
    obtain ⟨g, hg⟩ := serialCrossing_exists_isLeastAbove hR h1 h2 hQ hright
    exact ⟨_, isLeast_sum_of_isLeastAbove d hd hf hg⟩

theorem serialCrossing_minimumAbove_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : SerialCrossing P) {a : Ord} (hne : ∃ f, CovAbove rows P a f) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) := by
  obtain ⟨f, hf⟩ := serialCrossing_exists_isLeastAbove hR h1 h2 hS hne
  have heq : minimumAbove rows P a = f := by
    apply le_antisymm (minimumAbove_le hf.1)
    intro i
    obtain ⟨g, hg, hgi⟩ := minimumAbove_attained hne i
    exact (hf.2 hg i).trans_eq hgi
  rw [heq]
  exact hf

theorem serialCrossing_minimumMap_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : SerialCrossing P) (hne : ∃ f, Cov rows P f) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) := by
  obtain ⟨f, hf⟩ := serialCrossing_exists_isLeast hR h1 h2 hS hne
  have heq : minimumMap rows P = f := by
    apply le_antisymm (minimumMap_le hf.1)
    intro i
    obtain ⟨g, hg, hgi⟩ := leastVal_attained i hne
    exact (hf.2 hg i).trans_eq hgi
  rw [heq]
  exact hf

/-- Constructor formula: minimize the right summand above the left least top. -/
theorem serialCrossing_minimumMap_sum
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P Q : Pat2} (hP : SerialCrossing P) (hQ : SerialCrossing Q)
    (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hne : ∃ h, Cov rows (sumPat P Q) h) :
    minimumMap rows (sumPat P Q) =
      joinMap (minimumMap rows P) (minimumAbove rows Q (minimumMap rows P d)) := by
  have hpne : ∃ f, Cov rows P f := by
    obtain ⟨h, hh⟩ := hne
    exact ⟨_, cov_sum_left hh⟩
  have hf := serialCrossing_minimumMap_isLeast hR h1 h2 hP hpne
  have hqne : ∃ g, CovAbove rows Q (minimumMap rows P d) g := by
    obtain ⟨h, hh⟩ := hne
    exact ⟨h ∘ Fin.natAdd P.n, cov_sum_right hh,
      fun j => (hf.2 (cov_sum_left hh) d).trans_lt (cov_sum_separated hh d j)⟩
  exact (serialCrossing_minimumMap_isLeast hR h1 h2 (.sum hP hQ) hne).unique
    (isLeast_sum_of_isLeastAbove d hd hf
      (serialCrossing_minimumAbove_isLeast hR h1 h2 hQ hqne))

end LogicUnity.CrossRepo.RnCrossingTailMinima

#print axioms LogicUnity.CrossRepo.RnCrossingTailMinima.covAbove_truncateTail
#print axioms LogicUnity.CrossRepo.RnCrossingTailMinima.isLeastAbove_of_crossingTailTop
#print axioms LogicUnity.CrossRepo.RnCrossingTailMinima.minimumAbove_tail_eq
#print axioms LogicUnity.CrossRepo.RnCrossingTailMinima.isLeast_of_crossingTailTop
#print axioms LogicUnity.CrossRepo.RnCrossingTailMinima.minimumMap_tail_eq
#print axioms LogicUnity.CrossRepo.RnCrossingTailMinima.serialCrossing_minimumMap_isLeast
#print axioms LogicUnity.CrossRepo.RnCrossingTailMinima.serialCrossing_minimumMap_sum
