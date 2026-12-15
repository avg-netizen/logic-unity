import LogicUnity.CrossRepo.RnCrossingTailMinima
import LogicUnity.CrossRepo.RnTopPoint

/-!
# Crossing-tail minima: Candidate A unit-forest images

Instances of `RnCrossingTailMinima` named in the 2026-12-14 blueprint memo:

* `pepN3pow n` — the image of `p_ep·N(3)^n`: root `0 <₁` every later point,
  pair `1 <₂ 2`, and `n` trailing row-one children of the root. `pepN3pow 1`
  is the memo's `A1`; `RnTopPoint.A1` (root edge only to the top) is also covered.
* `Ac` — `0 <₁ 1,2,3`, `1 <₂ 2`, `1 <₁ 3` (a row-one edge from the pair source
  jumping over the pair target).
* `pairChild` — `c <₂ b <₁ t`, pivot `b`.
* `A2` — two pairs `1 <₂ 2`, `3 <₂ 4` under a common root: **not** in the class
  for any pivot (`A2_not_crossingTailTop`). This is the next boundary.

All results are conditional on coverability only (`∃ f, Cov rows P f`) and on a
presentation admitting rows 1 and 2; they are positive-cover statements.
-/

namespace LogicUnity.CrossRepo.RnCrossingTailExamples

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnSerialMinima
open LogicUnity.CrossRepo.RnCrossingTailMinima

/-- Image of `p_ep·N(3)^n`: root, pair `1 <₂ 2`, then `n` children of the root. -/
def pepN3pow (n : ℕ) : Pat2 :=
  ⟨n + 3, fun k i j => (k = 1 ∧ i.1 = 0 ∧ 1 ≤ j.1) ∨ (k = 2 ∧ i.1 = 1 ∧ j.1 = 2)⟩

/-- The pivot of `pepN3pow n`: the pair target. -/
def pepPivot (n : ℕ) : Fin (pepN3pow n).n := ⟨2, by simp [pepN3pow]⟩

/-- `A_c`: the root reaches every point, `1 <₂ 2`, and `1 <₁ 3`. -/
def Ac : Pat2 :=
  ⟨4, fun k i j => (k = 1 ∧ i.1 = 0 ∧ 1 ≤ j.1) ∨ (k = 1 ∧ i.1 = 1 ∧ j.1 = 3) ∨
    (k = 2 ∧ i.1 = 1 ∧ j.1 = 2)⟩

/-- `c <₂ b <₁ t`, pivot `b` with a required row-one edge into the tail. -/
def pairChild : Pat2 :=
  ⟨3, fun k i j => (k = 2 ∧ i.1 = 0 ∧ j.1 = 1) ∨ (k = 1 ∧ i.1 = 1 ∧ j.1 = 2)⟩

/-- `A2`: nested two-pair block under a common root. -/
def A2 : Pat2 :=
  ⟨5, fun k i j => (k = 1 ∧ i.1 = 0 ∧ 1 ≤ j.1) ∨ (k = 2 ∧ i.1 = 1 ∧ j.1 = 2) ∨
    (k = 2 ∧ i.1 = 3 ∧ j.1 = 4)⟩

/-! ### Membership -/

theorem pepN3pow_crossingTailTop (n : ℕ) : CrossingTailTop (pepN3pow n) (pepPivot n) := by
  refine ⟨?_, ?_⟩
  · intro i j _ h
    rcases h with ⟨h, _, _⟩ | ⟨_, _, hj⟩
    · exact absurd h (by decide)
    · exact Fin.ext hj
  · intro i j hdi _ h
    have hdi' : 2 < i.val := hdi
    rcases h with ⟨_, hi, _⟩ | ⟨h, _, _⟩
    · omega
    · exact absurd h (by decide)

theorem topPointA1_crossingTailTop :
    CrossingTailTop RnTopPoint.A1 ⟨2, by decide⟩ := by
  refine ⟨?_, ?_⟩
  · intro i j _ h
    rcases h with ⟨h, _, _⟩ | ⟨_, _, hj⟩
    · exact absurd h (by decide)
    · exact Fin.ext hj
  · intro i j hdi hij h
    have hdi' : 2 < i.val := hdi
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    change j.val < 4 at hj
    omega

theorem Ac_crossingTailTop : CrossingTailTop Ac ⟨2, by decide⟩ := by
  refine ⟨?_, ?_⟩
  · intro i j _ h
    rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hj⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact Fin.ext hj
  · intro i j hdi _ h
    have hdi' : 2 < i.val := hdi
    rcases h with ⟨_, hi, _⟩ | ⟨_, hi, _⟩ | ⟨h, _, _⟩
    · omega
    · omega
    · exact absurd h (by decide)

theorem pairChild_crossingTailTop : CrossingTailTop pairChild ⟨1, by decide⟩ := by
  refine ⟨?_, ?_⟩
  · intro i j _ h
    rcases h with ⟨_, _, hj⟩ | ⟨h, _, _⟩
    · exact Fin.ext hj
    · exact absurd h (by decide)
  · intro i j hdi hij _
    have hdi' : 1 < i.val := hdi
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    change j.val < 3 at hj
    omega

/-- **Boundary.** `A2` has proper row-two edges with two distinct targets, so it
has no crossing-tail pivot. -/
theorem A2_not_crossingTailTop : ¬ ∃ d, CrossingTailTop A2 d := by
  rintro ⟨d, ht, _⟩
  have h2 := ht ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have h4 := ht ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have := h2.trans h4.symm
  exact absurd (congrArg Fin.val this) (by decide)

/-! ### Least covers and tail formulas -/

section
variable {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
  (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
include hR h1 h2

/-- `p_ep·N(3)^n`: unique pointwise least cover whenever it is coverable. -/
theorem pepN3pow_isLeast (n : ℕ) (hne : ∃ f, Cov rows (pepN3pow n) f) :
    IsLeast {f | Cov rows (pepN3pow n) f} (minimumMap rows (pepN3pow n)) :=
  isLeast_of_crossingTailTop hR h1 h2 hne _ (pepN3pow_crossingTailTop n)

/-- `p_ep·N(3)^n`: the children of the root sit at `μ(b) + r`. -/
theorem pepN3pow_tail (n : ℕ) (hne : ∃ f, Cov rows (pepN3pow n) f)
    (r : ℕ) (hr : r ≤ n) :
    minimumMap rows (pepN3pow n) ⟨2 + r, by simp [pepN3pow]; omega⟩ =
      minimumMap rows (pepN3pow n) (pepPivot n) + (r : Ord) := by
  rw [minimumMap_tail_eq hR h1 h2 hne _ (pepN3pow_crossingTailTop n)
    (show (pepPivot n).val ≤ 2 + r by simp [pepPivot])]
  congr 2
  simp [pepPivot]

/-- The least top of `p_ep·N(3)^n` is `μ(b) + n`. -/
theorem pepN3pow_top (n : ℕ) (hne : ∃ f, Cov rows (pepN3pow n) f) :
    minimumMap rows (pepN3pow n) ⟨n + 2, by simp [pepN3pow]⟩ =
      minimumMap rows (pepN3pow n) (pepPivot n) + (n : Ord) := by
  have := pepN3pow_tail hR h1 h2 n hne n le_rfl
  simpa [Nat.add_comm] using this

/-- The memo's `A1 = pepN3pow 1`: least top `μ(b) + 1`. -/
theorem A1_top (hne : ∃ f, Cov rows (pepN3pow 1) f) :
    minimumMap rows (pepN3pow 1) ⟨3, by simp [pepN3pow]⟩ =
      minimumMap rows (pepN3pow 1) (pepPivot 1) + 1 := by
  simpa using pepN3pow_top hR h1 h2 1 hne

/-- `RnTopPoint.A1` (root edge only to the top): least cover and least top
`μ(b) + 1`, with no `PairsBelow`/`PairsFrom` input. -/
theorem topPointA1_isLeast (hne : ∃ f, Cov rows RnTopPoint.A1 f) :
    IsLeast {f | Cov rows RnTopPoint.A1 f} (minimumMap rows RnTopPoint.A1) ∧
      minimumMap rows RnTopPoint.A1 ⟨3, by decide⟩ =
        minimumMap rows RnTopPoint.A1 ⟨2, by decide⟩ + 1 := by
  refine ⟨isLeast_of_crossingTailTop hR h1 h2 hne _ topPointA1_crossingTailTop, ?_⟩
  have := minimumMap_tail_eq hR h1 h2 hne _ topPointA1_crossingTailTop
    (x := ⟨3, by decide⟩) (by decide)
  simpa using this

/-- `A_c`: least cover; least top `μ(b) + 1`; the jumping edge is realized
there: `μ(c) ≤₁ μ(b) + 1`. -/
theorem Ac_isLeast (hne : ∃ f, Cov rows Ac f) :
    IsLeast {f | Cov rows Ac f} (minimumMap rows Ac) ∧
      minimumMap rows Ac ⟨3, by decide⟩ = minimumMap rows Ac ⟨2, by decide⟩ + 1 ∧
      rows 1 (minimumMap rows Ac ⟨1, by decide⟩) (minimumMap rows Ac ⟨2, by decide⟩ + 1) := by
  have hl := isLeast_of_crossingTailTop hR h1 h2 hne _ Ac_crossingTailTop
  have htop : minimumMap rows Ac ⟨3, by decide⟩ = minimumMap rows Ac ⟨2, by decide⟩ + 1 := by
    have := minimumMap_tail_eq hR h1 h2 hne _ Ac_crossingTailTop
      (x := ⟨3, by decide⟩) (by decide)
    simpa using this
  refine ⟨hl, htop, ?_⟩
  rw [← htop]
  exact hl.1.2 1 (Or.inl rfl) ⟨1, by decide⟩ ⟨3, by decide⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

/-- `c <₂ b <₁ t`: least cover with `μ(t) = μ(b) + 1`, so `μ(b) ≤₁ μ(b) + 1`. -/
theorem pairChild_isLeast (hne : ∃ f, Cov rows pairChild f) :
    IsLeast {f | Cov rows pairChild f} (minimumMap rows pairChild) ∧
      minimumMap rows pairChild ⟨2, by decide⟩ =
        minimumMap rows pairChild ⟨1, by decide⟩ + 1 := by
  refine ⟨isLeast_of_crossingTailTop hR h1 h2 hne _ pairChild_crossingTailTop, ?_⟩
  have := minimumMap_tail_eq hR h1 h2 hne _ pairChild_crossingTailTop
    (x := ⟨2, by decide⟩) (by decide)
  simpa using this

/-- Serial sums of these blocks, e.g. `p_ep·N(3)^m ⊕ A_c ⊕ (c <₂ b <₁ t)`,
have unique pointwise least covers whenever coverable. -/
theorem serial_example_isLeast (m : ℕ)
    (hne : ∃ f, Cov rows (sumPat (sumPat (pepN3pow m) Ac) pairChild) f) :
    IsLeast {f | Cov rows (sumPat (sumPat (pepN3pow m) Ac) pairChild) f}
      (minimumMap rows (sumPat (sumPat (pepN3pow m) Ac) pairChild)) :=
  serialCrossing_minimumMap_isLeast hR h1 h2
    (.sum (.sum (.block _ (pepN3pow_crossingTailTop m)) (.block _ Ac_crossingTailTop))
      (.block _ pairChild_crossingTailTop)) hne

end

end LogicUnity.CrossRepo.RnCrossingTailExamples

#print axioms LogicUnity.CrossRepo.RnCrossingTailExamples.pepN3pow_tail
#print axioms LogicUnity.CrossRepo.RnCrossingTailExamples.topPointA1_isLeast
#print axioms LogicUnity.CrossRepo.RnCrossingTailExamples.Ac_isLeast
#print axioms LogicUnity.CrossRepo.RnCrossingTailExamples.pairChild_isLeast
#print axioms LogicUnity.CrossRepo.RnCrossingTailExamples.A2_not_crossingTailTop
#print axioms LogicUnity.CrossRepo.RnCrossingTailExamples.serial_example_isLeast
