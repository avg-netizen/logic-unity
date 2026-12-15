import LogicUnity.CrossRepo.RnUnitWrapping
import Proofs.N61.HigherIncoming

/-!
# Ancestors supplied by a proper higher reflection pair

A proper admitted row of level at least two already supplies cofinally many
row-one predecessors of its source. Transitivity makes every predecessor reach
the original target. A finite increasing selection therefore discharges the
`AncestorSupply` hypothesis in the unit-wrapping laws.

This uses the semantic theorem `strict_higher_incoming_rowOne`, whose proof
reflects a two-block formula and closes row one at the limit source. No
arithmetic periodicity or numerical first-pair classification is assumed.
-/

namespace LogicUnity.CrossRepo.RnAncestorSupply

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnUnitWrapping

/-- Cofinal predecessors of a proper higher source also reach its target. -/
theorem higher_predecessors_reach_target
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {j : ℕ} (hj : 2 ≤ j) (hJ : allowed j)
    {c b : Ord} (hcb : c < b) (hpair : rows j c b) :
    ∀ p < c, ∃ x < c, p < x ∧ rows 1 x b := by
  have hcb1 := Proofs.N61.presented_row_down hR h1 hJ
    ((by decide : 1 ≤ 2).trans hj) hpair
  intro p hp
  obtain ⟨x, hx, hpx, hxc⟩ :=
    Proofs.N61.strict_higher_incoming_rowOne hR h1 hj hJ hcb hpair p hp
  exact ⟨x, hx, hpx, Proofs.N61.rowOne_transitive hR h1 hxc hcb1⟩

/-- A cofinal supply of reaching predecessors gives one increasing countable
sequence of them. The sequence need not be cofinal when c has larger
cofinality; its finite restrictions suffice for finite wrapping. -/
theorem increasing_ancestor_sequence
    {rows : Rows} {c b : Ord} (hc : 0 < c)
    (hcof : ∀ p < c, ∃ x < c, p < x ∧ rows 1 x b) :
    ∃ f : ℕ → Ord,
      StrictMono f ∧ (∀ n, f n < c) ∧ ∀ n, rows 1 (f n) b := by
  classical
  let S := {x : Ord // x < c ∧ rows 1 x b}
  obtain ⟨x, hx, _, hreach⟩ := hcof 0 hc
  let start : S := ⟨x, hx, hreach⟩
  have hstep : ∀ x : S, ∃ y : S, x.val < y.val := by
    intro x
    obtain ⟨y, hy, hxy, hyb⟩ := hcof x.val x.property.1
    exact ⟨⟨y, hy, hyb⟩, hxy⟩
  let next : S → S := fun x => Classical.choose (hstep x)
  have hnext (x : S) : x.val < (next x).val := Classical.choose_spec (hstep x)
  let seq : ℕ → S := Nat.rec start (fun _ x => next x)
  have hmono : StrictMono (fun n => (seq n).val) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact hnext (seq n)
  exact ⟨fun n => (seq n).val, hmono,
    fun n => (seq n).property.1, fun n => (seq n).property.2⟩

/-- Finite ancestor supply follows from cofinal reaching predecessors. -/
theorem ancestorSupply_of_cofinal
    {rows : Rows} {c b : Ord} (hc : 0 < c)
    (hcof : ∀ p < c, ∃ x < c, p < x ∧ rows 1 x b) :
    AncestorSupply rows c b := by
  obtain ⟨f, hf, hc, hreach⟩ := increasing_ancestor_sequence hc hcof
  intro n
  exact ⟨fun i => f i.val, fun _ _ hij => hf hij,
    fun i => hc i.val, fun i => hreach i.val⟩

/-- Every proper admitted higher pair supplies all finite ordinary ancestors.
The additive flag and the other admitted levels are unrestricted. -/
theorem ancestorSupply_of_higher
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {j : ℕ} (hj : 2 ≤ j) (hJ : allowed j)
    {c b : Ord} (hcb : c < b) (hpair : rows j c b) :
    AncestorSupply rows c b := by
  have hc := (Proofs.N61.strict_row_source_isLimit hR
    (Nat.zero_lt_of_lt hj) hJ hcb hpair).bot_lt
  exact ancestorSupply_of_cofinal hc
    (higher_predecessors_reach_target hR h1 hj hJ hcb hpair)

/-- The supplier required by the row-two unit diagrams is a semantic theorem. -/
theorem ancestorSupply_of_second
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c b : Ord} (hcb : c < b) (hpair : rows 2 c b) :
    AncestorSupply rows c b :=
  ancestorSupply_of_higher hR h1 le_rfl h2 hcb hpair

/-- All finite stacks attain the target of any proper row-two pair. -/
theorem pairWithRoots_attains_of_second
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c b : Ord} (hcb : c < b) (hpair : rows 2 c b) (n : ℕ) :
    ∃ f, Cov rows (pairWithRoots n) f ∧ f (pairTop n) = b :=
  RnUnitWrapping.pairWithRoots_attains hcb hpair
    (ancestorSupply_of_second hR h1 h2 hcb hpair) n

/-- A target-minimal proper row-two pair calibrates every finite wrapper.
No independent ancestor hypothesis remains. -/
theorem pairWithRoots_leastTop_of_second
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c b : Ord} (hT : PairTargetsAbove rows b)
    (hcb : c < b) (hpair : rows 2 c b) (n : ℕ) :
    leastVal rows (pairWithRoots n) (pairTop n) = b :=
  RnUnitWrapping.pairWithRoots_leastTop hT hcb hpair
    (ancestorSupply_of_second hR h1 h2 hcb hpair) n

/-- At a minimal pair source the supplied ancestors introduce no additional
proper row-two edges, so the full signed finite diagram is attained. -/
theorem exists_exactWrapped_of_second
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c b : Ord} (hS : PairSourcesAbove rows c)
    (hcb : c < b) (hpair : rows 2 c b) (n : ℕ) :
    ∃ g, ExactWrapped rows n g ∧ g (pairTop n) = b :=
  RnUnitWrapping.exists_exactWrapped hR h1 h2 hS hcb hpair
    (ancestorSupply_of_second hR h1 h2 hcb hpair) n

/-- Simultaneous source and target minimality gives the exact least top for
the full finite diagram, without an ancestor supplier as a premise. -/
theorem exactWrapped_isLeast_top_of_second
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c b : Ord} (hS : PairSourcesAbove rows c) (hT : PairTargetsAbove rows b)
    (hcb : c < b) (hpair : rows 2 c b) (n : ℕ) :
    IsLeast {x | ∃ g, ExactWrapped rows n g ∧ g (pairTop n) = x} b :=
  RnUnitWrapping.exactWrapped_isLeast_top hR h1 h2 hS hT hcb hpair
    (ancestorSupply_of_second hR h1 h2 hcb hpair) n

/-- The numerical A-R1006 calibration now needs only a semantic presentation
and the stated first-pair theorem. Finite ordinary wrapping preserves both
the epsilon-zero source rank and the target w+e. -/
theorem unit_wrapping_consistent_of_presents
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hL : RnTopPoint.LeastPair rows)
    (hpair : rows 2 RnTopPoint.w (RnTopPoint.w + RnTopPoint.e))
    (n : ℕ) :
    HasRankU (wrap n pEp) ε₀ ∧ NoEmptyUnit (wrap n pEp) ∧
      leastVal rows (pairWithRoots (n + 1)) (pairTop (n + 1)) =
        RnTopPoint.w + RnTopPoint.e :=
  RnUnitWrapping.unit_wrapping_consistent hL hpair
    (ancestorSupply_of_second hR h1 h2 RnTopPoint.w_lt_we hpair) n

/-- The same numerical calibration holds for exact finite realizations. -/
theorem unit_wrapping_exact_top_of_presents
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hL : RnTopPoint.LeastPair rows)
    (hpair : rows 2 RnTopPoint.w (RnTopPoint.w + RnTopPoint.e))
    (n : ℕ) :
    IsLeast
      {x | ∃ g, ExactWrapped rows (n + 1) g ∧ g (pairTop (n + 1)) = x}
      (RnTopPoint.w + RnTopPoint.e) :=
  exactWrapped_isLeast_top_of_second hR h1 h2
    (fun p q hpq h => (hL p q hpq h).1)
    (fun p q hpq h => (hL p q hpq h).2)
    RnTopPoint.w_lt_we hpair (n + 1)

end LogicUnity.CrossRepo.RnAncestorSupply

#print axioms LogicUnity.CrossRepo.RnAncestorSupply.higher_predecessors_reach_target
#print axioms LogicUnity.CrossRepo.RnAncestorSupply.ancestorSupply_of_higher
#print axioms LogicUnity.CrossRepo.RnAncestorSupply.ancestorSupply_of_second
#print axioms LogicUnity.CrossRepo.RnAncestorSupply.exactWrapped_isLeast_top_of_second
#print axioms LogicUnity.CrossRepo.RnAncestorSupply.unit_wrapping_consistent_of_presents
#print axioms LogicUnity.CrossRepo.RnAncestorSupply.unit_wrapping_exact_top_of_presents
