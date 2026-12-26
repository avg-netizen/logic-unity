-- Origin: logic-unity, module LogicUnity.CrossRepo.RnAncestorSupply; 66 of 174 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnUnitWrapping
import Proofs.N61.HigherIncoming

/-! # RnAncestorSupply

5 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnAncestorSupply:
`ancestorSupply_of_second`.
-/

namespace LogicUnity.CrossRepo.RnAncestorSupply

open OriginalProblems.Patterns Ordinal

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

end LogicUnity.CrossRepo.RnAncestorSupply
