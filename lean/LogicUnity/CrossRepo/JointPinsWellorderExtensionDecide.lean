import LogicUnity.CrossRepo.JointPinsWellorderExtensionTree

/-!
# One ground well-order detects simultaneous comparison at a rank embedding
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open Bounds Windows Terms
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)
local notation "act" => Bounds.actions A z
variable {a b d p q x y : Set.Iio o} {i k n : ℕ}
variable {f g : Set.Iio o → Set.Iio o} {R : Set.Iio o → Set.Iio o → Prop}
universe v
variable {L : Type v} {B B' : PrefixData (Set.Iio o) L}
variable {T T' : PrefixTree (Set.Iio o) L}

open Classical in
noncomputable def challenge (q : ComparisonQuery) : O :=
  if t : q.sys.Feasible act then Bounds.Problem.least t q.root else κ 0

theorem challenge_eq (q : ComparisonQuery) (h : q.sys.Feasible act) :
    challenge z q = Bounds.Problem.least h q.root := dif_pos h

theorem unshifted_closed (q : ComparisonQuery) (x : ℕ → O) :
    ¬(comparisonTree act (challenge z)).Branch q x := by
  intro h
  obtain ⟨t,r⟩ := (comparison_branch _ _ _ _).mp h
  rw [challenge_eq z q ⟨x,t⟩] at r
  exact r.not_ge (Bounds.Problem.minimum _ t _)

theorem shifted_closed :
    (∀ q x, ¬(comparisonTree (Bounds.tail act) ((j) ∘ challenge z)).Branch q x) ↔
      Solvable act := by
  constructor
  · intro t
    apply Reflects.solvable
    rintro R i a ⟨x,m,l⟩
    let w := feasible z m
    apply (Bounds.Problem.atMost_iff w i a).mpr
    by_contra! e
    apply t ⟨R,i⟩ x
    apply (comparison_branch _ _ _ _).mpr
    refine ⟨m,?_⟩
    rw [Function.comp_apply,challenge_eq z _ w]
    exact l.trans_lt (Horizon.index_strict z.val e)
  intro t q x h
  obtain ⟨m,r⟩ := (comparison_branch _ _ _ _).mp h
  rw [Function.comp_apply,challenge_eq z _ (feasible z m)] at r
  exact r.not_ge (t.image_le (feasible z m) m q.root)

/-- The same ground well-order is used for every graph, every edge
label and every choice of the vertex carrying the strict challenge. -/
noncomputable def challengeOrder (B : PrefixData O ComparisonQuery) :=
  B.before (comparisonTree act (challenge z))

theorem challenge_wellOrder (B : PrefixData O ComparisonQuery) :
    IsWellOrder O (challengeOrder z B) :=
  (B.wo_iff _).mpr (unshifted_closed z)

theorem challenge_iff (B : PrefixData O ComparisonQuery) :
    WellFounded (LiftRel z (challengeOrder z B)) ↔ Solvable act :=
  ((read_comparison_tree z (challenge z)).order z (query_frozen z) B).trans
    (shifted_closed z)

theorem challenge_tests (B : PrefixData O ComparisonQuery)
    (h : WellFounded (LiftRel z (challengeOrder z B))) : Critical ∧ Tables :=
  ⟨((challenge_iff z B).mp h).critical,((challenge_iff z B).mp h).tables⟩

theorem one_order_test :
    ∃ r : O → O → Prop, IsWellOrder O r ∧ (WellFounded (LiftRel z r) ↔ Solvable act) ∧
      (WellFounded (LiftRel z r) → Critical ∧ Tables) := by
  obtain ⟨B⟩ := query_data z
  exact ⟨_,challenge_wellOrder z B,challenge_iff z B,challenge_tests z B⟩

#print axioms unshifted_closed
#print axioms shifted_closed
#print axioms challenge_wellOrder
#print axioms challenge_iff
#print axioms challenge_tests
#print axioms one_order_test

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
