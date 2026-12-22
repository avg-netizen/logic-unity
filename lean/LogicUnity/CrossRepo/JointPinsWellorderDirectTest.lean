import LogicUnity.CrossRepo.JointPinsWellorderDirectConverse
import LogicUnity.CrossRepo.JointPinsWellorderDirectSetModel

/-!
# An exact all-level criterion for iteration in transitive sets
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)

theorem transitive_iff (e : RankEmbedding o) (m : MovesObject e) (X : Type) [LinearOrder X]
    (ho : IsSuccPrelimit o) :
    Nonempty (LinearIteration.{u,u+1} ho e m X) ↔
      WellFounded (Less (generator ho e m) (X:=X)) := by
  refine ⟨fun ⟨L⟩ => transitive_sound L,?_⟩
  intro h
  have t := (exact_test (generator ho e m) X).mpr h
  exact ⟨setIteration t.iteration⟩

theorem transitive_test (X : Type) [LinearOrder X] :
    Nonempty (LinearIteration.{u,u+1} ho (asEmbedding ho z) (asEmbedding_moves ho z) X) ↔
      Sound z X :=
  (transitive_iff _ _ _ _).trans (exact_test z X).symm

theorem countable_lift (x : ℕ → Stage z X) :
    ∃ (S : Set X) (_ : S.Countable) (y : ℕ → Stage z S),
      ∀ i, push z (OrderEmbedding.subtype (· ∈ S)) (y i) = x i := by
  classical
  choose F a h using fun i => place_full z (x i)
  let S : Set X := ⋃ i, ↑(F i)
  have u (i : ℕ) : ∀ b ∈ F i, b ∈ S := fun _ l => Set.mem_iUnion.mpr ⟨i,l⟩
  refine ⟨S,Set.countable_iUnion (fun i => (F i).countable_toSet),
    fun i => place z ((F i).subtype (· ∈ S)) (a i),?_⟩
  intro i
  rw [push_place,show ((F i).subtype (· ∈ S)).map
    (OrderEmbedding.subtype (· ∈ S)).toEmbedding = F i from Finset.subtype_map_of_mem (u i)]
  exact h i

def Iterable := ∀ X : Type, ∀ [LinearOrder X] [WellFoundedLT X], Sound z X

theorem iterable_iff : Iterable z ↔
    ∀ X : Type, ∀ [LinearOrder X] [WellFoundedLT X] [Countable X], Sound z X := by
  refine ⟨fun h X _ _ _ => h X,?_⟩
  intro h X _ _
  rw [Sound,wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨x,l⟩
  obtain ⟨S,c,y,p⟩ := countable_lift z x
  haveI : Countable S := c.to_subtype
  apply (wellFounded_iff_isEmpty_descending_chain.mp (h S)).false
  refine ⟨y,fun i => ?_⟩
  rw [map_mem (push z (OrderEmbedding.subtype (· ∈ S))),p,p]
  exact l i

theorem uncountable (X : Type) [LinearOrder X] [WellFoundedLT X] [Uncountable X] :
    Iterable z ↔ Sound z X := by
  refine ⟨fun h => h X,?_⟩
  intro h
  apply (iterable_iff z).mpr
  intro Y _ _ _
  obtain ⟨e⟩ := countable_inside Y X
  exact pull_sound z e h

theorem single_test :
    Iterable z ↔ WellFounded (Less z (X:=FirstUncountable)) := by
  haveI := first_uncountable
  exact (uncountable z FirstUncountable).trans (exact_test z _)

theorem iterable_sets : Iterable z ↔
    ∀ X : Type, ∀ [LinearOrder X] [WellFoundedLT X] [Countable X],
      Nonempty (LinearIteration.{u,u+1} ho (asEmbedding ho z) (asEmbedding_moves ho z) X) := by
  rw [iterable_iff]
  exact ⟨fun h X _ _ _ => (transitive_test z X).mpr (h X),
    fun h X _ _ _ => (transitive_test z X).mp (h X)⟩

theorem iterable_tests (h : Iterable z) : Critical ∧ Tables := by
  haveI := first_uncountable
  exact (h FirstUncountable).tests

#print axioms transitive_iff
#print axioms transitive_test
#print axioms countable_lift
#print axioms iterable_iff
#print axioms uncountable
#print axioms single_test
#print axioms iterable_sets
#print axioms iterable_tests

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
