import LogicUnity.CrossRepo.JointPinsWellorderIterateLimit
import LogicUnity.CrossRepo.JointPinsWellorderIteratePairs

/-!
# Comparisons from linear rank iterations in transitive sets
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {I K : Type}
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)

/-- Stage with its first map. Cofinality is measured in the actual set. -/
structure SetStage (o : Ordinal.{u}) where
  world : World.{v}
  leg : Space o ↪ₑ[membership] world.Elem
  cofinal : ∀ x : world.Elem, ∃ i : Set.Iio o, x.val ∈ (leg (levels o i)).val

variable (ho)

def SetStage.model (B : SetStage.{u,v} o) : Model.{u,v+1} ho where
  obj := B.world.Elem
  leg := B.leg
  cofinal x _ := B.cofinal x
  wf := B.world.wf

/-- Membership in the union of the images of the bounded graph pieces. -/
def Image (e : RankEmbedding o) (m : MovesObject e) (B : SetStage o) (x y : B.world.Elem) :=
  ∃ i : O, ZFSet.pair x.val y.val ∈ (B.leg (graphAt (baseArrow ho e m) i)).val

/-- The part of a linear iteration visible from the terminal model.
At successor steps the next model has the same underlying transitive set.
The two maps out of it start immediately before and after that step. -/
structure LinearIteration (e : RankEmbedding o) (m : MovesObject e) (X : Type) [LinearOrder X] where
  terminal : SetStage.{u,v} o
  stage : X → SetStage.{u,v} o
  pre : ∀ x, (stage x).world.Elem ↪ₑ[membership] terminal.world.Elem
  post : ∀ x, (stage x).world.Elem ↪ₑ[membership] terminal.world.Elem
  triangle : ∀ x a, pre x ((stage x).leg a) = terminal.leg a
  connect : ∀ x b, ∃ y, Image ho e m (stage x) b y ∧ post x y = pre x b
  later : ∀ x y, x < y → Set.range (post x) ⊆ Set.range (pre y)

namespace LinearIteration
variable {ho} {X : Type} [LinearOrder X] {e : RankEmbedding o} {m : MovesObject e}
variable (C : LinearIteration ho e m X)

def toIteration : Iteration ho e m X where
  terminal := C.terminal.model ho
  stage x := (C.stage x).model ho
  step x := {
    pre := C.pre x
    post := C.post x
    triangle := C.triangle x
    across := by
      intro b
      obtain ⟨y,⟨i,t⟩,a⟩ := C.connect x b
      let g := baseArrow ho e m
      exact ⟨i,graphAt g i,y,graphAt_code g i,graphAt_domain g (C.stage x).leg t,
        graphAt_value g (C.stage x).leg t,a⟩ }
  later := C.later

include C in
theorem tests [WellFoundedLT X] [Uncountable X] : Critical ∧ Tables := C.toIteration.tests

end LinearIteration

/-- The height and the generator may depend on the order. -/
def HasIteration (X : Type) [LinearOrder X] :=
  ∃ (o : Ordinal.{u}) (p : IsSuccPrelimit o) (e : RankEmbedding o) (m : MovesObject e),
    Nonempty (LinearIteration.{u,v} p e m X)

theorem of_countable_iterations
    (h : ∀ X : Type, ∀ [LinearOrder X] [WellFoundedLT X] [Countable X],
      HasIteration.{u,v} X) : Critical ∧ Tables := by
  obtain ⟨o₀,p,e,m,_⟩ := h ℕ
  let L := AppDyadicCritical.leveled_of_F (Strong.total (a:=(generator p e m).val)
    (generator p e m).prop)
  refine ⟨⟨L,?_⟩,⟨L,?_⟩⟩
  · intro X _ _ _
    obtain ⟨_,_,_,_,⟨C⟩⟩ := h X
    exact (C.toIteration.comparisons L).1
  intro X _ _ _
  obtain ⟨_,_,_,_,⟨C⟩⟩ := h X
  exact (C.toIteration.comparisons L).2

#print axioms SetStage.model
#print axioms LinearIteration.toIteration
#print axioms LinearIteration.tests
#print axioms of_countable_iterations

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
