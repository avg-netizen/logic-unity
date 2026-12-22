import LogicUnity.CrossRepo.JointPinsWellorderDirectCollapse
import LogicUnity.CrossRepo.JointPinsWellorderDirectEdges

/-!
# Transport of bounded graph steps to transitive sets
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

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
variable (B : Model.{u,v} ho)

noncomputable def setModel : SetStage.{u,v} o where
  world := world B
  leg := (iso B).toElementaryEmbedding.comp B.leg
  cofinal := by
    intro x
    obtain ⟨y,rfl⟩ := (iso B).surjective x
    obtain ⟨d,t⟩ := above B y
    exact ⟨d,(map_mem (iso B).toElementaryEmbedding _ _).mp t⟩

theorem leg_node (x : Space o) : (setModel B).leg x = iso B (B.leg x) := rfl

variable {B} {E : Model.{u,w} ho} {C : Model.{u,t} ho}

noncomputable def through (B : Model.{u,v} ho) (E : Model.{u,w} ho)
    (f : B.obj ↪ₑ[membership] E.obj) :
    (setModel B).world.Elem ↪ₑ[membership] (setModel E).world.Elem :=
  (iso E).toElementaryEmbedding.comp (f.comp (iso B).symm.toElementaryEmbedding)

theorem through_node (f : B.obj ↪ₑ[membership] E.obj) (x : B.obj) :
    through B E f (iso B x) = iso E (f x) := by
  change iso E (f ((iso B).symm (iso B x))) = _
  rw [FirstOrder.Language.Equiv.symm_apply_apply]

theorem through_later {f : B.obj ↪ₑ[membership] E.obj} {g : C.obj ↪ₑ[membership] E.obj}
    (s : Set.range f ⊆ Set.range g) :
    Set.range (through B E f) ⊆ Set.range (through C E g) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,rfl⟩ := (iso B).surjective x
  obtain ⟨b,h⟩ := s (Set.mem_range_self a)
  exact ⟨iso C b,by rw [through_node,through_node,h]⟩

variable {e : RankEmbedding o} {m : MovesObject e}

theorem through_step (S : Successor (baseArrow ho e m) B E) (x : (setModel B).world.Elem) :
    ∃ y, Image ho e m (setModel B) x y ∧ through B E S.post y = through B E S.pre x := by
  obtain ⟨a,rfl⟩ := (iso B).surjective x
  obtain ⟨d,t⟩ := above B a
  let f := baseArrow ho e m
  obtain ⟨b,r,s⟩ := hit f B.leg t
  refine ⟨iso B b,⟨d,?_⟩,?_⟩
  · exact actual_edge ((map_edge (iso B).toElementaryEmbedding _ _ _).mp r)
  rw [through_node,through_node,S.across_any (graphAt_code f d) t s]

variable {X : Type} [LinearOrder X]

noncomputable def setIteration (J : Iteration.{u,v} ho e m X) : LinearIteration.{u,v} ho e m X where
  terminal := setModel J.terminal
  stage a := setModel (J.stage a)
  pre a := through _ _ (J.step a).pre
  post a := through _ _ (J.step a).post
  triangle := by
    intro a x
    rw [leg_node,through_node,(J.step a).triangle,leg_node]
  connect a := through_step (J.step a)
  later a b h := through_later (B:=J.stage a) (C:=J.stage b) (E:=J.terminal) (J.later a b h)

#print axioms setModel
#print axioms through
#print axioms through_node
#print axioms through_later
#print axioms through_step
#print axioms setIteration

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
