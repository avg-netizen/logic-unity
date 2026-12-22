import LogicUnity.CrossRepo.JointPinsWellorderDirectIteration
import LogicUnity.CrossRepo.JointPinsWellorderDirectEmit

/-!
# The finite-support model embeds elementarily in every terminal model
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
variable {z}
variable (C : Iteration.{u,v} ho (asEmbedding ho z) (asEmbedding_moves ho z) X)

theorem emit_send (F G : Finset X) (x : Space o) :
    emit C (G ∪ F) (send z F G x) = emit C F x := by
  change emit C (G ∪ F) (((objects z).diagram X).send F G x) = _
  induction G using Finset.induction_on with
  | empty => simp [Insertion.diagram]
  | insert a G _ ih =>
    rw [Insertion.action_eq,Finset.insert_union]
    split
    next h =>
      rw [Finset.insert_eq_of_mem h]
      exact ih
    next h =>
      exact (emit_insert C h _).trans ih

theorem link_move (F G : Finset X) (h : F ⊆ G) (x : Space o) :
    link C G (send z F G x) = link C F x := by
  have u := emit_send C F G x
  rw [Finset.union_eq_left.mpr h] at u
  exact u

noncomputable def realize : Stage z X ↪ₑ[membership] C.terminal.obj :=
  lift z (link C) (link_move C)

theorem realize_place (F : Finset X) (x : Space o) :
    realize C (place z F x) = emit C F x := lift_place z (link C) (link_move C) F x

theorem realize_empty (x : Space o) : realize C (place z ∅ x) = C.terminal.leg x := by
  rw [realize_place,emit_empty]

theorem realize_step (a : X) (x : Stage z (Set.Iio a)) :
    realize C (post z a x) = rotate (z:=z) (C.step a) (realize C (pre z a x)) := by
  obtain ⟨F,b,rfl⟩ := place_full z x
  rw [pre_place,post_place,realize_place,realize_place,emit_last C (scope_small a F)]

theorem realize_unique (p : Stage z X → C.terminal.obj)
    (r : ∀ x, p (place z ∅ x) = C.terminal.leg x)
    (s : ∀ a x, p (post z a x) = rotate (z:=z) (C.step a) (p (pre z a x))) :
    p = realize C := by
  apply ext z
  intro F y
  induction F using Finset.induction_on_max with
  | empty => exact (r _).trans (realize_empty C y).symm
  | insert a F w ih =>
    obtain ⟨S,rfl⟩ := scope_full w
    rw [← post_place z a S,s,realize_step,pre_place,ih]

include C in
theorem sound : Sound z X :=
  Subrelation.wf (fun {x y} => (map_mem (realize C) x y).mp)
    (InvImage.wf (realize C) C.terminal.wf)

theorem iteration_iff (z : (universeAlgebra ho).A) (X : Type) [LinearOrder X] :
    Nonempty (Iteration.{u,u+1} ho (asEmbedding ho z) (asEmbedding_moves ho z) X) ↔
      WellFounded (Less z (X:=X)) := by
  rw [← exact_test]
  exact ⟨fun ⟨I⟩ => sound I,fun t => ⟨t.iteration⟩⟩

theorem transitive_sound {e : RankEmbedding o} {m : MovesObject e}
    (L : LinearIteration ho e m X) : WellFounded (Less (generator ho e m) (X:=X)) :=
  (exact_test _ X).mp (sound (z:=generator ho e m) L.toIteration)

#print axioms emit_send
#print axioms realize
#print axioms realize_place
#print axioms realize_step
#print axioms realize_unique
#print axioms sound
#print axioms iteration_iff
#print axioms transitive_sound

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
