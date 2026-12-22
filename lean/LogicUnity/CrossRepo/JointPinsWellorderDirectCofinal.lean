import LogicUnity.CrossRepo.JointPinsWellorderDirectOrder
import LogicUnity.CrossRepo.JointPinsWellorderDirectLift
import LogicUnity.CrossRepo.JointPinsFullLimitStagePush

/-!
# Cofinality, reindexing and the canonical membership model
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

theorem send_strict (F G : Finset X) : StrictMono ((ordinals z X).send F G) := by
  intro i j l
  have t := (map_mem (send z F G) (V i) (V j)).mp ((H).ordinal i j |>.mpr l)
  rw [send_point,send_point] at t
  exact ((H).ordinal ..).mp t

theorem dominates (F G : Finset X) (i : O) :
    i ≤ (ordinals z X).send F G i := (send_strict z F G).id_le i

theorem bound (G : Finset X) (x : Space o) :
    ∃ i : O, Mem x (send z ∅ G (V i)) := by
  obtain ⟨i,u⟩ := (H).exhaustive x
  exact ⟨i,by rw [send_point]; exact (H).increasing (dominates z _ _ _) u⟩

theorem cofinal (x : Stage z X) : ∃ i : O, Mem x (place z ∅ (V i)) := by
  obtain ⟨F,a,rfl⟩ := place_full z x
  obtain ⟨i,u⟩ := bound z F a
  have t := (map_mem (place z F) _ _).mp u
  rw [place_move z (Finset.empty_subset F)] at t
  exact ⟨i,t⟩

variable {z}

noncomputable def Sound.model (h : Sound z X) : Model ho where
  obj := Stage z X
  leg := place z ∅
  cofinal x _ := cofinal z x
  wf := h

variable (z)

noncomputable def push (e : X ↪o Y) : Stage z X ↪ₑ[membership] Stage z Y :=
  ⟨(objects z).push e, fun _ => check_on_copies z _ (fun F => place z (F.map e.toEmbedding))
    (fun F x => (objects z).push_put e F x)⟩

theorem push_place (e : X ↪o Y) (F : Finset X) (x : Space o) :
    push z e (place z F x) = place z (F.map e.toEmbedding) x :=
  (objects z).push_put e F x

theorem push_empty (e : X ↪o Y) (x : Space o) :
    push z e (place z ∅ x) = place z ∅ x := by rw [push_place,Finset.map_empty]

theorem push_comp (e : X ↪o Y) (f : Y ↪o Z) (x : Stage z X) :
    push z f (push z e x) = push z (e.trans f) x := by
  obtain ⟨F,a,rfl⟩ := place_full z x
  rw [push_place,push_place,push_place,Finset.map_map]
  rfl

theorem pull_sound (e : X ↪o Y) (h : Sound z Y) : Sound z X :=
  Subrelation.wf (fun {x y} => (map_mem (push z e) x y).mp) (InvImage.wf (push z e) h)

#print axioms send_strict
#print axioms dominates
#print axioms bound
#print axioms cofinal
#print axioms Sound.model
#print axioms push
#print axioms push_place
#print axioms push_comp
#print axioms pull_sound

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
