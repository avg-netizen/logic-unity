import LogicUnity.CrossRepo.JointPinsRankDecode

/-!
# Two ordinal samples test one labelled membership edge

Unavailable labels give false. A single three-variable test with the
name list as parameter relates the source event to the target edge.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon LaverFBridge
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "Ar" => Self ho
variable {d b : Set.Iio o} {u v : Self ho} {c x : Space o}

def Probe (u : Ar) (b : O) (R : Set.Iio b → Set.Iio b → Prop) (p q : O) :=
  ∃ i k : Set.Iio ((A).act u b), i.val = p ∧ k.val = q ∧
    (Strong.initial (a:=u.val) u.prop b).Large {s | R (s i) (s k)}

theorem probe_at (u : Ar) (b : O) (R : Set.Iio b → Set.Iio b → Prop)
    (i k : Set.Iio ((A).act u b)) :
    Probe u b R i.val k.val ↔
      (Strong.initial (a:=u.val) u.prop b).Large {s | R (s i) (s k)} := by
  refine ⟨?_,fun m => ⟨i,k,rfl,rfl,m⟩⟩
  rintro ⟨j,l,h,t,m⟩
  rwa [Subtype.ext h,Subtype.ext t] at m

def Edges (b : O) (c : Space o) (i k : Set.Iio b) :=
  objMem (read c (ground b i)) (read c (ground b k))

theorem Form.edges (c i k : I) : Form (o:=o) (J:=J)
    (fun v _ => objMem (read (v c) (v i)) (read (v c) (v k))) := by
  have t : Form (o:=o) (J:=J)
      (fun v _ => ∃ x y, read (v c) (v i) = x ∧ read (v c) (v k) = y ∧ objMem x y) := by
    apply Form.exObj
    apply Form.exObj
    exact Form.conj (Form.value _ _ _) (Form.conj (Form.value _ _ _) (Form.member _ _))
  exact t.congr fun _ _ => by simp

theorem probe_link (u : Ar) (b : O) [Nonempty (Set.Iio b)] (c : Space o) (p q : O) :
    Probe u b (Edges b c) p q ↔ Link ((A).act u b) (u.val.val c) p q := by
  have point (i k : Set.Iio ((A).act u b)) :
      Probe u b (Edges b c) i.val k.val ↔ Edges ((A).act u b) (u.val.val c) i k := by
    letI : Nonempty (Set.Iio (Horizon.index u.val b)) := ⟨i⟩
    let t : Frame o (Set.Iio ((A).act u b)) :=
      ⟨Fin 3,inferInstance,![.inl c,.inr i,.inr k],fun v _ =>
        objMem (read (v 0) (v 1)) (read (v 0) (v 2)), Form.edges _ _ _⟩
    exact (probe_at u b _ i k).trans
      ((Strong.initial (a:=u.val) u.prop b).criterion u.prop t).symm
  constructor
  · rintro ⟨i,k,rfl,rfl,m⟩
    exact ⟨i.prop,k.prop,(point i k).mp ⟨i,k,rfl,rfl,m⟩⟩
  rintro ⟨l,r,m⟩
  exact (point ⟨p,l⟩ ⟨q,r⟩).mpr m


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.probe_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.edges
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.probe_link
