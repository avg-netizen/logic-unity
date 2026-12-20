import LogicUnity.CrossRepo.JointPinsRankProbe

/-!
# Singleton tests and the action on all source labels

One probe for each singleton detects where that level was moved.
One other binary relation, read at arbitrary pairs, identifies the
embedding on the rank enumerated by the labels.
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

theorem probe_single (u : Ar) (b : O) (i : Set.Iio b) (p : O) :
    Probe u b (fun y _ => y = i) p p ↔ p = (A).act u i.val := by
  letI : Nonempty (Set.Iio b) := ⟨i⟩
  letI : Nonempty (Set.Iio (Horizon.index u.val b)) :=
    ⟨⟨_,(A).act_strictMono u i.prop⟩⟩
  have t (j : Set.Iio ((A).act u b)) :
      Probe u b (fun y _ => y = i) j.val j.val ↔ j.val = (A).act u i.val := by
    rw [probe_at]
    refine ((Strong.initial (a:=u.val) u.prop b).const_large u.prop j i).symm.trans ?_
    change levels o j.val = u.val.val (levels o i.val) ↔ _
    rw [←show levels o ((A).act u i.val) = u.val.val (levels o i.val) from point_index u.val i.val,
      Function.Embedding.apply_eq_iff_eq]
  constructor
  · intro s
    obtain ⟨j,k,rfl,e,m⟩ := s
    exact (t j).mp ⟨j,k,rfl,e,m⟩
  rintro rfl
  exact (t ⟨_,(A).act_strictMono u i.prop⟩).mpr rfl

theorem Names.recover (h : Names b d c) (u v : Ar)
    (l : ∀ p q, Probe u b (Edges b c) p q ↔ Probe v b (Edges b c) p q)
    (r : ∀ i : Set.Iio b, (A).act u i.val = (A).act v i.val) :
    EqualBelow d u v := by
  intro x m
  obtain ⟨i,rfl⟩ := h.hit m
  letI : Nonempty (Set.Iio b) := ⟨i⟩
  have a : ∀ p q, Link ((A).act u b) (u.val.val c) p q ↔ Link ((A).act v b) (v.val.val c) p q :=
    fun p q => (probe_link u b c p q).symm.trans ((l p q).trans (probe_link v b c p q))
  have e := (h.move u).decode (h.move v) a _ ((A).act_strictMono u i.prop)
    ((r i).trans_lt ((A).act_strictMono v i.prop))
  have z (t : Ar) : t.val.val (read c (ground b i)) =
      read (t.val.val c) (levels o ((A).act t i.val)) := by
    rw [show levels o ((A).act t i.val) = t.val.val (ground b i) from point_index t.val i.val]
    exact (Horizon.Logical.value t.val.prop.1 _ _).symm
  rw [z,z,←r i]
  exact e

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.probe_single
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Names.recover
