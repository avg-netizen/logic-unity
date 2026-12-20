import LogicUnity.CrossRepo.JointPinsRankUnaryImage

/-!
# Recovering membership in images of arbitrary subsets

Given the decoded image list, one single-coordinate event detects
membership of any listed value in the image of an object.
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

def selected (b : O) (c x : Space o) : Set (Set.Iio b) :=
  {i | objMem (read c (ground b i)) x}

theorem Form.read_member (c i x : I) :
    Form (o:=o) (J:=J) (fun v _ => objMem (read (v c) (v i)) (v x)) := by
  have t : Form (o:=o) (J:=J)
      (fun v _ => ∃ y, read (v c) (v i) = y ∧ objMem y (v x)) := by
    apply Form.exObj
    exact Form.conj (Form.value _ _ _) (Form.member _ _)
  exact t.congr fun _ _ => by simp

theorem unary_members (u : Ar) [Nonempty (Set.Iio b)] (c x : Space o)
    (p : O) (h : p < (A).act u b) :
    UnaryProbe u b (selected b c x) p ↔
      objMem (read (u.val.val c) (levels o p)) (u.val.val x) := by
  let i : Set.Iio ((A).act u b) := ⟨p,h⟩
  letI : Nonempty (Set.Iio (Horizon.index u.val b)) := ⟨i⟩
  let t : Frame o (Set.Iio ((A).act u b)) :=
    ⟨Fin 3,inferInstance,![.inl c,.inr i,.inl x],fun v _ =>
      objMem (read (v 0) (v 1)) (v 2), Form.read_member _ _ _⟩
  exact (probe_at u b (fun a _ => a ∈ selected b c x) i i).trans
    ((Strong.initial (a:=u.val) u.prop b).criterion u.prop t).symm

theorem Names.cover_image (t : Names b d c) (u : Ar) (m : x.val.rank ≤ d.val)
    {y : Space o} (l : objMem y (u.val.val x)) :
    ∃ p : O, p < (A).act u b ∧ read (u.val.val c) (levels o p) = y := by
  have s : objSub x (levels o d) := (sub_iff ..).mpr (subset_vonNeumann.mpr m)
  have a : objSub (u.val.val x) (u.val.val (levels o d)) :=
    (Strong.form u.prop (Form.sub (0 : Fin 2) 1) ![x,levels o d]).mp s
  have k := a y l
  rw [←show levels o ((A).act u d) = u.val.val (levels o d) from point_index u.val d] at k
  obtain ⟨p,h⟩ := (t.move u).hit k
  exact ⟨_,p.prop,h⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.read_member
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.unary_members
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Names.cover_image
