import LogicUnity.CrossRepo.JointPinsRankChooseWitness

/-!
# The unbounded existential quantifier

A target witness is accommodated by raising the presentation cut.
In the reverse direction a common bound and a supported choice
supply a target coordinate.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}


open Horizon
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}
local notation "κ" => firstMove a

open GenLos SubtleOmega
local notation "Ft" => SubtleOmega.Fact
variable {d b : Set.Iio o}


variable [Nonempty (Set.Iio d)] [Nonempty (Set.Iio (Horizon.index a d))]
local notation "U" => Set.Iio d
local notation "V" => Set.Iio (Horizon.index a d)

local notation "j" => Horizon.index a
local notation "U'" => Set.Iio b
local notation "V'" => Set.Iio (Horizon.index a b)
variable [Nonempty (Set.Iio b)] [Nonempty (Set.Iio (Horizon.index a b))]

open FactLogic (Fm Sat bd sat_congr)
local notation "O" => Set.Iio o

local notation "prepend" => FactLogic.push

variable {h : Strong a.val} {φ : Fm}

theorem Truth.exists_down (u : Truth h φ) (v : ℕ → V)
    (t : Sat (.ex φ) (Subtype.val ∘ v)) :
    (h.initial d).Large {s | Sat (.ex φ) (atSample (a:=a) v s)} := by
  obtain ⟨y,r⟩ := t
  let c := max d y
  let b : O := ⟨succ c.val,ho.succ_lt c.prop⟩
  have f : c < b := lt_succ c.val
  have l : d < b := (le_max_left d y).trans_lt f
  have m : y < j b := ((le_max_right d y).trans_lt f).trans_le
    (Horizon.index_strict a).le_apply
  let p : Set.Iio (j b) := ⟨y,m⟩
  letI : Nonempty (Set.Iio b) := ⟨d,l⟩
  letI : Nonempty (Set.Iio (j b)) := ⟨p⟩
  let z := widen (a:=a) l.le ∘ v
  have e : Sat φ (Subtype.val ∘ prepend p z) := by
    rw [val_push]
    exact r
  have k := (u b (prepend p z)).mp e
  refine h.lower_event l.le v (Sat (.ex φ)) (k.mono ?_) (h.sat_supported _ _)
  intro s w
  change Sat φ (atSample (a:=a) (prepend p z) s) at w
  rw [atSample_push] at w
  exact ⟨(s p).val,w⟩

theorem Truth.ex (u : Truth h φ) (w : Exhaustible o) : Truth h (.ex φ) := by
  intro d _ _ v
  refine ⟨u.exists_down v,fun t => ?_⟩
  obtain ⟨b,l,p,m⟩ := h.locate_witness w φ v t
  letI : Nonempty (Set.Iio b) := by
    obtain ⟨x⟩ := ‹Nonempty (Set.Iio d)›
    exact ⟨x.val,x.prop.trans_le l⟩
  letI : Nonempty (Set.Iio (j b)) := ⟨p⟩
  have q := (u b (prepend p (widen (a:=a) l ∘ v))).mpr m
  rw [val_push] at q
  exact ⟨p.val,q⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Truth.exists_down
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Truth.ex
