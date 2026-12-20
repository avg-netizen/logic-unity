import LogicUnity.CrossRepo.JointPinsRankLocalEvents

/-!
# A bound for existential witnesses on a large event

If the order of levels is exhausted by a sequence, a countable
family of large failures would give one sample with a witness above
every bound in the sequence.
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

def HasBelow (φ : Fm) (b : O) (x : ℕ → O) :=
  ∃ y : Set.Iio b, Sat φ (prepend y.val x)

theorem Strong.below_supported (h : Strong a.val) (φ : Fm) (c : O) (v : ℕ → V) :
    (h.pres d).Supp (arv (h.pres d) v (bd φ))
      {s | HasBelow φ c (atSample (a:=a) v s)} := by
  rintro s t q ⟨x,u⟩
  exact ⟨x,(h.push_supported φ v q x.val).mp u⟩

theorem Strong.bound_witness (h : Strong a.val) (e : Exhaustible o) (φ : Fm) (v : ℕ → V)
    (m : (h.initial d).Large {s | Sat (.ex φ) (atSample (a:=a) v s)}) :
    ∃ b : O, d ≤ b ∧ (h.initial d).Large {s | HasBelow φ b (atSample (a:=a) v s)} := by
  obtain ⟨w,r⟩ := e
  let T := fun n => {s | HasBelow φ (max d (w n)) (atSample (a:=a) v s)}
  by_contra no
  have l (n) : (h.initial d).Large (T n)ᶜ :=
    ((h.pres d).supp_dich (h.below_supported φ (max d (w n)) v)).resolve_left
      (fun z => no ⟨_,le_max_left _ _,z⟩)
  obtain ⟨s,z⟩ := (h.pres d).fusion _ (fun n => m.inter (l n))
  have q : ∃ y, Sat φ (prepend y (atSample (a:=a) v s)) := (z 0).1
  obtain ⟨y,t⟩ := q
  obtain ⟨n,u⟩ := r y
  exact (z n).2 ⟨⟨y,u.trans_le (le_max_right _ _)⟩,t⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.below_supported
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.bound_witness
