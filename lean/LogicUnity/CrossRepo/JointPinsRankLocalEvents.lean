import LogicUnity.CrossRepo.JointPinsRankLocalTruth

/-!
# The cut for an assignment may be changed in either direction

A supported event about the sampled assignment has the same sign
in every sufficiently high presentation.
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

omit [Nonempty (Set.Iio (Horizon.index a d))] in
theorem Strong.raise_event (h : Strong a.val) (l : d ≤ b) (v : ℕ → V)
    (P : (ℕ → O) → Prop)
    (m : (h.initial d).Large {s | P (atSample (a:=a) v s)})
    {N : Finset (V')}
    (r : (h.pres b).Supp N {t | P (atSample (a:=a) (widen (a:=a) l ∘ v) t)}) :
    (h.initial b).Large {t | P (atSample (a:=a) (widen (a:=a) l ∘ v) t)} := by
  apply (h.pres b).ae_of_not r
  intro k
  obtain ⟨s,w,t,u,e⟩ := h.compatible l _ (Set.countable_range v) m k
  have a' : atSample (a:=a) v s = atSample (a:=a) (widen (a:=a) l ∘ v) t :=
    funext fun i => e _ ⟨i,rfl⟩
  exact u ((congrArg P a').mp w)

theorem Strong.lower_event (h : Strong a.val) (l : d ≤ b) (v : ℕ → V)
    (P : (ℕ → O) → Prop)
    (m : (h.initial b).Large {t | P (atSample (a:=a) (widen (a:=a) l ∘ v) t)})
    {N : Finset (V)} (r : (h.pres d).Supp N {s | P (atSample (a:=a) v s)}) :
    (h.initial d).Large {s | P (atSample (a:=a) v s)} := by
  apply (h.pres d).ae_of_not r
  intro k
  obtain ⟨s,w,t,u,e⟩ := h.compatible l _ (Set.countable_range v) k m
  have a' : atSample (a:=a) v s = atSample (a:=a) (widen (a:=a) l ∘ v) t :=
    funext fun i => e _ ⟨i,rfl⟩
  exact w ((congrArg P a').mpr u)

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.raise_event
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.lower_event
