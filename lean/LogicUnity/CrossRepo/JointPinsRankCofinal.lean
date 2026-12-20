import LogicUnity.CrossRepo.JointPinsRankOnto
import LogicUnity.CrossRepo.JointPinsRankLocalTruth

/-!
# The critical sequence is cofinal at every limit height

A lower supremum would give a fixed domain with a universal coloring.
Its induced self-injection would have to hit the first moved level,
contradicting strict monotonicity.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon SubtleOmega
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}
local notation "j" => Horizon.index a
local notation "κ" => firstMove a
local notation "O" => Set.Iio o
variable {b : Set.Iio o}

theorem Peak.fixed_dom (p : Peak a b) (h : Strong a.val) :
    a.val (h.initial b).dom = (h.initial b).dom := by
  apply obj_ext
  intro x
  rw [(h.initial b).target,(h.initial b).source]
  change (∃ i : Set.Iio (j b), ground (j b) i = x) ↔ ∃ i : Set.Iio b, ground b i = x
  rw [p.fixed h]

theorem Peak.impossible (p : Peak a b) (h : Strong a.val) : False := by
  let i : Set.Iio b := ⟨κ,p.above 0⟩
  letI : Nonempty (Set.Iio b) := ⟨i⟩
  have e (x : Set.Iio b) : a.val ((h.initial b).src x) = (h.initial b).src (p.motion x) :=
    (point_index a x.val).symm
  obtain ⟨x,t⟩ := (h.initial b).surjective h (p.fixed_dom h) p.motion e (p.color h) i
  exact misses_first a x.val (congrArg Subtype.val t)

theorem Strong.cofinal (h : Strong a.val) (x : O) : ∃ n, x < criticalSeq a n := by
  by_contra! m
  obtain ⟨b,p⟩ := peak_of_bound m
  exact p.impossible h

theorem Strong.exhaustible (h : Strong a.val) : Exhaustible o := ⟨criticalSeq a,h.cofinal⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Peak.fixed_dom
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Peak.impossible
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.cofinal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.exhaustible
