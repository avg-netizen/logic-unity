import LogicUnity.CrossRepo.JointPinsRankEnumeration

/-!
# Recovering the enumerated values from membership

The two name lists may have different lengths and repeat values.
The same labelled membership relation suffices at any common label,
by extensionality and induction on the first enumerated rank.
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

def Link (b : O) (c : Space o) (p q : O) :=
  p < b ∧ q < b ∧ objMem (read c (levels o p)) (read c (levels o q))

theorem Names.predecessor (h : Names b d c) {q : O} (t : q < b)
    (m : objMem x (read c (levels o q))) :
    ∃ i : O, i < b ∧ read c (levels o i) = x := by
  obtain ⟨i,w⟩ := h.hit (x:=x) (rank_lt.mpr ((rank_lt_of_mem m).trans
    (rank_lt.mp (h.bound ⟨q,t⟩))))
  exact ⟨i.val,i.prop,w⟩

theorem Names.decode {a e : O} {g : Space o} (h : Names b d c) (k : Names a e g)
    (l : ∀ p q, Link b c p q ↔ Link a g p q) (q : O) (t : q < b) (s : q < a) :
    read c (levels o q) = read g (levels o q) := by
  apply obj_ext
  intro x
  constructor
  · intro m
    obtain ⟨i,r,rfl⟩ := h.predecessor t m
    obtain ⟨w,_,y⟩ := (l i q).mp ⟨r,t,m⟩
    rw [Names.decode h k l i r w]
    exact y
  intro m
  obtain ⟨i,r,rfl⟩ := k.predecessor s m
  obtain ⟨w,_,y⟩ := (l i q).mpr ⟨r,s,m⟩
  rw [←Names.decode h k l i w r]
  exact y
termination_by (read c (levels o q)).val.rank
decreasing_by
  · exact rank_lt_of_mem m
  exact rank_lt_of_mem y

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Names.predecessor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Names.decode
