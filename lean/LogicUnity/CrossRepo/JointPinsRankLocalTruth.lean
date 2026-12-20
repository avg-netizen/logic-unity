import LogicUnity.CrossRepo.JointPinsRankCompareCuts

/-!
# Unbounded truth tested through bounded samples

Both sides of Truth range over the whole order of levels. Only the
free assignment is taken from the indicated cut.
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

def Exhaustible (o : Ordinal.{u}) := ∃ w : ℕ → Set.Iio o, ∀ x, ∃ n, x < w n

def atSample (v : ℕ → V) (s : V → U) : ℕ → O := Subtype.val ∘ s ∘ v

def Truth (h : Strong a.val) (φ : Fm) :=
  ∀ (d : O) [Nonempty (Set.Iio d)] [Nonempty (Set.Iio (j d))]
    (v : ℕ → Set.Iio (j d)), Sat φ (Subtype.val ∘ v) ↔
      (h.initial d).Large {s | Sat φ (atSample (a:=a) v s)}

theorem Strong.finite_vars (h : Strong a.val) (v : ℕ → V) (n : ℕ) {s t : V → U}
    (q : (h.pres d).Agr (arv (h.pres d) v n) s t) :
    ∀ i < n, atSample (a:=a) v s i = atSample (a:=a) v t i :=
  fun i l => congrArg Subtype.val (vals_supp (h.pres d) v n q i l)

theorem Strong.sat_supported (h : Strong a.val) (φ : Fm) (v : ℕ → V) :
    (h.pres d).Supp (arv (h.pres d) v (bd φ)) {s | Sat φ (atSample (a:=a) v s)} :=
  fun _ _ q e => (sat_congr φ (h.finite_vars v _ q)).mp e

theorem Strong.push_supported (h : Strong a.val) (φ : Fm) (v : ℕ → V)
    {s t : V → U} (q : (h.pres d).Agr (arv (h.pres d) v (bd φ)) s t) (x : O) :
    Sat φ (prepend x (atSample (a:=a) v s)) ↔ Sat φ (prepend x (atSample (a:=a) v t)) := by
  refine sat_congr φ ?_
  rintro (_|i) l
  · rfl
  exact h.finite_vars v _ q i (Nat.lt_of_succ_lt l)

omit [Nonempty (Set.Iio d)] [Nonempty (Set.Iio (Horizon.index a d))] in
theorem atSample_push (v : ℕ → V) (p : V) (s : V → U) :
    atSample (a:=a) (prepend p v) s = prepend (s p).val (atSample (a:=a) v s) := by
  funext i
  cases i <;> rfl

theorem val_push {b : Set.Iio o} (v : ℕ → Set.Iio b) (p : Set.Iio b) :
    Subtype.val ∘ (prepend p v) = prepend p.val (Subtype.val ∘ v) := by
  funext i
  cases i <;> rfl

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.finite_vars
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.sat_supported
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.push_supported
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.atSample_push
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.val_push
