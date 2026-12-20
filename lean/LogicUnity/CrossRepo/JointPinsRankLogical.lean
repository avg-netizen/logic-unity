import LogicUnity.CrossRepo.JointPinsRankGlobal

/-!
# Genuine first-order elementarity at countably exhausted heights

The action on the levels is elementary in the language of order and
native image facts. No predicates for the embedding are added to the
language.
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

theorem Strong.truth_fixed (h : Strong a.val) (w : Exhaustible o) (φ : Fm)
    (v : ℕ → U) :
    Sat φ ((j) ∘ Subtype.val ∘ v) ↔ Sat φ (Subtype.val ∘ v) := by
  let z := under a d ∘ v
  have t := h.truth w φ d z
  have m : (h.pres d).AE {s | ∀ i ∈ List.range (bd φ), s (z i) = v i} :=
    (h.pres d).ae_list (List.range (bd φ)) (fun i => {s | s (z i) = v i})
      fun i _ => h.constants (v i)
  have k (s : V → U) (p : ∀ i ∈ List.range (bd φ), s (z i) = v i) :
      Sat φ (atSample (a:=a) z s) ↔ Sat φ (Subtype.val ∘ v) :=
    sat_congr φ fun i l => congrArg Subtype.val (p i (List.mem_range.mpr l))
  constructor
  · intro e
    obtain ⟨s,x,y⟩ := (m.inter (t.mp e)).nonempty
    exact (k s x).mp y
  exact fun e => t.mpr (m.mono fun s p => (k s p).mpr e)

theorem Strong.elementaryFacts (h : Strong a.val) (w : Exhaustible o) : FactLogic.Elementary (j) := by
  intro φ v
  haveI : Nonempty (O) := ⟨κ⟩
  obtain ⟨b,m⟩ := (Set.finite_range fun i : Fin (bd φ) => v i).bddAbove
  let d : O := ⟨succ b.val,ho.succ_lt b.prop⟩
  have l : b < d := lt_succ b.val
  letI : Nonempty (Set.Iio d) := ⟨b,l⟩
  letI : Nonempty (Set.Iio (j d)) := ⟨b,l.trans_le (Horizon.index_strict a).le_apply⟩
  let y := fun i => if r : i < bd φ then
    (⟨v i,(m (Set.mem_range_self (f:=fun k : Fin (bd φ) => v k) ⟨i,r⟩)).trans_lt l⟩ : Set.Iio d)
    else ⟨b,l⟩
  have e (i) (u : i < bd φ) : (y i).val = v i := by simp [y,u]
  exact (sat_congr φ (fun i u => congrArg (j) (e i u).symm)).trans
    ((h.truth_fixed w φ y).trans (sat_congr φ e))

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.truth_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.elementaryFacts
