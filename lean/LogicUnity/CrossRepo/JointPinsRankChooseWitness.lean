import LogicUnity.CrossRepo.JointPinsRankBoundWitness

/-!
# Realizing a bounded witness with one target coordinate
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

theorem Strong.choose_witness (h : Strong a.val) (φ : Fm) (v : ℕ → V)
    (m : (h.initial d).Large {s | HasBelow φ d (atSample (a:=a) v s)}) :
    ∃ p : V, (h.initial d).Large {s | Sat φ (atSample (a:=a) (prepend p v) s)} := by
  classical
  let Q := fun s (x : U) => Sat φ (prepend x.val (atSample (a:=a) v s))
  let g := fun s => Classical.epsilon (Q s)
  let N := arv (h.pres d) v (bd φ)
  have r (s t) (l : (h.pres d).Agr N s t) : g s = g t := by
    have z : Q s = Q t := funext fun x => propext (h.push_supported φ v l x.val)
    dsimp only [g]
    rw [z]
  let p := (h.pres d).ofFn N g
  have k : (h.initial d).Large {s | s p = g s} := (h.pres d).val_ofFn r
  refine ⟨p,(k.inter m).mono ?_⟩
  rintro s ⟨(e : s p = g s),z⟩
  change Sat φ (atSample (a:=a) (prepend p v) s)
  rw [atSample_push,e]
  exact Classical.epsilon_spec (p:=Q s) z

theorem Strong.locate_witness (h : Strong a.val) (w : Exhaustible o) (φ : Fm) (v : ℕ → V)
    (m : (h.initial d).Large {s | Sat (.ex φ) (atSample (a:=a) v s)}) :
    ∃ (b : O) (l : d ≤ b) (p : Set.Iio (j b)),
      (h.initial b).Large {s | Sat φ (atSample (a:=a) (prepend p (widen (a:=a) l ∘ v)) s)} := by
  obtain ⟨b,l,k⟩ := h.bound_witness w φ v m
  letI : Nonempty (Set.Iio b) := by
    obtain ⟨i⟩ := ‹Nonempty (Set.Iio d)›
    exact ⟨i.val,i.prop.trans_le l⟩
  let f := widen (a:=a) l ∘ v
  letI : Nonempty (Set.Iio (j b)) := ⟨f 0⟩
  have q := h.raise_event l v (HasBelow φ b) k (h.below_supported φ b f)
  exact ⟨b,l,h.choose_witness φ f q⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.choose_witness
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.locate_witness
