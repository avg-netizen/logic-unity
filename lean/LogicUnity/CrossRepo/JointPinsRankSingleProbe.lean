import LogicUnity.CrossRepo.JointPinsRankPairTransfer

/-!
# Coding binary events as unary events

A unary event uses one arbitrary subset of the indicated cut and one
literal target label. All possible labels are read from the event for
the full subset.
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

def UnaryProbe (u : Ar) (b : O) (S : Set (Set.Iio b)) (p : O) :=
  Probe u b (fun x _ => x ∈ S) p p

theorem single_univ (u : Ar) (b p : O) :
    UnaryProbe u b Set.univ p ↔ p < (A).act u b := by
  refine ⟨?_,fun m => ?_⟩
  · rintro ⟨i,k,rfl,_⟩
    exact i.prop
  exact ⟨⟨_,m⟩,⟨_,m⟩,rfl,rfl,(Strong.initial (a:=u.val) u.prop b).large_univ⟩

theorem single_action (h : ∀ S p, UnaryProbe u b S p ↔ UnaryProbe v b S p) :
    (A).act u b = (A).act v b := by
  have t (p : O) := (single_univ u b p).symm.trans ((h _ _).trans (single_univ v b p))
  exact le_antisymm (not_lt.mp (fun r => (lt_irrefl _) ((t _).mp r)))
    (not_lt.mp (fun r => (lt_irrefl _) ((t _).mpr r)))

namespace PairOrder
abbrev Bijection (b : O) :=
  (@Precedes (Set.Iio b) _) ≃r (fun i j : Set.Iio b => i < j)

def code (e : Bijection b) (R : Set.Iio b → Set.Iio b → Prop) : Set (Set.Iio b) :=
  {i | R (e.symm i).1 (e.symm i).2}

def Reads (u : Ar) (e : Bijection b) (d : O) :=
  ∃ f : Set.Iio d × Set.Iio d → Set.Iio d, Ordered f ∧
    ∀ (R : Set.Iio b → Set.Iio b → Prop) p q, Probe u b R p q ↔
      ∃ i k : Set.Iio d, i.val = p ∧ k.val = q ∧ UnaryProbe u b (code e R) (f (i,k)).val

theorem read_single (u : Ar) [Nonempty (Set.Iio b)] (e : Bijection b) :
    Reads u e ((A).act u b) := by
  obtain ⟨r⟩ : Nonempty (Set.Iio b) := inferInstance
  letI : Nonempty (Set.Iio (Horizon.index u.val b)) := ⟨⟨_,(A).act_strictMono u r.prop⟩⟩
  let E := Strong.pres (a:=u.val) u.prop b
  obtain ⟨f,t,h⟩ := promote E e
  refine ⟨f,t,?_⟩
  intro R p q
  have l (i k : Set.Iio ((A).act u b)) :
      Probe u b R i.val k.val ↔ UnaryProbe u b (code e R) (f (i,k)).val := by
    unfold UnaryProbe
    rw [probe_at,probe_at]
    change E.AE {s | R (s i) (s k)} ↔ E.AE {s | E.val (f (i,k)) s ∈ code e R}
    have a (s) (m : E.val (f (i,k)) s = e (sample (E.val · s) (i,k))) :
        R (s i) (s k) ↔ E.val (f (i,k)) s ∈ code e R := by
      change _ ↔ R (e.symm _).1 (e.symm _).2
      rw [m,e.symm_apply_apply]
      rfl
    exact ⟨fun m => (m.inter (h _)).mono (fun s y => (a s y.2).mp y.1),
      fun m => (m.inter (h _)).mono (fun s y => (a s y.2).mpr y.1)⟩
  constructor
  · rintro ⟨i,k,rfl,rfl,m⟩
    exact ⟨i,k,rfl,rfl,(l i k).mp ⟨i,k,rfl,rfl,m⟩⟩
  rintro ⟨i,k,rfl,rfl,m⟩
  exact (l i k).mpr m

end PairOrder

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.single_univ
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.single_action
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.PairOrder.read_single
