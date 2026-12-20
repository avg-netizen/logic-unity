import LogicUnity.CrossRepo.JointPinsWellorderLosing

/-!
# Descending sampled ranks at one seed per level

Failure of exact comparison gives an infinite sequence of unary
ranks. A step compares only two seeds and the second seed is at
most the shifted first image of its predecessor.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
local notation "act" => Bounds.actions A z
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {i : ℕ}
local notation "Ref" => Bounds.Problem.Refutation
local notation "Win" => Bounds.Problem.Wins

def Descends {β : Type*} [LT β] (r : ℕ → O → β) (x : ℕ → O) :=
  ∀ n, Pair z (x n) (x (n+1)) (fun a b => r (n+1) b < r n a)

structure Trace (R : Bounds.Problem) (x : ℕ → O) (v : ℕ → ℕ) : Prop where
  solves : R.Solves (Bounds.tail act) x
  loses : ∀ n, Loses z R x (v n)
  down : Descends z (R.rank act ∘ v) (x ∘ v)
  growth : ∀ n, x (v (n+1)) ≤ (U) 1 (x (v n))

theorem trace_at (m : R.Solves (Bounds.tail act) x) (h : Loses z R x i) :
    ∃ v : ℕ → ℕ, v 0 = i ∧ Trace z R x v := by
  let T := {q // Loses z R x q}
  have u (e : T) : ∃ t : T, Drops z R x e.val t.val ∧ x t.val ≤ (U) 1 (x e.val) := by
    obtain ⟨q,l,r,b⟩ := step z m e.prop
    exact ⟨⟨q,l⟩,r,b⟩
  choose onward law using u
  let g := fun n => Nat.rec (motive:=fun _ => T) ⟨i,h⟩ (fun _ t => onward t) n
  exact ⟨fun n => (g n).val,rfl,m,fun n => (g n).prop,
    fun n => (law (g n)).1,fun n => (law (g n)).2⟩

theorem no_trace (s : Solvable act) {v : ℕ → ℕ} (h : Trace z R x v) : False := by
  let t := feasible z h.solves
  exact ((loses_iff z t).mp (h.loses 0)).not_ge (s.image_le t h.solves (v 0))

theorem Failure.trace {a : O} (h : Failure z R i a) :
    ∃ x, ∃ v : ℕ → ℕ, v 0 = i ∧ Trace z R x v := by
  obtain ⟨x,m,w⟩ := h.1
  have l : a < Bounds.Problem.least (feasible z m) i :=
    lt_of_not_ge fun t => h.2 ((Bounds.Problem.atMost_iff (feasible z m) i a).mpr t)
  exact ⟨x,trace_at z m ((loses_iff z (feasible z m)).mpr
    (w.trans_lt ((Horizon.index_strict z.val) l)))⟩

def NoTrace := ∀ R x v, ¬Trace z R x v

theorem noTrace_iff : NoTrace z ↔ Solvable act := by
  refine ⟨?_,fun t _ _ _ h => no_trace z t h⟩
  intro h
  apply Reflects.solvable
  intro R r a m
  by_contra u
  obtain ⟨x,v,_,w⟩ := Failure.trace z (show Failure z R r a from ⟨m,u⟩)
  exact h _ _ _ w


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.trace_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.trace
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.noTrace_iff
