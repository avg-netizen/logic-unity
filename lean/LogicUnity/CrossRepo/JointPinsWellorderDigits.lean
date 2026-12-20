import LogicUnity.CrossRepo.JointPinsWellorderTermLeast

/-!
# Peeling off a common leading term

On a descending sequence below an ordinal power, the leading
exponents and coefficients can be minimized successively. With
both minimized the strict descent must pass to the remainders.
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
variable {p q : Set.Iio o} {α β γ : Ordinal.{u+1}}
namespace Terms

variable {x y v : Term o} {P : Term o → Prop}
variable {f : Ordinal.{u+1} → Ordinal.{u+1}}

noncomputable def head (α t : Ordinal.{u+1}) := t / α ^ Ordinal.log α t
noncomputable def rest (α t : Ordinal.{u+1}) := t % α ^ Ordinal.log α t

theorem rest_lt {a b : Ordinal.{u+1}} (l : a < b)
    (e : Ordinal.log α a = Ordinal.log α b) (t : head α a = head α b) :
    rest α a < rest α b := by
  have d (w : Ordinal.{u+1}) : α ^ Ordinal.log α w * head α w + rest α w = w :=
    Ordinal.div_add_mod _ _
  have u := (d a).trans_lt (l.trans_eq (d b).symm)
  rw [e,t] at u
  exact lt_of_not_ge fun m => u.not_ge (by gcongr)

def Failing (β : Ordinal.{u+1}) (x : Term o) := Starts z x ∧ Below z x β

def Smallest (α β : Ordinal.{u+1}) :=
  Least z (Least z (Failing z (α ^ β)) (Ordinal.log α)) (head α)

theorem Smallest.remainder (h : Smallest z α β x) (l : Lt z y x)
    (b : Failing z (α ^ β) y) :
    Smallest z α β y ∧ Lt z (y.map (rest α)) (x.map (rest α)) := by
  have e := Least.same z h.1 b ((l.pair z).mono z
    (fun _ _ v => Ordinal.log_mono_right α v.le))
  have u := Least.inherit z h.1 b e
  have m := pair_and z (l.pair z) (e.pair z)
  have w : Pair z y.arg x.arg (fun a c => head α (y.val a) ≤ head α (x.val c)) := by
    refine m.mono z ?_
    rintro a c ⟨k,s⟩
    change Ordinal.log α (y.val a) = Ordinal.log α (x.val c) at s
    unfold head
    rw [s]
    exact Ordinal.div_le_left k.le _
  have t := Least.same z h u w
  exact ⟨Least.inherit z h u t,(pair_and z m (t.pair z)).mono z
    (fun _ _ r => rest_lt r.1.1 r.1.2 r.2)⟩

theorem Smallest.failing (h : Smallest z α β x) :
    Failing z (α ^ β) (x.map (rest α)) := by
  obtain ⟨a,b⟩ := h.1.1
  have m := a.positive z
  constructor
  · obtain ⟨g,rfl,t⟩ := a
    have s (n : ℕ) : Smallest z α β (g n) := by
      induction n with
      | zero => exact h
      | succ n ih => exact (ih.remainder z (t n)
          ⟨Starts.tail z t _,Starts.down z t b _⟩).1
    exact ⟨fun n => (g n).map (rest α),rfl,fun n => ((s n).remainder z (t n)
      ⟨Starts.tail z t _,Starts.down z t b _⟩).2⟩
  exact (Seed.both z b m).mono z
    (fun _ l => (Ordinal.mod_opow_log_lt_self α l.2).trans l.1)


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.rest_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Smallest.remainder
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Smallest.failing
