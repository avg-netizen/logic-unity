import LogicUnity.CrossRepo.JointPinsWellorderConstant

/-!
# Exponentiation with a variable exponent

The upper bound may now be an arbitrary term in the well-founded
part. Minimize over the terms below this term.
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

def Under (x y : Term o) := Starts z y ∧ Lt z y x

theorem Good.pow (h : Good z x) (s : Safe z α) (v : 1 < α) :
    Good z (x.map (α ^ ·)) := by
  intro t
  let B := Under z (x.map (α ^ ·))
  have m : ∃ y, B y := by
    obtain ⟨y,u,w⟩ := t.prior z
    exact ⟨y,w,u⟩
  have l (y : Term o) (u : B y) : Good z (y.map (Ordinal.log α)) := by
    refine h.of_lt z ?_
    exact ((u.2.pair z).first z (u.1.positive z)).mono z
      (fun _ _ r => (Ordinal.lt_opow_iff_log_lt v r.1).mp r.2)
  let M := Least z (Least z B (Ordinal.log α)) (head α)
  obtain ⟨y,k⟩ : ∃ y, M y :=
    s.choose z (Good.minimal z m l) (f:=head α)
      (fun _ _ => SeedAll z _ _ (fun _ => Ordinal.div_opow_log_lt _ v))
  have step {a b : Term o} (u : M a) (w : Lt z b a) (r : B b) :
      M b ∧ Lt z (b.map (rest α)) (a.map (rest α)) := by
    have e := Least.same z u.1 r ((w.pair z).mono z
      (fun _ _ p => Ordinal.log_mono_right α p.le))
    have f := Least.inherit z u.1 r e
    have q := pair_and z (w.pair z) (e.pair z)
    have p : Pair z b.arg a.arg (fun i t => head α (b.val i) ≤ head α (a.val t)) := by
      refine q.mono z ?_
      rintro i t ⟨d,h⟩
      change Ordinal.log α (b.val i) = Ordinal.log α (a.val t) at h
      unfold head
      rw [h]
      exact Ordinal.div_le_left d.le _
    have g := Least.same z u f p
    exact ⟨Least.inherit z u f g,(pair_and z q (g.pair z)).mono z
      (fun _ _ h => rest_lt h.1.1 h.1.2 h.2)⟩
  have e : B (y.map (rest α)) := by
    obtain ⟨a,b⟩ := k.1.1
    constructor
    · obtain ⟨g,rfl,d⟩ := a
      have j' (n : ℕ) : B (g n) := by
        induction n with
        | zero => exact ⟨Starts.tail z d 0,b⟩
        | succ n ih => exact ⟨Starts.tail z d _,(d n).trans z ih.2⟩
      have i (n : ℕ) : M (g n) := by
        induction n with
        | zero => exact k
        | succ n ih => exact (step ih (d n) (j' _)).1
      exact ⟨fun n => (g n).map (rest α),rfl,fun n => (step (i n) (d n) (j' _)).2⟩
    exact ((b.pair z).first z (a.positive z)).mono z (fun _ _ h =>
      (Ordinal.mod_opow_log_lt_self α h.1).trans h.2)
  apply k.1.2 _ e
  change Lt z (y.map (Ordinal.log α ∘ rest α)) (y.map (Ordinal.log α))
  refine Lt.same_seed z ?_
  exact (e.1.positive z).mono z (fun _ w =>
    (Ordinal.lt_opow_iff_log_lt v w).mp (Ordinal.mod_lt _ (Ordinal.opow_pos _ v.pos).ne'))

theorem Good.exponential (h : Good z x) : Good z (x.map (ω ^ ·)) :=
  h.pow z (Safe.omega z) Ordinal.one_lt_omega0


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Good.pow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Good.exponential
