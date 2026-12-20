import LogicUnity.CrossRepo.JointPinsWellorderInterleave

/-!
# One-coordinate ordinal terms and accessible bounds

Evaluate an ordinal-valued function at one seed. The comparison
of two such terms is the large two-coordinate event. A safe bound
is one that admits no starting term for a descending sequence.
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

structure Term (o : Ordinal.{u}) where
  arg : Set.Iio o
  val : Set.Iio o → Ordinal.{u+1}

def Term.map (f : Ordinal.{u+1} → Ordinal.{u+1}) (x : Term o) : Term o :=
  ⟨x.arg,f ∘ x.val⟩

def Related (Q : Ordinal.{u+1} → Ordinal.{u+1} → Prop) (x y : Term o) :=
  Pair z x.arg y.arg (fun a b => Q (x.val a) (y.val b))

def Lt (x y : Term o) := Related z (· < ·) x y

def Below (x : Term o) (α : Ordinal.{u+1}) := Seed z x.arg (fun a => x.val a < α)

def Starts (x : Term o) :=
  ∃ f : ℕ → Term o, f 0 = x ∧ ∀ n, Lt z (f (n+1)) (f n)

def Safe (α : Ordinal.{u+1}) := ∀ x, Starts z x → ¬Below z x α

variable {x y v : Term o}

theorem Lt.pair (h : Lt z x y) : Pair z x.arg y.arg (fun a b => x.val a < y.val b) := h

theorem Lt.trans (h : Lt z x y) (u : Lt z y v) : Lt z x v :=
  Pair.compose z (h.pair z) (u.pair z) (fun _ _ _ a b => lt_trans a b)

theorem Lt.below (h : Lt z x y) (u : Below z y α) : Below z x α :=
  Seed.push z u (Pair.reverse z (h.pair z)) (fun _ _ b l => lt_trans l b)

theorem Starts.positive (h : Starts z x) : Seed z x.arg (fun a => x.val a ≠ 0) := by
  obtain ⟨f,rfl,m⟩ := h
  exact Pair.left z (Pair.reverse z ((m 0).pair z)) (fun _ _ l => ne_of_gt (zero_le.trans_lt l))

theorem Starts.tail {f : ℕ → Term o} (m : ∀ n, Lt z (f (n+1)) (f n)) (n : ℕ) :
    Starts z (f n) :=
  ⟨fun k => f (n+k),rfl,fun k => m (n+k)⟩

theorem Starts.down {f : ℕ → Term o} (m : ∀ n, Lt z (f (n+1)) (f n))
    (h : Below z (f 0) α) (n : ℕ) : Below z (f n) α := by
  induction n with
  | zero => exact h
  | succ n ih => exact (m n).below z ih

theorem Safe.mono (h : Safe z β) (l : α ≤ β) : Safe z α :=
  fun _ t v => h _ t (Seed.mono z v (fun _ k => k.trans_le l))

theorem Safe.base : Safe z (typeLT O) := by
  rintro _ ⟨f,rfl,t⟩ v
  have m : Descends z (Term.val ∘ f) (Term.arg ∘ f) :=
    fun n => Pair.reverse z (t n)
  obtain ⟨δ,N,h⟩ := m.plateau z
  obtain ⟨_,w,u⟩ := (Seed.both z v (h.above _ (h.large z m) 0)).witness z
  exact w.not_ge u.le

theorem Descending {r : ℕ → O → Ordinal.{u+1}} {p : ℕ → O}
    (h : Descends z r p) (n : ℕ) : Starts z ⟨p n,r n⟩ :=
  Starts.tail z (f:= fun k => ⟨p k,r k⟩) (fun k => Pair.reverse z (h k)) n


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Lt.trans
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Lt.below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Starts.positive
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Safe.base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Descending
