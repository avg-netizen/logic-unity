import LogicUnity.CrossRepo.JointPinsWellorderSafePower

/-!
# The well-founded part of the sampled order

The term itself, as opposed to a constant upper bound, may vary
with a seed. Minima still exist on any family lying entirely in
the well-founded part.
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

def Good (x : Term o) := ¬ Starts z x

theorem Starts.after (u : Starts z x) (l : Lt z x y) : Starts z y := by
  obtain ⟨g,rfl,t⟩ := u
  let f (n : ℕ) := Nat.casesOn (motive:=fun _ => Term o) n y g
  refine ⟨f,rfl,?_⟩
  rintro (_|n)
  · exact l
  exact t n

theorem Starts.prior (h : Starts z x) : ∃ y, Lt z y x ∧ Starts z y := by
  obtain ⟨g,rfl,t⟩ := h
  exact ⟨_,t 0,Starts.tail z t 1⟩

theorem Good.of_lt (h : Good z y) (u : Lt z x y) : Good z x :=
  fun t => h (t.after z u)

theorem Good.of_le (h : Good z y) (u : Pair z x.arg y.arg (fun a b => x.val a ≤ y.val b)) :
    Good z x := by
  intro t
  obtain ⟨w,m,e⟩ := t.prior z
  exact h (e.after z (Pair.compose z (m.pair z) u (fun _ _ _ l k => l.trans_le k)))

theorem Good.equal (h : Good z y) (u : EqualValue z x y) : Good z x :=
  h.of_le z ((u.pair z).mono z (fun _ _ e => e.le))

theorem diagonal {Q : O → O → Prop} (t : Seed z p (fun a => Q a a)) :
    Pair z p p Q := by
  obtain ⟨d,b,v,l,k⟩ := t
  exact ⟨d,b,v,v,l,l,k⟩

theorem SeedAll (p : O) (Q : O → Prop) (t : ∀ a, Q a) : Seed z p Q :=
  seed_bound z (Horizon.index_strict z.val).le_apply (fun _ _ => t _)

theorem Good.map_le (h : Good z x) (l : ∀ a, f a ≤ a) : Good z (x.map f) :=
  h.of_le z (diagonal z (SeedAll z x.arg _ (fun _ => l _)))

theorem Good.succ (h : Good z x) : Good z (x.map Order.succ) := by
  intro b
  obtain ⟨y,t,w⟩ := b.prior z
  exact (h.of_le z (x:=y) ((t.pair z).mono z (fun _ _ l => Order.lt_succ_iff.mp l))) w

theorem Good.pick {ι : Type*} {P : ι → Prop} {f : ι → Term o}
    (e : ∃ x, P x) (w : ∀ x, P x → Good z (f x)) :
    ∃ x, P x ∧ ∀ y, P y → ¬Lt z (f y) (f x) := by
  by_contra r
  obtain ⟨v,h⟩ := e
  have u (a : Subtype P) : ∃ b : Subtype P, Lt z (f b.val) (f a.val) := by
    by_contra t
    exact r ⟨a.val,a.prop,fun y l s => t ⟨⟨y,l⟩,s⟩⟩
  choose g t using u
  let k := fun n => Nat.rec (motive:=fun _ => Subtype P) ⟨v,h⟩ (fun _ => g) n
  exact w _ h ⟨fun n => f (k n).val,rfl,fun n => t (k n)⟩


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Starts.after
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Good.of_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Good.succ
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Good.pick
