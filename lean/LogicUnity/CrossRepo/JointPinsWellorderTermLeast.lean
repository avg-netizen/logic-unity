import LogicUnity.CrossRepo.JointPinsWellorderTerms

/-!
# Minimizing a safe coordinate of an ordinal term

A nonempty class of terms can be minimized in any coordinate
already known to be safe. A coordinate that does not increase must
then stay equal at the next term.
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

theorem pair_and {Q T : O → O → Prop} (h : Pair z p q Q) (u : Pair z p q T) :
    Pair z p q (fun a b => Q a b ∧ T a b) := by
  obtain ⟨d,e,s,t,rfl,rfl,r⟩ := h
  exact ⟨d,e,s,t,rfl,rfl,r.inter (pair_at z s t u)⟩

theorem pair_not {Q : O → O → Prop} (h : ¬Pair z p q Q) :
    Pair z p q (fun a b => ¬Q a b) := by
  obtain ⟨n,m⟩ := orbit_cofinal z (max p q)
  let d := κ n
  have r : max p q < (j) d := m.trans_le (Horizon.index_strict z.val).le_apply
  let v : Set.Iio ((j) d) := ⟨p,(le_max_left ..).trans_lt r⟩
  let w : Set.Iio ((j) d) := ⟨q,(le_max_right ..).trans_lt r⟩
  have e : Nonempty (Set.Iio d) := ⟨⟨_,m⟩⟩
  exact ⟨d,e,v,w,rfl,rfl,pair_decides z (Q:=Q) v w (fun u => h ⟨d,e,v,w,rfl,rfl,u⟩)⟩

def Least (P : Term o → Prop) (f : Ordinal.{u+1} → Ordinal.{u+1}) (x : Term o) :=
  P x ∧ ∀ y, P y → ¬Lt z (y.map f) (x.map f)

theorem Safe.choose (s : Safe z α) (e : ∃ x, P x)
    (m : ∀ x, P x → Below z (x.map f) α) : ∃ x, Least z P f x := by
  by_contra r
  obtain ⟨v,h⟩ := e
  have u (a : Subtype P) : ∃ b : Subtype P, Lt z (b.val.map f) (a.val.map f) := by
    by_contra t
    exact r ⟨a.val,a.prop,fun y w l => t ⟨⟨y,w⟩,l⟩⟩
  choose g t using u
  let k := fun n => Nat.rec (motive:=fun _ => Subtype P) ⟨v,h⟩ (fun _ => g) n
  exact s _ ⟨fun n => (k n).val.map f,rfl,fun n => t (k n)⟩ (m _ h)

def EqualValue (x y : Term o) := Pair z x.arg y.arg (fun a b => x.val a = y.val b)

theorem EqualValue.pair (h : EqualValue z x y) :
    Pair z x.arg y.arg (fun a b => x.val a = y.val b) := h

theorem EqualValue.after (e : EqualValue z x y) (u : Lt z v x) : Lt z v y :=
  Pair.compose z (u.pair z) (e.pair z) (fun _ _ _ l t => l.trans_eq t)

theorem Least.same (h : Least z P f x) (m : P y)
    (v : Pair z y.arg x.arg (fun a b => f (y.val a) ≤ f (x.val b))) :
    EqualValue z (y.map f) (x.map f) := by
  have u : ¬Pair z y.arg x.arg (fun a b => f (y.val a) < f (x.val b)) := h.2 y m
  exact (pair_and z v (pair_not z u)).mono z (fun _ _ w => w.1.antisymm (le_of_not_gt w.2))

theorem Least.inherit (h : Least z P f x) (m : P y) (e : EqualValue z (y.map f) (x.map f)) :
    Least z P f y :=
  ⟨m,fun _ t u => h.2 _ t (e.after z u)⟩


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Safe.choose
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Least.same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Least.inherit
