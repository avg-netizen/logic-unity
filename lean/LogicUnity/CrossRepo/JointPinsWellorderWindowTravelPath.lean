import LogicUnity.CrossRepo.JointPinsWellorderWindowTransport

/-!
# A strict descent under the simultaneous transports

Each finite stretch ends with an original strict comparison.
Consequently the actual solution drops strictly while all
earlier generated ceilings move exactly.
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
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


local notation "ceil" => upper z
local notation "back" => inverse z
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

variable {s : ℕ} {g : ℕ → ℕ}
local notation "rounded" => round z d ∘ x
local notation "pruned" => filtered z R (round z d ∘ x)

variable {m : ℕ}
local notation "caps" => cap z n ∘ x
local notation "restricted" => filtered z R (cap z n ∘ x)

local notation "links" => Relation.ReflTransGen (Tie z R x P (cap z n ∘ x))
local notation "sameDrop" => EqualDrop z R x P (cap z n ∘ x)

variable {w : List ℕ}

theorem Travels.finish (h : Travels z n p q w) (t : cap z n a = cap z n q) :
    Travels z n p a w :=
  ⟨fun _ e => (cap_equal z e t).trans (h.levels _ e),h.large,t.trans h.image⟩

theorem reach_travels (t : links i l) (m : R.Solves TailAct x)
    (b : ¬Origin z n (x i)) :
    ¬Origin z n (x l) ∧ ∃ w, Travels z n (x i) (x l) w ∧ x l ≤ product z w (x i) := by
  induction t with
  | refl => exact ⟨b,[],⟨fun _ _ => rfl,by simp,rfl⟩,le_rfl⟩
  | tail _ t ih =>
    obtain ⟨a,w,v,c⟩ := ih
    obtain ⟨_,k,e,_,r⟩ := t
    have u : x _ ≤ (U) (k+1) (x _) := m.2 _ _ _ e
    exact ⟨cap_next z a u r,k::w,v.cons z a u r,
      u.trans (((A).act_strictMono (D (k+1))).monotone c)⟩

theorem drop_missing (h : sameDrop l i) (m : R.Solves TailAct x) :
    ¬Origin z n (x l) := by
  obtain ⟨s,_,_,e,_,v⟩ := h
  intro b
  have u : cap z n (x l) = cap z n (x s) := v
  exact (m.1 _ _ e).not_ge (((cap_spec z n _).2.trans_eq u.symm).trans (cap_le z b le_rfl))

theorem drop_travels (h : sameDrop l i) (m : R.Solves TailAct x) (b : ¬Origin z n (x i)) :
    ∃ w, Travels z n (x i) (x l) w ∧ x l < product z w (x i) := by
  obtain ⟨s,t,_,e,_,v⟩ := h
  obtain ⟨_,w,r,a⟩ := reach_travels z t m b
  exact ⟨w,r.finish z v,(m.1 _ _ e).trans_le a⟩

theorem tie_high (t : links i l) (m : R.Solves TailAct x) (b : ¬Origin z n (x i))
    {r : ℕ} (v : r+1 ≤ n) :
    Relation.ReflTransGen (High z r restricted x P) i l := by
  induction t with
  | refl => exact .refl
  | tail a t ih =>
    obtain ⟨c,k,e,w,h⟩ := t
    have u : x _ ≤ (U) (k+1) (x _) := m.2 _ _ _ e
    have d := cap_label z (reach_travels z a m b).1 u h
    exact ih.tail ⟨c,k,v.trans_lt d,⟨e,h⟩,w⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.reach_travels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.drop_missing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.drop_travels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tie_high
