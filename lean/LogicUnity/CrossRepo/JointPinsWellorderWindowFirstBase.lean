import LogicUnity.CrossRepo.JointPinsWellorderWindowFirstMargin

/-!
# Subtracting an arbitrary countable cut below the first minima

These cuts need only move forwards by at least the shifted
action. Subtracting a larger target base makes the weak
inequality easier, and the strict comparisons retain exactly
the same base on both sides.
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

local notation "sumAt" => liftBinary z (plus z)
local notation "len" => liftBinary z length

variable {y t : ℕ → Set.Iio o}
local notation "first" => start (ho:=ho) T
local notation "shiftBase" => fun i => (j) (start (ho:=ho) T (upper z (x i)))

local notation "part" => exactEdges z R x P
local notation "rest" => fun l => length ((j) (start (ho:=ho) T (upper z (x l)))) (x l)

local notation "basis" => fun l => margin T (lower z (upper z (x l)))
local notation "res" => fun l => length (margin T (lower z (upper z (x l)))) (x l)

structure Prior (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (T : Set O) : Prop where
  solves : R.Solves TailAct x
  next : ∀ i l, P i → Step z R x i l → P l
  inside : ∀ i, P i → margin T (lower z (ceil (x i))) < x i
  forward : ∀ k i l, (exactEdges z R x P).move k i l →
    (U) (k+1) (margin T (lower z (ceil (x i)))) ≤ margin T (lower z (ceil (x l)))

theorem Prior.subtract (h : Prior z R x P T) : (part).Solves TailAct (res) := by
  constructor
  · rintro l i ⟨e,u,w⟩
    have c : StrictMono (plus z ((basis) i)) := fun _ _ v => plus_strict z _ v
    have a : (basis) i = (basis) l := congrArg (fun d => low (lower z d)) w.symm
    have b := h.inside _ (h.next _ _ e (.inl ⟨u,w⟩))
    rw [←c.lt_iff_lt,plus_length z (h.inside _ e).le,a,plus_length z b.le]
    exact h.solves.1 _ _ u
  intro k i l t
  have v := h.forward _ _ _ t
  obtain ⟨e,u,w⟩ := t
  have c : StrictMono (plus z ((basis) l)) := fun _ _ m => plus_strict z _ m
  change _ ≤ (U) (k+1) _
  have r := h.solves.2 _ _ _ u
  have b := h.inside _ (h.next _ _ e (.inr ⟨k,u,w⟩))
  rw [←c.le_iff_le,plus_length z b.le]
  have p : x l ≤ plus z ((U) (k+1) ((basis) i)) ((U) (k+1) ((res) i)) := by
    rw [←action_plus,plus_length z (h.inside _ e).le]
    exact r
  exact p.trans (add_le_add_left (show ((U) (k+1) ((basis) i)).val ≤ ((basis) l).val from v)
    ((U) (k+1) ((res) i)).val)

theorem lower_forward (h : Occupied z b) (u : ExactCut z d (some k) b) :
    lower z d ≤ lower z b := (derived_strict z _).le_apply.trans (lower_step z h u)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Prior.subtract
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lower_forward
