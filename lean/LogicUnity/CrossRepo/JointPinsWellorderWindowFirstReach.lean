import LogicUnity.CrossRepo.JointPinsWellorderWindowFirstBase

/-!
# Propagating a lower bound through a least solution

A countable set containing any point below the first minimum
at the starting coordinate cuts all reachable values strictly
from below. Its forward closure suffices for subtraction.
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

theorem reach_minimum (m : R.Solves TailAct x)
    (v : ∀ y, R.Solves TailAct y → ∀ l, x l ≤ y l)
    (t : Gap z (x i) (ceil (x i))) (e : Reach z R x i l) :
    GapMinimum z (x l) (ceil (x l)) :=
  ⟨along_gap z e m t,R,x,l,m,fun _ w => v _ w _,rfl⟩

theorem reach_lower (m : R.Solves TailAct x)
    (v : ∀ y, R.Solves TailAct y → ∀ l, x l ≤ y l)
    (t : Gap z (x i) (ceil (x i))) (e : Reach z R x i l) :
    lower z (ceil (x i)) ≤ lower z (ceil (x l)) := by
  induction e with
  | refl => exact le_rfl
  | tail a u ih =>
    have h := reach_minimum z m v t (a.tail u)
    rcases u with ⟨_,w⟩|⟨_,_,w⟩
    · rw [w]
      exact ih
    exact ih.trans (lower_forward z ⟨_,h⟩ w)

theorem prior (m : R.Solves TailAct x)
    (v : ∀ y, R.Solves TailAct y → ∀ l, x l ≤ y l)
    (t : Gap z (x i) (ceil (x i))) (w : Synced z x T)
    (h : a ∈ T) (b : a < lower z (ceil (x i))) : Prior z R x (Reach z R x i) T := by
  refine ⟨m,fun _ _ u e => u.tail e,?_,?_⟩
  · intro l r
    have c := reach_minimum z m v t r
    exact (lower_margin z ⟨_,c⟩ w.small h (b.trans_le (reach_lower z m v t r))).trans_le
      (lower_le z c)
  rintro k s l ⟨r,u,e⟩
  have c := reach_minimum z m v t (r.tail (.inr ⟨k,u,e⟩))
  exact w.push z ⟨_,c⟩ h (b.trans_le (reach_lower z m v t r)) e

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.reach_lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.prior
