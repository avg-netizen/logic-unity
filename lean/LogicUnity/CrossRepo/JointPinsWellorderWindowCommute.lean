import LogicUnity.CrossRepo.JointPinsWellorderWindowPlateau

/-!
# Exactly when an upper generated value commutes with an action

At a missing input, the upper value of the image always equals
the supremum transport. This is the ordinary image precisely
above the cofinality of the upper value. In particular higher
actions commute with all the lower projections on the whole
generated set under consideration.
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

theorem cap_fix (t : Origin z n p) : cap z n p = p :=
  (cap_le z t le_rfl).antisymm (cap_spec z n p).2

theorem cap_image (u : ¬ Origin z n p) (k : ℕ) :
    cap z n ((U) (k+1) p) = derived z (k+1) (cap z n p) := by
  apply le_antisymm
  · exact cap_le z ((cap_spec z n p).1.derived z k) (lt_derived z (cap_lt z u)).le
  have t := (cap_spec z n ((U) (k+1) p))
  have w := ((A).act_strictMono (D (k+1))).le_iff_le.mp
    (t.2.trans (le_inverse z _ _))
  have b := cap_le z (t.1.inverse z k) w
  exact derived_le z (fun _ l => lt_of_not_ge (fun e => l.not_ge (b.trans (inverse_le z e))))

theorem cap_commute_iff (k n : ℕ) (p : O) :
    cap z n ((U) (k+1) p) = (U) (k+1) (cap z n p) ↔
      Origin z n p ∨ breadth (cap z n p) < κ (k+1) := by
  by_cases t : Origin z n p
  · rw [cap_fix z t,cap_fix z (t.shift z k)]
    exact iff_of_true rfl (.inl t)
  rw [cap_image z t,continuity_iff,or_iff_right t]

theorem cap_commute (u : Origin z n p) (l : m ≤ n) (t : n < k) :
    cap z m ((U) (k+1) p) = (U) (k+1) (cap z m p) := by
  apply (cap_commute_iff z _ _ _).mpr
  by_cases h : Origin z m p
  · exact .inl h
  right
  have r : breadth (cap z m p) ≤ L := by
    by_contra! v
    exact (cap_lt z h).ne ((cap_fix z u).symm.trans (cap_constant z l v))
  exact r.trans_lt (kappa_strictMono A z (Nat.succ_lt_succ t))

theorem tie_coarser (h : cap z n q = (U) (k+1) (cap z n p)) (l : m ≤ n) (t : n < k) :
    cap z m q = (U) (k+1) (cap z m p) := by
  rw [←cap_cap z l q,h,cap_commute z (cap_spec z n p).1 l t,cap_cap z l]

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_commute_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_commute
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tie_coarser
