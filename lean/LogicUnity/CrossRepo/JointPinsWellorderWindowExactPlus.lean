import LogicUnity.CrossRepo.JointPinsWellorderWindowSimultaneous

/-!
# Arithmetic on a translated interval commutes exactly with images

The lifted sum has no gaps above its left endpoint. Subtracting
the endpoint gives the inverse parameter, and induction identifies
the lifted function with ordinary ordinal addition.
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

theorem plus_length (h : a ≤ b) : plus z a (length a b) = b :=
  Subtype.ext (Ordinal.add_sub_cancel_of_le h)

theorem sum_length (h : a ≤ b) : sumAt a (len a b) = b := by
  obtain ⟨_,_,_,u,v⟩ := joint z a b
  exact ((lift_value z (plus z) u (lift_value z length u v)).eq z v).mpr
    (((u.le z v).mp h).mono z (fun _ t => plus_length z t))

theorem exact_sum (a b : O) : sumAt a b = plus z a b := by
  induction b using (wellFounded_lt (α:=O)).induction with
  | h b ih =>
    refine le_antisymm ?_ (sum_dominates z a b)
    by_contra! l
    let c := len a (plus z a b)
    have t : sumAt a c = plus z a b := sum_length z (plus_left z a b)
    have v : StrictMono (sumAt a) := fun _ _ m => sum_strict z a m
    have w := v.lt_iff_lt.mp (t.trans_lt l)
    exact (plus_strict z a w).ne ((ih _ w).symm.trans t)

theorem image_plus (a b : O) : (j) (plus z a b) = plus z ((j) a) ((j) b) :=
  (lift_constant z (plus z) a b).symm.trans (exact_sum z _ _)

theorem action_plus (k : ℕ) (a b : O) :
    (U) k (plus z a b) = plus z ((U) k a) ((U) k b) := image_plus (D k) a b

theorem length_plus (a b : O) : length a (plus z a b) = b :=
  Subtype.ext (Ordinal.add_sub_cancel ..)

theorem image_length (t : a ≤ b) : (j) (length a b) = length ((j) a) ((j) b) := by
  have u := image_plus z a (length a b)
  rw [plus_length z t] at u
  exact (length_plus z _ _).symm.trans (congrArg (length _) u.symm)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.exact_sum
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.image_plus
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.action_plus
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.image_length
