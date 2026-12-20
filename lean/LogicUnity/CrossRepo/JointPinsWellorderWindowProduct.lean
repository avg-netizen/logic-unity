import LogicUnity.CrossRepo.JointPinsWellorderWindowArithmetic

/-!
# One-sided preservation of addition and multiplication

To compare an ordinal with a lifted product, divide by the
left factor. A counterexample gives a smaller right argument
whose next complete block must already fit.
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

variable {g h m r : Set.Iio o → Set.Iio o}

variable {F : Set.Iio o → Set.Iio o → Set.Iio o}

local notation "sumAt" => liftBinary z (plus z)
local notation "mulAt" => liftBinary z (times z)

theorem times_step (a : O) (h : p < q) : plus z (times z a p) a ≤ times z a q := by
  change a.val * p.val + a.val ≤ a.val * q.val
  rw [←Ordinal.mul_succ]
  exact mul_le_mul_right (succ_le_iff.mpr (show p.val < q.val from h)) a.val

theorem mul_step (a : O) (h : p < q) : sumAt (mulAt a p) a ≤ mulAt a q := by
  obtain ⟨_,_,_,_,u,v,w⟩ := triple z a p q
  apply ((lift_value z (plus z) (lift_value z (times z) u v) u).le z
    (lift_value z (times z) u w)).mpr
  exact ((v.lt z w).mp h).mono z (fun _ t => times_step z _ t)

theorem mul_dominates (a b : O) : a.val * b.val ≤ (mulAt a b).val := by
  by_cases h : a.val = 0
  · rw [h,zero_mul]
    exact bot_le
  induction b using (wellFounded_lt (α:=O)).induction with
  | h b ih =>
    by_contra! l
    let d := (mulAt a b).val
    have v := (lt_mul_iff_div_lt h).mp l
    let q : O := ⟨d / a.val,v.trans b.prop⟩
    have t : d < a.val * q.val + a.val := by
      rw [←Ordinal.mul_succ]
      exact Ordinal.lt_mul_succ_div d h
    have r : (sumAt (mulAt a q) a).val ≤ d := mul_step z a v
    exact t.not_ge ((add_le_add_left (ih q v) _).trans
      ((sum_dominates z _ _).trans r))

theorem plus_image (a b : O) :
    (j a).val + (j b).val ≤ (j (plus z a b)).val :=
  (sum_dominates z ((j) a) ((j) b)).trans_eq
    (congrArg Subtype.val (lift_constant z (plus z) a b))

theorem times_image (a b : O) :
    (j a).val * (j b).val ≤ (j (times z a b)).val :=
  (mul_dominates z ((j) a) ((j) b)).trans_eq
    (congrArg Subtype.val (lift_constant z (times z) a b))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.mul_dominates
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.plus_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.times_image
