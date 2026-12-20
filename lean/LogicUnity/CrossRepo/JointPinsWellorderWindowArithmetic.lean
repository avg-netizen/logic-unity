import LogicUnity.CrossRepo.JointPinsWellorderWindowInitial
import LogicUnity.CrossRepo.JointPinsWellorderWindowLong

/-!
# Ordinal operations on the full rank

Cofinality of the critical sequence gives closure under addition
and multiplication. Their binary lifts are increasing enough to
compare compressed intervals after each action.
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

include z in
theorem add_closed (a b : O) : a.val + b.val < o := by
  obtain ⟨n,t⟩ := orbit_cofinal z (max a b)
  exact ((kappa_add z n) ((le_max_left a b).trans_lt t)
    ((le_max_right a b).trans_lt t)).trans (κ n).prop

include z in
theorem mul_closed (a b : O) : a.val * b.val < o := by
  obtain ⟨n,t⟩ := orbit_cofinal z (max a b)
  exact ((kappa_mul z n) ((le_max_left a b).trans_lt t)
    ((le_max_right a b).trans_lt t)).trans (κ n).prop

noncomputable def plus (a b : O) : O := ⟨_,add_closed z a b⟩

noncomputable def times (a b : O) : O := ⟨_,mul_closed z a b⟩

theorem Value.constant (p a : O) : Value z p (fun _ => a) ((j) a) :=
  ((Terms.pair_all z p ((j) a)).last z (seed_exact z rfl)).mono z
    (fun _ _ h => h.2.symm)

theorem lift_constant (F : O → O → O) (a b : O) :
    liftBinary z F ((j) a) ((j) b) = (j) (F a b) := by
  have t := lift_value z F (Value.constant z a a) (Value.constant z a b)
  exact (t.eq z (Value.constant z a (F a b))).mpr
    (((t.eq z t).mp rfl).mono z (fun _ _ => rfl))

local notation "sumAt" => liftBinary z (plus z)
local notation "mulAt" => liftBinary z (times z)

theorem plus_left (a b : O) : a ≤ plus z a b :=
  show a.val ≤ a.val + b.val from le_self_add

theorem plus_strict (a : O) (h : p < q) : plus z a p < plus z a q :=
  (Ordinal.isNormal_add_right a.val).strictMono h

theorem sum_left (a b : O) : a ≤ sumAt a b := by
  obtain ⟨p,_,_,u,v⟩ := joint z a b
  apply (u.le z (lift_value z (plus z) u v)).mpr
  exact ((u.eq z u).mp rfl).mono z
    (fun _ _ => plus_left z _ _)

theorem sum_strict (a : O) (h : p < q) : sumAt a p < sumAt a q := by
  obtain ⟨_,_,_,_,u,v,w⟩ := triple z a p q
  apply ((lift_value z (plus z) u v).lt z (lift_value z (plus z) u w)).mpr
  exact ((v.lt z w).mp h).mono z (fun _ t => plus_strict z _ t)

theorem sum_dominates (a b : O) : a.val + b.val ≤ (sumAt a b).val := by
  induction b using (wellFounded_lt (α:=O)).induction with
  | h b ih =>
    by_contra! l
    let d := sumAt a b
    have w : a.val + (length a d).val = d.val := Ordinal.add_sub_cancel_of_le (sum_left z _ _)
    have e : length a d < b := (Ordinal.isNormal_add_right a.val).strictMono.lt_iff_lt.mp
      (w.trans_lt l)
    exact (sum_strict z a e).not_ge (w.ge.trans (ih _ e))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.add_closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.mul_closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lift_constant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.sum_dominates
