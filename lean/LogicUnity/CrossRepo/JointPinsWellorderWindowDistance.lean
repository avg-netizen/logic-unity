import LogicUnity.CrossRepo.JointPinsWellorderWindowBinaryLift

/-!
# Lifting the length of an interval

Ordinal subtraction and bounded addition are inverse coordinates
on each initial interval. Their lifted versions satisfy the same
comparison and inverse properties.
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

noncomputable def length (a b : O) : O :=
  ⟨b.val - a.val,(Ordinal.sub_le_self ..).trans_lt b.prop⟩

noncomputable def extend (a p : O) : O :=
  if t : a.val + p.val < o then ⟨_,t⟩ else a

theorem inverse_length (t : a ≤ b) : extend a (length a b) = b := by
  have w : a.val + (length a b).val = b.val := Ordinal.add_sub_cancel_of_le t
  rw [extend,dif_pos (w.trans_lt b.prop)]
  exact Subtype.ext w

theorem length_step (t : p < length a b) :
    a ≤ extend a p ∧ extend a p < b ∧ length a (extend a p) = p := by
  have w : a.val + p.val < b.val := Ordinal.lt_sub.mp t
  rw [extend,dif_pos (w.trans b.prop)]
  exact ⟨show a.val ≤ a.val + p.val from le_self_add,w,Subtype.ext (Ordinal.add_sub_cancel _ _)⟩

theorem length_mono (a : O) (l : p ≤ q) : length a p ≤ length a q :=
  Ordinal.sub_le.mpr ((show p.val ≤ q.val from l).trans (Ordinal.le_add_sub ..))

local notation "len" => liftBinary z length
local notation "extAt" => liftBinary z extend

theorem len_inverse (t : a ≤ b) : extAt a (len a b) = b := by
  obtain ⟨_,_,_,u,v⟩ := joint z a b
  apply ((lift_value z extend u (lift_value z length u v)).eq z v).mpr
  exact ((u.le z v).mp t).mono z (fun _ h => inverse_length h)

theorem len_step (t : p < len a b) :
    a ≤ extAt a p ∧ extAt a p < b ∧ len a (extAt a p) = p := by
  obtain ⟨_,_,_,_,u,v,w⟩ := triple z a b p
  have s := (w.lt z (lift_value z length u v)).mp t
  have x := lift_value z extend u w
  exact ⟨(u.le z x).mpr (s.mono z (fun _ h => (length_step h).1)),
    (x.lt z v).mpr (s.mono z (fun _ h => (length_step h).2.1)),
    ((lift_value z length u x).eq z w).mpr (s.mono z (fun _ h => (length_step h).2.2))⟩

theorem len_mono (a : O) (t : p ≤ q) : len a p ≤ len a q := by
  obtain ⟨_,_,_,_,u,v,w⟩ := triple z a p q
  exact ((lift_value z length u v).le z (lift_value z length u w)).mpr
    (((v.le z w).mp t).mono z (fun _ h => length_mono _ h))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.len_inverse
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.len_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.len_mono
