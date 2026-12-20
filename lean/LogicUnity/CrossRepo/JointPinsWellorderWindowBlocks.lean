import LogicUnity.CrossRepo.JointPinsWellorderWindowProduct

/-!
# Fitting long ordinal blocks inside a broad gap

Every final interval has length at least the upper critical
point. Division shows that this critical point divides the gap
ceiling on the left. The preceding critical point can therefore
be used as a multiplier without changing that ceiling.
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

theorem Span.length_le (h : Span u a b) : u.val ≤ b.val - a.val := by
  by_contra! l
  obtain ⟨f⟩ := h.get
  have c (i : Set.Iio u) : (f i).val.val - a.val < b.val - a.val :=
    Ordinal.lt_sub.mpr ((Ordinal.add_sub_cancel_of_le (show a.val ≤ (f i).val.val from
      (f i).prop.1)).trans_lt (f i).prop.2)
  let g (i : Set.Iio u) : Set.Iio u :=
    ⟨length a (f i).val,(c i).trans l⟩
  have m : StrictMono g := by
    intro i s t
    apply (Ordinal.isNormal_add_right a.val).strictMono.lt_iff_lt.mp
    change a.val + ((f i).val.val - a.val) < a.val + ((f s).val.val - a.val)
    rw [Ordinal.add_sub_cancel_of_le (show a.val ≤ (f i).val.val from (f i).prop.1),
      Ordinal.add_sub_cancel_of_le (show a.val ≤ (f s).val.val from (f s).prop.1)]
    exact f.strictMono t
  let t : Set.Iio u := ⟨length a b,l⟩
  exact (show g t < t from c t).not_ge m.le_apply

theorem Broad.multiple (h : Broad u d) (t : 0 < u.val) : u.val * (d.val / u.val) = d.val := by
  have m := Ordinal.mul_div_le d.val u.val
  apply m.eq_or_lt.resolve_right
  intro w
  let a : O := ⟨u.val * (d.val / u.val),w.trans d.prop⟩
  have q : a.val + u.val ≤ d.val :=
    (add_le_add_right (h a w).length_le a.val).trans_eq
      (Ordinal.add_sub_cancel_of_le m)
  have e := Ordinal.lt_mul_succ_div d.val t.ne'
  rw [Ordinal.mul_succ] at e
  exact e.not_ge q

theorem kappa_pos (n : ℕ) : 0 < (κ n).val := bot_le.trans_lt (omega_kappa z n)

theorem broad_block (h : Broad (κ (n+1)) d) : (κ n).val * d.val = d.val := by
  have m := h.multiple (kappa_pos z _)
  have w : (κ n).val * (κ (n+1)).val = (κ (n+1)).val :=
    isPrincipal_mul_iff_mul_left_eq.mp (kappa_mul z _) _ (kappa_pos z _) (kappa_lt_succ A z n)
  calc
    _ = (κ n).val * ((κ (n+1)).val * (d.val / (κ (n+1)).val)) := congrArg _ m.symm
    _ = _ := by rw [←mul_assoc,w,m]


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Span.length_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Broad.multiple
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.broad_block
