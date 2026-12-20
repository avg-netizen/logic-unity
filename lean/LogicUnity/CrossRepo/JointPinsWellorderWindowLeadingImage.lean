import LogicUnity.CrossRepo.JointPinsWellorderWindowLeading

/-!
# Images preserve the leading term

The rank action preserves additive principality by sampling two
arbitrary smaller arguments. The leading term can then be
identified both as a maximal principal term and by the strict
decrease under subtraction.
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

local notation "PAdd" => Ordinal.IsPrincipal (· + ·)

theorem image_zero_iff (a : O) : ((j) a).val = 0 ↔ a.val = 0 := by
  constructor
  · intro h
    exact (show a.val ≤ ((j) a).val from (Horizon.index_strict z.val).le_apply).trans_eq h
      |>.antisymm bot_le
  intro h
  by_contra! l
  have t : a < (j) a := lt_of_le_of_ne (Horizon.index_strict z.val).le_apply
    (fun e => l ((congrArg Subtype.val e.symm).trans h))
  obtain ⟨b,w⟩ := (seed_below z t).witness z
  exact (show b.val < a.val from w).not_ge (h.le.trans bot_le)

theorem principal_image (h : PAdd a.val) : PAdd ((j) a).val := by
  intro b c t w
  let p : O := ⟨b,t.trans ((j) a).prop⟩
  let q : O := ⟨c,w.trans ((j) a).prop⟩
  obtain ⟨r,_,_,u,v⟩ := joint z p q
  change plus z p q < (j) a
  rw [←exact_sum]
  apply ((lift_value z (plus z) u v).lt z (Value.constant z r a)).mpr
  exact ((u.pull z (seed_below z (show p < (j) a from t))).both z (v.pull z (seed_below z (show q < (j) a from w)))).mono z
    (fun _ m => h m.1 m.2)

theorem leading_image (a : O) : leading ((j) a) = (j) (leading a) := by
  by_cases t : a.val = 0
  · rw [leading,dif_pos ((image_zero_iff z _).mpr t),leading,dif_pos t]
  refine le_antisymm (leading_min ?_)
    (principal_le_leading (principal_image z (leading_principal _))
      ((Horizon.index_strict z.val).monotone (leading_le a)))
  rw [←image_length z (leading_le a)]
  exact Horizon.index_strict z.val (remove_leading t)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.image_zero_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.principal_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.leading_image
