import LogicUnity.CrossRepo.JointPinsWellorderWindowFirstPrincipal

/-!
# Leading additive terms of ordinal values

For a nonzero ordinal the leading term is the largest additively
principal ordinal no larger than it. Removing it strictly reduces
the ordinal. Use zero as the leading term of zero.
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

noncomputable def leading (a : O) : O :=
  if h : a.val = 0 then a else ⟨ω ^ log ω a.val,(opow_log_le_self _ h).trans_lt a.prop⟩

theorem leading_le (a : O) : leading a ≤ a := by
  unfold leading
  split
  · exact le_rfl
  exact opow_log_le_self _ ‹_›

theorem leading_principal (a : O) : PAdd (leading a).val := by
  by_cases t : a.val = 0
  · rw [leading,dif_pos t,t]
    exact isPrincipal_zero
  rw [leading,dif_neg t]
  exact isPrincipal_add_omega0_opow _

theorem principal_le_leading (t : PAdd a.val) (r : a ≤ b) : a ≤ leading b := by
  by_cases h : b.val = 0
  · rwa [leading,dif_pos h]
  rw [leading,dif_neg h]
  rcases isPrincipal_add_iff_zero_or_omega0_opow.mp t with e|⟨s,e⟩
  · change a.val ≤ _
    rw [e]
    exact bot_le
  have u : ω ^ s ≤ b.val := e.trans_le r
  change a.val ≤ ω ^ log ω b.val
  rw [←e]
  exact (isNormal_opow one_lt_omega0).monotone
    (le_log_of_opow_le one_lt_omega0 u)

theorem leading_mono : Monotone (leading (o:=o)) :=
  fun a _ t => principal_le_leading (leading_principal _) ((leading_le a).trans t)

theorem leading_below (t : leading a < leading b) : a < leading b :=
  lt_of_not_ge (fun h => t.not_ge (principal_le_leading (leading_principal _) h))

theorem remove_leading (h : a.val ≠ 0) : length (leading a) a < a := by
  rw [leading,dif_neg h]
  exact sub_omega0_opow_log_lt h

theorem leading_min (h : length b a < a) : leading a ≤ b := by
  have t : a.val ≠ 0 := fun v => (show (length b a).val < a.val from h).not_ge
    (v.le.trans bot_le)
  rw [leading,dif_neg t]
  exact (isLeast_sub_lt_omega0_opow_log t).2 h

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.leading_principal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.leading_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.remove_leading
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.leading_min
