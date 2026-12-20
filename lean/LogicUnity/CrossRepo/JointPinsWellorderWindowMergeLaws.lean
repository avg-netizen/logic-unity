import LogicUnity.CrossRepo.JointPinsWellorderWindowMerge

/-!
# The merge preserves the ordinal bounds and the rank actions

Merging commutes with the action on ordinals. Each additive
principal bound, in particular the first nonimage minimum, is
closed under this operation.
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

theorem merge_induction {Q : O → O → Prop}
    (left0 : ∀ a b, a.val = 0 → Q a b) (right0 : ∀ a b, b.val = 0 → Q a b)
    (left : ∀ a b, a.val ≠ 0 → leading b ≤ leading a → Q (length (leading a) a) b → Q a b)
    (right : ∀ a b, b.val ≠ 0 → leading a ≤ leading b → Q a (length (leading b) b) → Q a b)
    (a b : O) : Q a b := by
  induction a using (wellFounded_lt (α:=O)).induction generalizing b with
  | h a ih =>
    induction b using (wellFounded_lt (α:=O)).induction with
    | h b hb =>
      by_cases h : a.val = 0
      · exact left0 _ _ h
      by_cases t : b.val = 0
      · exact right0 _ _ t
      rcases le_total (leading b) (leading a) with e|e
      · exact left _ _ h e (ih _ (remove_leading h) b)
      exact right _ _ t e (hb _ (remove_leading t))

theorem merge_bound (v : PAdd d.val) (t : a < d) (u : b < d) : merge z a b < d := by
  revert t u
  induction a,b using merge_induction with
  | left0 a b h => rw [merge_left_zero z h]; exact fun _ w => w
  | right0 a b h => rw [merge_right_zero z h]; exact fun w _ => w
  | left a b h e ih =>
    intro t u
    rw [merge_left z h e]
    exact v ((leading_le _).trans_lt t) (ih ((remove_leading h).trans t) u)
  | right a b h e ih =>
    intro t u
    rw [merge_right z h e]
    exact v ((leading_le _).trans_lt u) (ih t ((remove_leading h).trans u))

theorem merge_comm (a b : O) : merge z a b = merge z b a := by
  induction a,b using merge_induction with
  | left0 a b h => rw [merge_left_zero z h,merge_right_zero z h]
  | right0 a b h => rw [merge_right_zero z h,merge_left_zero z h]
  | left a b h e ih => rw [merge_left z h e,merge_right z h e,ih]
  | right a b h e ih => rw [merge_right z h e,merge_left z h e,ih]

theorem merge_image (a b : O) : (j) (merge z a b) = merge z ((j) a) ((j) b) := by
  induction a,b using merge_induction with
  | left0 a b h => rw [merge_left_zero z h,merge_left_zero z ((image_zero_iff z a).mpr h)]
  | right0 a b h => rw [merge_right_zero z h,merge_right_zero z ((image_zero_iff z b).mpr h)]
  | left a b h e ih =>
    have t := (Horizon.index_strict z.val).monotone e
    rw [←leading_image,←leading_image] at t
    rw [merge_left z h e,merge_left z ((image_zero_iff z a).not.mpr h) t,
      leading_image,image_plus,ih,image_length z (leading_le a)]
  | right a b h e ih =>
    have t := (Horizon.index_strict z.val).monotone e
    rw [←leading_image,←leading_image] at t
    rw [merge_right z h e,merge_right z ((image_zero_iff z b).not.mpr h) t,
      leading_image,image_plus,ih,image_length z (leading_le b)]

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.merge_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.merge_comm
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.merge_image
