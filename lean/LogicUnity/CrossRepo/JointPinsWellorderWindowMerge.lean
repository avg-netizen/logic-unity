import LogicUnity.CrossRepo.JointPinsWellorderWindowLeadingImage

/-!
# Merging the leading terms of two ordinal values

Merge their finite decreasing lists of additive principal terms,
choosing from the first input when the leading terms agree. The
result is the ordinal natural sum in the rank.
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

noncomputable def merge (a b : O) : O :=
  if _h : a.val = 0 then b else
  if _t : b.val = 0 then a else
  if leading b ≤ leading a then
    plus z (leading a) (merge (length (leading a) a) b)
  else plus z (leading b) (merge a (length (leading b) b))
termination_by (a.val,b.val)
decreasing_by
  · exact Prod.Lex.left _ _ (remove_leading _h)
  · exact Prod.Lex.right _ (remove_leading _t)

theorem merge_left_zero (h : a.val = 0) (b : O) : merge z a b = b := by
  rw [merge,dif_pos h]

theorem merge_right_zero (t : b.val = 0) (a : O) : merge z a b = a := by
  by_cases h : a.val = 0
  · exact (merge_left_zero z h _).trans (Subtype.ext (t.trans h.symm))
  rw [merge,dif_neg h,dif_pos t]

theorem merge_left (h : a.val ≠ 0) (u : leading b ≤ leading a) :
    merge z a b = plus z (leading a) (merge z (length (leading a) a) b) := by
  by_cases t : b.val = 0
  · rw [merge_right_zero z t,merge_right_zero z t,plus_length z (leading_le a)]
  rw [merge,dif_neg h,dif_neg t,if_pos u]

theorem merge_right_lt (t : b.val ≠ 0) (u : leading a < leading b) :
    merge z a b = plus z (leading b) (merge z a (length (leading b) b)) := by
  by_cases h : a.val = 0
  · rw [merge_left_zero z h,merge_left_zero z h,plus_length z (leading_le b)]
  rw [merge,dif_neg h,dif_neg t,if_neg u.not_ge]

theorem merge_right (t : b.val ≠ 0) (u : leading a ≤ leading b) :
    merge z a b = plus z (leading b) (merge z a (length (leading b) b)) := by
  induction a using (wellFounded_lt (α:=O)).induction with
  | h a ih =>
    rcases u.eq_or_lt with e|e
    · by_cases h : a.val = 0
      · rw [merge_left_zero z h,merge_left_zero z h,plus_length z (leading_le b)]
      have v := remove_leading h
      have w := remove_leading t
      rw [merge_left z h e.ge,ih _ v ((leading_mono v.le).trans_eq e),
        merge_left z h ((leading_mono w.le).trans_eq e.symm),e]
    exact merge_right_lt z t e

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.merge_left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.merge_right
