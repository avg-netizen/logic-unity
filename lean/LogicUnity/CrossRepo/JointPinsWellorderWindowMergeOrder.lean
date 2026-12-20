import LogicUnity.CrossRepo.JointPinsWellorderWindowMergeLaws

/-!
# Strict monotonicity of both arguments

A difference in leading terms is decided before any later term.
If the other argument has an equal or larger term, cancel that
same term on both sides before continuing.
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

theorem merge_lt (t : a < b) (d : O) : merge z a d < merge z b d := by
  induction b using (wellFounded_lt (α:=O)).induction generalizing a d with
  | h b ih =>
    induction d using (wellFounded_lt (α:=O)).induction with
    | h d hd =>
      by_cases v : d.val = 0
      · rw [merge_right_zero z v,merge_right_zero z v]
        exact t
      rcases le_or_gt (leading b) (leading d) with w|w
      · rw [merge_right z v w,merge_right z v ((leading_mono t.le).trans w)]
        exact plus_strict z _ (hd _ (remove_leading v))
      have e : b.val ≠ 0 := fun m =>
        (show a.val < b.val from t).not_ge (m.le.trans bot_le)
      rw [merge_left z e w.le]
      rcases (leading_mono t.le).eq_or_lt with u|u
      · have m : a.val ≠ 0 := by
          intro r
          have k := w.trans_eq u.symm
          exact (k.trans_le (leading_le _)).not_ge
            (show a.val ≤ (leading d).val from r.le.trans bot_le)
        rw [merge_left z m (w.le.trans_eq u.symm),u]
        refine plus_strict z _ (ih _ (remove_leading e) ?_ d)
        apply (show StrictMono (plus z (leading b)) from fun _ _ h => plus_strict z _ h).lt_iff_lt.mp
        rw [plus_length z (u.ge.trans (leading_le _)),plus_length z (leading_le _)]
        exact t
      exact (merge_bound z (leading_principal b) (leading_below u) (leading_below w)).trans_le
        (plus_left z _ _)

theorem merge_lt_right (t : a < b) (d : O) : merge z d a < merge z d b := by
  rw [merge_comm z d a,merge_comm z d b]
  exact merge_lt z t d

theorem merge_mono (t : a ≤ b) (w : p ≤ q) : merge z a p ≤ merge z b q :=
  (show StrictMono (fun r => merge z r p) from fun _ _ v => merge_lt z v p).monotone t
    |>.trans ((show StrictMono (merge z b) from fun _ _ v => merge_lt_right z v b).monotone w)

theorem merge_same (w : (universeAlgebra ho).A) (a b : O) :
    merge z a b = merge w a b := by
  induction a,b using merge_induction with
  | left0 a b h => rw [merge_left_zero z h,merge_left_zero w h]
  | right0 a b h => rw [merge_right_zero z h,merge_right_zero w h]
  | left a b h e ih => rw [merge_left z h e,merge_left w h e,ih]; rfl
  | right a b h e ih => rw [merge_right z h e,merge_right w h e,ih]; rfl

theorem merge_shift (k : ℕ) (a b : O) :
    (U) k (merge z a b) = merge z ((U) k a) ((U) k b) := by
  rw [merge_same z (D k),merge_same z (D k)]
  exact merge_image (D k) a b

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.merge_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.merge_lt_right
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.merge_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.merge_shift
