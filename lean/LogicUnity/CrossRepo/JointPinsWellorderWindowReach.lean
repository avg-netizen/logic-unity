import LogicUnity.CrossRepo.JointPinsWellorderWindowWeak

/-!
# Every least broad gap leads to a large active label

A large label can only act above its critical point. The path to
it uses only actual edges at exact cuts, so the gap ceilings and
the widths are nondecreasing along the entire path.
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

variable {s : ℕ}

abbrev Reach (R : Bounds.Problem) (x : ℕ → O) :=
  Relation.ReflTransGen (Step z R x)

theorem along_marked (h : Reach z R x i l) (m : R.Solves TailAct x)
    (v : Marked z n (x i)) : Marked z n (x l) := by
  induction h with
  | refl => exact v
  | tail _ t ih => exact t.marked z m ih

theorem along_upper (h : Reach z R x i l) : ceil (x i) ≤ ceil (x l) := by
  induction h with
  | refl => exact le_rfl
  | tail _ t ih => exact ih.trans (t.upper z)

theorem Jump.large (h : Jump z R x i k l) (m : R.Solves TailAct x) :
    κ (k+1) ≤ x i := by
  have r : x i < (U) (k+1) (x i) := h.2.2.trans_le (m.2 k i l h.1)
  apply le_of_not_gt
  intro t
  have u : x i < (A).crit (D (k+1)) := t.trans_eq (crit_uWord _ _ _).symm
  exact r.ne ((A).crit_fix _ _ u).symm

theorem find_jump (m : R.Solves TailAct x) (v : Marked z n (x i))
    (u : ∀ y, R.Solves TailAct y → x i ≤ y i) :
    ∃ l k s, Reach z R x i l ∧ n+1 < k ∧ Jump z R x l k s := by
  by_contra! h
  obtain ⟨T,t⟩ := close z x
  obtain ⟨f,g⟩ := places z n T x
  have r : Patch z R x n T f (Reach z R x i) := by
    refine ⟨m,t,g,fun _ e => along_marked z e m v,fun _ _ e a => e.tail a,?_⟩
    exact fun l k s e w => le_of_not_gt fun b => h l k s e b w
  exact r.not_minimum z .refl u

theorem generated_or_marked (n : ℕ) (p : O) :
    FromBelow z ((j) (κ (n+2))) p ∨ Marked z n p := by
  rcases (le_upper z p).eq_or_lt with h|h
  · exact .inl ⟨_,le_rfl,h.symm ▸ Generates.constant z _ (ceil p)⟩
  have t := upper_gap z h
  by_cases r : Broad (κ (n+2)) (ceil p)
  · exact .inr ⟨t,r⟩
  exact .inl (short_gap z t r)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.along_marked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Jump.large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.find_jump
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.generated_or_marked
