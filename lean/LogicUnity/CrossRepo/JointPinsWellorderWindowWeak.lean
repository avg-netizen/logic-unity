import LogicUnity.CrossRepo.JointPinsWellorderWindowLower

/-!
# Weak edges survive the same simultaneous lowering

When only the source is moved, the closed set provides a constant
bound for the target. In the exact-cut case the two enumerations
are separated by the shift of their lengths.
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
local notation "out" => adjust z x f P

theorem Patch.tied (h : Patch z R x n T f P) (v : R.move k i l) (e : P i)
    (t : ExactCut z (ceil (x i)) (some k) (ceil (x l))) :
    f (ceil (x l)) l ≤ (U) k (f (ceil (x i)) i) := by
  have r := h.next _ _ e (.inr ⟨k,v,t⟩)
  rcases le_or_gt (x l) (x i) with b|b
  · have g := (upper_mono z b).antisymm (cut_le z t)
    rw [g]
    refine le_trans (le_of_not_gt ?_) ((A).act_strictMono (D k)).le_apply
    exact fun q => b.not_gt ((h.places.strict _ (h.site z e) i l).mpr q)
  have c := h.bound i k l e ⟨v,t,b⟩
  exact (h.places.cross z h.closed (h.site z e) (h.site z r) t c i l).le

theorem shift_constant (k : ℕ) (a : O) :
    (U) (k+1) ((j) a) = (j) ((U) k a) := (A).act_app z (D k) a

theorem Patch.weak (h : Patch z R x n T f P) (v : R.move k i l) :
    out l ≤ (U) (k+1) (out i) := by
  have m := h.solves.2 _ _ _ v
  by_cases e : P i
  · rw [adjusted z e,shift_constant]
    rcases lands z (h.marked i e).1 (k:=k) m with w|⟨_,w⟩
    · have r := (h.closed.reach z w).trans
        (((A).act_strictMono (D k)).monotone (h.places.inside _ (h.site z e) i).1.le)
      exact ((h.le z l).trans (le_upper z _)).trans ((Horizon.index_strict z.val).monotone r)
    rw [adjusted z (h.next _ _ e (.inr ⟨k,v,w⟩))]
    exact (Horizon.index_strict z.val).monotone (h.tied z v e w)
  rw [unchanged z e]
  exact (h.le z _).trans m

theorem Patch.solution (h : Patch z R x n T f P) : R.Solves TailAct out :=
  ⟨fun _ _ => h.strict z,fun _ _ _ => h.weak z⟩

theorem Patch.not_minimum (h : Patch z R x n T f P) (e : P i)
    (v : ∀ y, R.Solves TailAct y → x i ≤ y i) : False :=
  (h.low z e).not_ge (v _ (h.solution z))

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Patch.tied
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Patch.weak
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Patch.solution
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Patch.not_minimum
