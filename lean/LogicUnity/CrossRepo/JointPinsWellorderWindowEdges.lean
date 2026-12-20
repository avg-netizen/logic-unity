import LogicUnity.CrossRepo.JointPinsWellorderWindowPlaces

/-!
# Dependencies that prevent reducing a least assignment

Only strict edges within the same gap and weak edges reaching
exactly the supremum of the previous gap can propagate the
constraint. Width is preserved in the direction of dependence.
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

def Marked (n : ℕ) (p : O) :=
  Gap z p (ceil p) ∧ Broad (κ (n+2)) (ceil p)

def Step (R : Bounds.Problem) (x : ℕ → O) (i l : ℕ) :=
  (R.lt l i ∧ ceil (x l) = ceil (x i)) ∨
    ∃ k, R.move k i l ∧ ExactCut z (ceil (x i)) (some k) (ceil (x l))

def Jump (R : Bounds.Problem) (x : ℕ → O) (i k l : ℕ) :=
  R.move k i l ∧ ExactCut z (ceil (x i)) (some k) (ceil (x l)) ∧ x i < x l

theorem Jump.step (h : Jump z R x i k l) : Step z R x i l :=
  .inr ⟨k,h.1,h.2.1⟩

theorem upper_mono (l : p ≤ q) : ceil p ≤ ceil q :=
  upper_le z (l.trans (le_upper z q))

theorem cut_le (h : ExactCut z d (some k) b) : d ≤ b := by
  by_contra! t
  exact ((h.image z).1 b t).not_ge ((A).act_strictMono (D k)).le_apply

theorem Step.upper (h : Step z R x i l) : ceil (x i) ≤ ceil (x l) := by
  rcases h with v|⟨k,_,t⟩
  · exact v.2.ge
  exact cut_le z t

theorem Step.marked (h : Step z R x i l) (m : R.Solves TailAct x)
    (u : Marked z n (x i)) : Marked z n (x l) := by
  rcases h with ⟨e,s⟩ | ⟨k,e,t⟩
  · unfold Marked
    rw [s]
    have v : x l < (j) (ceil (x l)) := s.symm ▸ ((m.1 _ _ e).trans u.1.top)
    exact ⟨s ▸ upper_gap z v,u.2⟩
  refine ⟨?_,u.2.next z t⟩
  rcases lands z u.1 (k:=k) (m.2 k i l e) with b|r
  · exact (((t.image z).1 _ b).not_ge (le_inverse z _ _)).elim
  exact r.1

theorem Marked.site (h : Marked z n p) (u : Closed z x T) : Site z n T (ceil p) :=
  u.site z h.1 h.2

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cut_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Step.upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Step.marked
