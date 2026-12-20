import LogicUnity.CrossRepo.JointPinsWellorderWindowEdges

/-!
# Simultaneous lowering on a closed set of broad gaps

Only the selected variables are changed. All of them strictly
decrease. A strict comparison entering from another gap is
preserved by the choice of the common lower endpoints.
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

structure Patch (R : Bounds.Problem) (x : ℕ → O) (n : ℕ)
    (T : Set O) (f : O → ℕ → O) (P : ℕ → Prop) : Prop where
  solves : R.Solves TailAct x
  closed : Closed z x T
  places : Places z n T x f
  marked : ∀ i, P i → Marked z n (x i)
  next : ∀ i l, P i → Step z R x i l → P l
  bound : ∀ i k l, P i → Jump z R x i k l → k ≤ n+1

open Classical in
noncomputable def adjust (x : ℕ → O) (f : O → ℕ → O) (P : ℕ → Prop) (i : ℕ) :=
  if P i then (j) (f (ceil (x i)) i) else x i

local notation "out" => adjust z x f P

theorem adjusted (e : P i) : out i = (j) (f (ceil (x i)) i) := if_pos e

theorem unchanged (e : ¬P i) : out i = x i := if_neg e

theorem Patch.site (h : Patch z R x n T f P) (e : P i) : Site z n T (ceil (x i)) :=
  (h.marked i e).site z h.closed

theorem Patch.low (h : Patch z R x n T f P) (e : P i) : out i < x i := by
  rw [adjusted z e]
  exact under z (h.places.inside _ (h.site z e) _).2

theorem Patch.le (h : Patch z R x n T f P) (i : ℕ) : out i ≤ x i := by
  by_cases e : P i
  · exact (h.low z e).le
  exact (unchanged z e).le

theorem Patch.strict (h : Patch z R x n T f P) (v : R.lt l i) : out l < out i := by
  have u := h.solves.1 _ _ v
  by_cases e : P i
  · rw [adjusted z e]
    rcases (upper_mono z u.le).eq_or_lt with m|m
    · have s := h.next _ _ e (.inl ⟨v,m⟩)
      rw [adjusted z s,m]
      exact Horizon.index_strict z.val ((h.places.strict _ (h.site z e) _ _).mp u)
    have a := le_margin (h.closed.contains l) m
    have t := a.trans_lt (h.places.inside _ (h.site z e) i).1
    exact ((h.le z l).trans (le_upper z _)).trans_lt (Horizon.index_strict z.val t)
  exact ((h.le z l).trans_lt u).trans_eq (unchanged z e).symm

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Patch.low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Patch.le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Patch.strict
