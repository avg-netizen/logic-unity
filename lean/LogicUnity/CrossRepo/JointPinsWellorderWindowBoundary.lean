import LogicUnity.CrossRepo.JointPinsWellorderWindowSharp

/-!
# A lower boundary for any solution on an exact region

A ground assignment above the compatible lower endpoints forces
each selected minimum to have its ground ceiling as a lower
bound. No common upper bound is required at the other vertices.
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

variable {y g : ℕ → Set.Iio o} {r : ℕ → Ordinal.{0}}

structure Boundary (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (T : Set O) (g : ℕ → O) :
    Prop extends Region z R x P T, Accept z R x P g where
  above : ∀ i, P i → margin T (ceil (x i)) < g i

local notation "changed" => clip z x g P

theorem Boundary.solution (h : Boundary z R x P T g) : R.Solves TailAct changed := by
  constructor
  · intro l i t
    have u := h.solves.1 _ _ t
    have v := (clip_le z x g P l).trans_lt u
    by_cases e : P i
    · rw [show changed i = min (x i) ((j) (g i)) from if_pos e]
      refine lt_min v ?_
      rcases (upper_mono z u.le).eq_or_lt with w|w
      · exact (clip_sample z (h.next _ _ e (.inl ⟨t,w⟩))).trans_lt
          (Horizon.index_strict z.val (h.strict _ _ e t w))
      have a := (le_margin (h.closed.contains l) w).trans_lt (h.above _ e)
      exact ((clip_le z x g P l).trans (le_upper z _)).trans_lt (Horizon.index_strict z.val a)
    exact v.trans_eq (show changed i = x i from if_neg e).symm
  intro k i l t
  have u : x l ≤ (U) (k+1) (x i) := h.solves.2 _ _ _ t
  have v := (clip_le z x g P l).trans u
  change changed l ≤ (U) (k+1) (changed i)
  by_cases e : P i
  · have w : (U) (k+1) (changed i) = min ((U) (k+1) (x i)) ((U) (k+1) ((j) (g i))) := by
      rw [show changed i = min (x i) ((j) (g i)) from if_pos e]
      exact ((A).act_strictMono (D (k+1))).monotone.map_min
    rw [w,shift_constant]
    refine le_min v ?_
    rcases lands z (h.gap i e) u with b|⟨_,b⟩
    · have a := (h.closed.reach z b).trans
        (((A).act_strictMono (D k)).monotone (h.above _ e).le)
      exact ((clip_le z x g P l).trans (le_upper z _)).trans
        ((Horizon.index_strict z.val).monotone a)
    exact (clip_sample z (h.next _ _ e (.inr ⟨k,t,b⟩))).trans
      ((Horizon.index_strict z.val).monotone (h.weak _ _ _ e t b))
  rw [show changed i = x i from if_neg e]
  exact v

theorem Boundary.lower (h : Boundary z R x P T g) (e : P i)
    (u : ∀ y, R.Solves TailAct y → x i ≤ y i) : ceil (x i) ≤ g i :=
  upper_le z ((u _ (h.solution z)).trans (clip_sample z e))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Boundary.solution
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Boundary.lower
