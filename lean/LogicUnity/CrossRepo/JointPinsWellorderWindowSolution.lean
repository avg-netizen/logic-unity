import LogicUnity.CrossRepo.JointPinsWellorderWindowClamp

/-!
# An exact-cut patch contradicts a least solution

On selected vertices take the minimum of the original value and
the sampled value mapped by J. Weak and strict constraints are
each closed under this minimum.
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

local notation "allows" => Bounds.Problem.Permits
variable {y g : ℕ → Set.Iio o}

local notation "clampAt" => clip z x g P

theorem Clamp.solves_strict (h : Clamp z R x y P T g) (t : R.lt l i) : clampAt l < clampAt i := by
  have u := h.solves.1 _ _ t
  have v := (clip_le z x g P l).trans_lt u
  by_cases e : P i
  · rw [show clampAt i = min (x i) ((j) (g i)) from if_pos e]
    refine lt_min v ?_
    rcases (upper_mono z u.le).eq_or_lt with w|w
    · have r := h.next _ _ e (.inl ⟨t,w⟩)
      exact (clip_sample z r).trans_lt (Horizon.index_strict z.val
        (h.realizes.strict _ _ (h.strict i l e t w)))
    have a := (le_margin (h.closed.contains l) w).trans_lt (h.floor z e)
    exact ((clip_le z x g P l).trans (le_upper z _)).trans_lt (Horizon.index_strict z.val a)
  exact v.trans_eq (show clampAt i = x i from if_neg e).symm

theorem Clamp.solves_weak (h : Clamp z R x y P T g) (t : R.move k i l) :
    clampAt l ≤ (U) (k+1) (clampAt i) := by
  have u : x l ≤ (U) (k+1) (x i) := h.solves.2 _ _ _ t
  have v := (clip_le z x g P l).trans u
  by_cases e : P i
  · have w : (U) (k+1) (clampAt i) = min ((U) (k+1) (x i)) ((U) (k+1) ((j) (g i))) := by
      rw [show clampAt i = min (x i) ((j) (g i)) from if_pos e]
      exact ((A).act_strictMono (D (k+1))).monotone.map_min
    rw [w,shift_constant]
    refine le_min v ?_
    rcases lands z (h.gap i e) u with w|⟨_,w⟩
    · have a := (h.closed.reach z w).trans
        (((A).act_strictMono (D k)).monotone (h.floor z e).le)
      exact ((clip_le z x g P l).trans (le_upper z _)).trans
        ((Horizon.index_strict z.val).monotone a)
    have r := h.next _ _ e (.inr ⟨k,t,w⟩)
    exact (clip_sample z r).trans ((Horizon.index_strict z.val).monotone
      (h.realizes.weak _ k _ (h.weak i k l e t w)))
  rw [show clampAt i = x i from if_neg e]
  exact v

theorem Clamp.solution (h : Clamp z R x y P T g) : R.Solves TailAct clampAt :=
  ⟨fun _ _ => h.solves_strict z,fun _ _ _ => h.solves_weak z⟩

theorem Local.upper (h : Local z R x y P) (e : P i) (w : ∀ l, FromBelow z d (y l))
    (u : ∀ g, R.Solves TailAct g → x i ≤ g i) :
    (j) (ceil (x i)) ≤ y i := by
  obtain ⟨T,m⟩ := close z x
  obtain ⟨g,v⟩ := realize z x T w
  have a : Clamp z R x y P T g := ⟨h,m,v⟩
  exact le_of_not_gt fun l => (a.lt z e l).not_ge (u _ (a.solution z))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Clamp.solution
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Local.upper
