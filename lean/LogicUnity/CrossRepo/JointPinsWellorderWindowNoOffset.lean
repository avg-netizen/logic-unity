import LogicUnity.CrossRepo.JointPinsWellorderWindowInside

/-!
# No solution by small offsets

An exact subsystem at a minimal nonimage coordinate admits no
ground assignment small enough to fit in its final intervals.
This condition permits varying the bound with the vertex.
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

variable {g y : ℕ → Set.Iio o}

theorem Region.inside (h : Region z R x P T) (m : Accept z R x P g)
    (t : ∀ i, P i → Fits T (ceil (x i)) (g i)) :
    ∃ y, Inside z R x P T y := by
  have v (i) : ∃ a, P i → First T (ceil (x i)) (g i) a := by
    by_cases b : P i
    · obtain ⟨a,w⟩ := (t i b).first
      exact ⟨a,fun _ => w⟩
    exact ⟨g i,fun e => (b e).elim⟩
  choose y w using v
  refine ⟨y,h,⟨?_,?_⟩,fun i b => (w i b).inside⟩
  · intro i l b r e
    have u := w l (h.next _ _ b (.inl ⟨r,e⟩))
    rw [e] at u
    exact u.strict (w _ b) (m.strict _ _ b r e)
  intro i k l b r e
  have u := w l (h.next _ _ b (.inr ⟨k,r,e⟩))
  exact (w _ b).weak z u h.closed e (m.weak _ _ _ b r e)

theorem Region.no_offset (h : Region z R x P T) (e : P i)
    (u : ∀ y, R.Solves TailAct y → x i ≤ y i)
    (m : Accept z R x P g) (t : ∀ l, P l → Fits T (ceil (x l)) (g l)) : False := by
  obtain ⟨_,b⟩ := h.inside z m t
  exact (b.less z e).not_ge (u _ (b.solution z))

theorem region (m : R.Solves TailAct x) (v : Gap z (x i) (ceil (x i))) (t : Closed z x T) :
    Region z R x (Reach z R x i) T :=
  ⟨m,fun _ h => along_gap z h m v,fun _ _ e b => e.tail b,t⟩

theorem oversized (m : R.Solves TailAct x) (v : Gap z (x i) (ceil (x i)))
    (u : ∀ y, R.Solves TailAct y → x i ≤ y i) (t : Closed z x T)
    (h : Accept z R x (Reach z R x i) g) :
    ∃ l, Reach z R x i l ∧ ¬ Fits T (ceil (x l)) (g l) := by
  by_contra! b
  exact (region z m v t).no_offset z .refl u h b


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Region.no_offset
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.oversized
