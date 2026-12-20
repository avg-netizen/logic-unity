import LogicUnity.CrossRepo.JointPinsWellorderWindowRealize

/-!
# Local lowering from a generated upper assignment

The upper assignment need only preserve the comparisons along
exact dependencies. The common lower endpoints protect every
other comparison. Clipping each sample by the old value keeps
incoming edges intact.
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

theorem Step.gap (h : Step z R x i l) (m : R.Solves TailAct x)
    (u : Gap z (x i) (ceil (x i))) : Gap z (x l) (ceil (x l)) := by
  rcases h with ⟨e,s⟩ | ⟨k,e,t⟩
  · exact upper_gap z (s.symm ▸ ((m.1 _ _ e).trans u.top))
  rcases lands z u (k:=k) (m.2 k i l e) with b|r
  · exact (((t.image z).1 _ b).not_ge (le_inverse z _ _)).elim
  exact r.1

theorem along_gap (h : Reach z R x i l) (m : R.Solves TailAct x)
    (u : Gap z (x i) (ceil (x i))) : Gap z (x l) (ceil (x l)) := by
  induction h with
  | refl => exact u
  | tail _ t ih => exact t.gap z m ih

structure Local (R : Bounds.Problem) (x y : ℕ → O) (P : ℕ → Prop) : Prop where
  solves : R.Solves TailAct x
  gap : ∀ i, P i → Gap z (x i) (ceil (x i))
  next : ∀ i l, P i → Step z R x i l → P l
  le : ∀ i, x i ≤ y i
  strict : ∀ i l, P i → R.lt l i → ceil (x l) = ceil (x i) → y l < y i
  weak : ∀ i k l, P i → R.move k i l → ExactCut z (ceil (x i)) (some k) (ceil (x l)) →
    y l ≤ (U) (k+1) (y i)

structure Clamp (R : Bounds.Problem) (x y : ℕ → O) (P : ℕ → Prop)
    (T : Set O) (g : ℕ → O) : Prop extends Local z R x y P where
  closed : Closed z x T
  realizes : Realizes z x y T g

open Classical in
noncomputable def clip (x g : ℕ → O) (P : ℕ → Prop) (i : ℕ) :=
  if P i then min (x i) ((j) (g i)) else x i

local notation "clampAt" => clip z x g P

theorem clip_le (x g : ℕ → O) (P : ℕ → Prop) (i : ℕ) : clip z x g P i ≤ x i := by
  unfold clip
  split
  · exact min_le_left _ _
  exact le_rfl

theorem clip_sample (e : P i) : clampAt i ≤ (j) (g i) := by
  rw [clip,if_pos e]
  exact min_le_right _ _

theorem Clamp.floor (h : Clamp z R x y P T g) (e : P i) :
    low (ceil (x i)) < g i := by
  have r := margin_lt z (h.gap i e) h.closed.small
  exact h.realizes.above _ ((under z r).trans_le (h.le _))

theorem Clamp.lt (h : Clamp z R x y P T g) (e : P i) (w : y i < (j) (ceil (x i))) :
    clampAt i < x i := (clip_sample z e).trans_lt (under z (h.realizes.below _ w))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Step.gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.along_gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Clamp.floor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Clamp.lt
