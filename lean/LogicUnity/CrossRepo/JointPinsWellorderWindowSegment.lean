import LogicUnity.CrossRepo.JointPinsWellorderWindowMissing

/-!
# Alternating strict omissions and active moves at exact cuts

One finite path first crosses a strict edge missing a prescribed
collection of seeds and then an active move of a prescribed
minimum label. Both the ceilings and the widths persist.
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

variable {w s : ℕ}

noncomputable def threshold (n : ℕ) (p : O) := max ((j) (κ (n+2))) ((j) (ceil p))

structure Segment (R : Bounds.Problem) (x : ℕ → O) (n : ℕ) (i w k s : ℕ) : Prop where
  label : n+1 < k
  active : Jump z R x w k s
  path : ∃ l t, Reach z R x i l ∧ Missing z R x (threshold z n (x i)) l t ∧ Reach z R x t w

theorem Segment.reach (h : Segment z R x n i w k s) : Reach z R x i s := by
  obtain ⟨_,_,a,b,c⟩ := h.path
  exact ((a.tail (b.step z)).trans c).tail (h.active.step z)

theorem Segment.wide (h : Segment z R x n i w k s) (m : R.Solves TailAct x) :
    Marked z n (x w) ∧ Marked z n (x s) := by
  obtain ⟨_,t,_,b,c⟩ := h.path
  have t' := (generated_or_marked z n (x t)).resolve_left
    ((b.down z (le_max_left ..)).independent z m)
  have r := along_marked z c m t'
  exact ⟨r,(h.active.step z).marked z m r⟩

theorem Segment.high (h : Segment z R x n i w k s) (m : R.Solves TailAct x) :
    (j) (ceil (x i)) < x w ∧ κ (k+1) < x s := by
  obtain ⟨_,t,_,b,c⟩ := h.path
  have u : (j) (ceil (x i)) < x t := lt_of_not_ge fun p =>
    (b.down z (le_max_right ..)).independent z m ⟨_,p,Generates.refl z _⟩
  have v : ceil (x i) < ceil (x t) := (Horizon.index_strict z.val).lt_iff_lt.mp
    (u.trans_le (le_upper z _))
  exact ⟨under z (v.trans_le (along_upper z c)),(h.active.large z m).trans_lt h.active.2.2⟩

theorem next_segment (m : R.Solves TailAct x) (t : Gap z (x i) (ceil (x i)))
    (u : ∀ y, R.Solves TailAct y → ∀ l, x l ≤ y l) (n : ℕ) :
    ∃ w k s, Segment z R x n i w k s := by
  obtain ⟨l,v,a,b⟩ := find_missing z m t (fun _ g => u _ g i) (threshold z n (x i))
  have r := (generated_or_marked z n (x v)).resolve_left
    ((b.down z (le_max_left ..)).independent z m)
  obtain ⟨w,k,s,c,d,e⟩ := find_jump z m r (fun _ g => u _ g v)
  exact ⟨w,k,s,d,e,l,v,a,b,c⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Segment.wide
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Segment.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.next_segment
