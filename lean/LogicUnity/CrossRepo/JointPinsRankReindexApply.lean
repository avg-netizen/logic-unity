import LogicUnity.CrossRepo.JointPinsRankReindexCut

/-!
# Application respects a moved restriction

Agreement between right operands through a cut yields agreement
of the applications through the image cut. An extra left factor has
no effect on objects that it fixes together with their images.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Reindex
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
variable {ho : IsSuccPrelimit o} {l r : List ℕ} {a b i k n : ℕ} {f g : ℕ → ℕ}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o

theorem apply_equal {u v : Ar} {d : O} (e : EqualBelow d u v) (w : Ar) :
    EqualBelow ((A).act w d) ((A).app w u) ((A).app w v) := by
  obtain ⟨c,r⟩ := Horizon.code u.val d
  have s : (horizon ho).Represents d c v.val.val :=
    fun x h => (r x h).trans (e x h)
  intro x m
  exact (represented w.val u.val _ _ r x m).symm.trans (represented w.val v.val _ _ s x m)

theorem apply_fixed (e u : Ar) {x : Space o} (h : e.val.val x = x)
    (k : e.val.val (u.val.val x) = u.val.val x) :
    ((A).app e u).val.val x = u.val.val x := by
  have a := (represented e.val u.val).intertwine x
  rw [h,k] at a
  exact a

theorem apply_remainder (h : StrictMono f) (u : f ≠ id)
    (p : ∀ i < n, f i = i) (q : ∀ i < g n, f i = i)
    (l : StrictMono g) (v : g ≠ id) :
    EqualBelow (κ n) ((A).app (arrow z h u) (arrow z l v)) (arrow z l v) := by
  intro x m
  exact apply_fixed _ _ (arrow_fixes z h u p m) (arrow_fixes z h u q (mem z l m))

variable {g' j : ℕ → ℕ}

theorem apply_through (h : StrictMono f) (u : f ≠ id)
    (l : StrictMono g) (v : g ≠ id) (k : StrictMono g') (w : g' ≠ id)
    (e : ∀ i < n, g i = g' i) :
    EqualBelow (κ (f n)) ((A).app (arrow z h u) (arrow z l v))
      ((A).app (arrow z h u) (arrow z k w)) := by
  rw [←arrow_act z h u]
  exact apply_equal ((arrow_agree z l v k w n).mpr e) _

theorem removal (h : StrictMono f) (u : f ≠ id)
    (l : StrictMono g) (v : g ≠ id) (k : StrictMono g') (w : g' ≠ id)
    (t : StrictMono j) (r : j ≠ id) (e : f = g ∘ g')
    (p : ∀ i < j n, g' i = i) :
    EqualBelow (κ (g n)) ((A).app (arrow z h u) (arrow z t r))
      ((A).app (arrow z l v) (arrow z t r)) := by
  subst f
  rw [←arrow_comp z l v k w, (universeLaws ho).left,←arrow_act z l v]
  exact apply_equal (apply_remainder z k w
    (fun i b => p i (b.trans_le t.le_apply)) p t r) _


end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.apply_equal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.apply_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.apply_remainder
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.apply_through
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.removal
