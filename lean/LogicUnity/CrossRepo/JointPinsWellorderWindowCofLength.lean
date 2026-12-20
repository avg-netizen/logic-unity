import LogicUnity.CrossRepo.JointPinsWellorderWindowCof

/-!
# The length of the shortest cofinal list commutes with images

Consequently continuity at a cut forces the length of its
shortest cofinal list to be fixed. On the rank these fixed
lengths lie strictly below the critical point.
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
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

noncomputable def breadth (b : O) :=
  wellFounded_lt.min {a | ListsBelow a b} ⟨b,id,fun x h => ⟨x,h,le_rfl,h⟩⟩

theorem breadth_spec (b : O) : ListsBelow (breadth b) b :=
  wellFounded_lt.min_mem {a | ListsBelow a b} _

theorem breadth_le (h : ListsBelow a b) : breadth b ≤ a :=
  wellFounded_lt.min_le (show a ∈ {s | ListsBelow s b} from h)

def LowerCode (L : Universe o) (a b : Space o) :=
  ∀ t, belongs L t → objMem t a → ¬CofCode L t b

theorem lowerCode_form {I J : Type} (l : J) (a b : I) :
    Form (o:=o) (fun v L => LowerCode (L l) (v a) (v b)) := by
  unfold LowerCode
  apply Form.allObj
  apply Form.imp (Form.hold _ _)
  apply Form.imp (Form.member _ _)
  exact Form.neg (cofCode_form _ _ _)

include ho in
theorem lower_iff (a b : O) :
    a ≤ breadth b ↔ LowerCode (hierarchy o) (levels o a) (levels o b) := by
  constructor
  · intro t x l m h
    obtain ⟨v,rfl⟩ := in_hierarchy.mp l
    exact (level_lt.mp m).not_ge (t.trans
      (breadth_le ((lists_iff (ho:=ho) _ _).mpr h)))
  intro t
  by_contra! m
  exact t _ (in_hierarchy.mpr ⟨_,rfl⟩) (level_lt.mpr m)
    ((lists_iff (ho:=ho) _ _).mp (breadth_spec _))

theorem breadth_image (b : O) : breadth ((j) b) = (j) (breadth b) := by
  have u := (Strong.form z.prop (cofCode_form () (0 : Fin 2) 1)
    ![levels o (breadth b),levels o b]).mp
      ((lists_iff (ho:=ho) _ _).mp (breadth_spec _))
  have v := (Strong.form z.prop (lowerCode_form () (0 : Fin 2) 1)
    ![levels o (breadth b),levels o b]).mp
      ((lower_iff (ho:=ho) _ _).mp le_rfl)
  have e (p : O) : levels o ((j) p) = z.val.val (levels o p) := point_index z.val p
  apply le_antisymm
  · apply breadth_le
    apply (lists_iff (ho:=ho) _ _).mpr
    rw [e,e]
    exact u
  apply (lower_iff (ho:=ho) _ _).mpr
  rw [e,e]
  exact v


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.breadth_spec
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lower_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.breadth_image
