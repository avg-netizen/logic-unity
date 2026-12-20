import LogicUnity.CrossRepo.JointPinsWellorderWindowRemote
import LogicUnity.CrossRepo.JointPinsWellorderWindowShort

/-!
# The countable residue is invariant

Taking the order type from the start of the countable final
interval splits comparison into two parts. The base commutes
with each action, and the residue is fixed.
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

noncomputable def segmentType (a b : O) := typeLT (Set.Ico a b)

noncomputable def residue (p : O) := segmentType (base p) p

theorem base_image (p : O) : base ((j) p) = (j) (base p) :=
  (base_le ((Horizon.index_strict z.val).monotone (base_spec p).1)
    (small_image z (base_spec p).2).1).antisymm
      (((base_remote p).image z).le_base ((Horizon.index_strict z.val).monotone (base_spec p).1))

theorem residue_image (p : O) : residue ((j) p) = residue p := by
  unfold residue
  rw [base_image]
  exact (small_image z (base_spec p).2).2

theorem residue_lt (e : base p = base q) (h : p < q) : residue p < residue q := by
  unfold residue
  rw [←e]
  unfold segmentType
  by_contra! b
  obtain ⟨f⟩ := type_le_iff'.mp b
  let g (i : Set.Ico (base p) q) : Set.Ico (base p) q :=
    ⟨(f i).val,(f i).prop.1,(f i).prop.2.trans h⟩
  have t : StrictMono g := fun _ _ l => f.map_rel_iff.mpr l
  let r : Set.Ico (base p) q := ⟨p,(base_spec p).1,h⟩
  exact (f r).prop.2.not_ge (t.le_apply (x:=r))

theorem split_le (h : p ≤ q) :
    base p < base q ∨ base p = base q ∧ (residue p < residue q ∨ p = q) := by
  rcases (base_mono h).eq_or_lt with e|b
  · exact .inr ⟨e,h.eq_or_lt.elim Or.inr (fun l => .inl (residue_lt e l))⟩
  exact .inl b


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.base_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.residue_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.residue_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.split_le
