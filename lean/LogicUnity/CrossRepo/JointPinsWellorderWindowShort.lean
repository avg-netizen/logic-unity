import LogicUnity.CrossRepo.JointPinsWellorderWindowFiber

/-!
# Exact copies of all countable intervals

If the ground interval is countable then every point of the
image interval is the image of a unique point. This uses only
the countable choice of a single sampled value.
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

theorem small_preimage (c : (Set.Ico a b).Countable) (h : p ∈ Set.Ico ((j) a) ((j) b)) :
    ∃ v : Set.Ico a b, (j) v.val = p := by
  letI : Countable (Set.Ico a b) := c.to_subtype
  have t : Seed z p (fun x => ∃ v : Set.Ico a b, x = v.val) := by
    refine ((seed_below z h.2).both z (seed_order z p a)).mono z ?_
    exact fun x v => ⟨⟨x,le_of_not_gt (fun e => h.1.not_gt (v.2.1.mp e)),v.1⟩,rfl⟩
  obtain ⟨v,u⟩ := Seed.pick z (fun v : Set.Ico a b => fun x => x = v.val) t
  obtain ⟨_,e,l⟩ := (u.both z (seed_order z p v.val)).witness z
  exact ⟨v,le_antisymm (le_of_not_gt (fun m => e.not_lt (l.1.mpr m)))
    (le_of_not_gt (fun m => e.symm.not_lt (l.2.mpr m)))⟩

theorem small_image (c : (Set.Ico a b).Countable) :
    (Set.Ico ((j) a) ((j) b)).Countable ∧
    typeLT (Set.Ico ((j) a) ((j) b)) = typeLT (Set.Ico a b) := by
  have t : ∀ p : Set.Ico ((j) a) ((j) b), ∃ v : Set.Ico a b, (j) v.val = p.val :=
    fun p => small_preimage z c p.prop
  choose f r using t
  have h : StrictMono f := by
    intro p q m
    change (f p).val < (f q).val
    rw [← (Horizon.index_strict z.val).lt_iff_lt,r,r]
    exact m
  letI : Countable (Set.Ico a b) := c.to_subtype
  haveI := h.injective.countable
  refine ⟨Set.countable_coe_iff.mp inferInstance,le_antisymm ?_ ?_⟩
  · exact type_le_iff'.mpr ⟨(OrderEmbedding.ofStrictMono f h).ltEmbedding⟩
  let e := fun v : Set.Ico a b =>
    (⟨(j) v.val,(Horizon.index_strict z.val).monotone v.prop.1,
      Horizon.index_strict z.val v.prop.2⟩ : Set.Ico ((j) a) ((j) b))
  exact type_le_iff'.mpr ⟨(OrderEmbedding.ofStrictMono e
    (fun _ _ m => Horizon.index_strict z.val m)).ltEmbedding⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.small_preimage
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.small_image
