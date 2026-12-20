import LogicUnity.CrossRepo.JointPinsWellorderHeightCriterion

/-!
# Realizing sampled comparisons in one countable well-order

Each coordinate may depend on a different seed. No bound on all
seeds is assumed. A well-founded sampled relation admits exact
comparison ranks, and hence a common countable linear realization.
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


universe v
variable {β : Type v} [LinearOrder β]
variable {ι : Type*} {p q : Set.Iio o}
variable {x : ι → Set.Iio o} {f : ι → Set.Iio o → β}
open Terms

def Before (x : ι → O) (f : ι → O → β) (i k : ι) :=
  Pair z (x i) (x k) (fun a b => f i a < f k b)

theorem Preserves.before (h : Preserves z β) (x : ι → O) (f : ι → O → β) :
    WellFounded (Before z x f) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨a,m⟩
  exact h (f ∘ a) (x ∘ a) (fun i => Pair.reverse z (m i))

theorem Before.lower {i k r : ι} (s : Before z x f r i) (t : ¬ Before z x f k i) :
    Before z x f r k := by
  have u : ¬ Pair z (x k) (x i) (fun a b => f k a < f i b) := t
  exact Pair.compose z s (Pair.reverse z (pair_not z u))
    (fun _ _ _ a b => a.trans_le (le_of_not_gt b))

theorem Before.realize [Countable ι] (h : WellFounded (Before z x f)) :
    ∃ (Y : Type) (_ : LinearOrder Y) (_ : WellFoundedLT Y) (_ : Countable Y)
      (v : ι → Y), ∀ i k, v i < v k ↔ Before z x f i k := by
  letI : IsWellFounded ι (Before z x f) := ⟨h⟩
  let r := IsWellFounded.rank (Before z x f)
  have t (i k : ι) : r i < r k ↔ Before z x f i k := by
    refine ⟨fun s => ?_, IsWellFounded.rank_lt_of_rel⟩
    by_contra m
    apply s.not_ge
    rw [show r k = _ from IsWellFounded.rank_eq _ k]
    exact Ordinal.iSup_le fun a =>
      succ_le_iff.mpr (IsWellFounded.rank_lt_of_rel (a.prop.lower z m))
  let S := Set.range r
  letI : Countable S := (Set.countable_range r).to_subtype
  let Y := Shrink.{0} S
  let w := (equivShrink.{0} S).symm
  letI : LinearOrder Y := LinearOrder.lift' w w.injective
  have k : StrictMono (fun y : Y => (w y).val) := fun _ _ l => l
  let g := fun i => w.symm (⟨r i,i,rfl⟩ : S)
  refine ⟨Y,inferInstance,k.wellFoundedLT,w.injective.countable,g,?_⟩
  intro i l
  rw [← k.lt_iff_lt]
  simp only [g,Equiv.apply_symm_apply,t]

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Preserves.before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Before.realize
