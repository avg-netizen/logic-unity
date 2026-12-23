import LogicUnity.CrossRepo.DotRecoverFullFiniteAgeScalar
import Mathlib.SetTheory.Ordinal.Arithmetic

namespace LogicUnity.CrossRepo.DotRecoverFullOrdinalCap
open Ordinal
universe u

/-- Every closed ordinal interval is a complete linear order:
take the least upper bound using well-foundedness. This avoids
any assumption that the ambient ordinal universe has a top. -/
noncomputable instance capComplete (b : Ordinal.{u}) : CompleteLinearOrder (Set.Iic b) := by
  letI : SupSet (Set.Iic b) := ⟨fun s=>WellFounded.min wellFounded_lt (upperBounds s)
    ⟨⟨b,show b≤b from le_rfl⟩,fun x _=>x.prop⟩⟩
  let L : CompleteLattice (Set.Iic b) := completeLatticeOfSup _ (by
    intro s
    refine ⟨WellFounded.min_mem wellFounded_lt _ _,fun x H=>?_⟩
    exact le_of_not_gt (fun E=>WellFounded.not_lt_min wellFounded_lt _ H E))
  let O : LinearOrder (Set.Iic b) := inferInstance
  letI : BoundedOrder (Set.Iic b) := L.toBoundedOrder
  let H : BiheytingAlgebra (Set.Iic b) := LinearOrder.toBiheytingAlgebra _
  exact { H,L,O with }

theorem top_value (b : Ordinal.{u}) : (⊤ : Set.Iic b).val=b := by
  let t : Set.Iic b := ⟨b,show b≤b from le_rfl⟩
  have L : (⊤ : Set.Iic b)≤t := show (⊤ : Set.Iic b).val≤b from (⊤ : Set.Iic b).prop
  have E : (⊤ : Set.Iic b)=t := le_antisymm L (show t≤⊤ from le_top)
  exact congrArg Subtype.val E

theorem bot_value (b : Ordinal.{u}) : (⊥ : Set.Iic b).val=0 := by
  let t : Set.Iic b := ⟨0,show (0:Ordinal.{u})≤b from zero_le⟩
  have L : t≤(⊥ : Set.Iic b) := show (0:Ordinal.{u})≤(⊥ : Set.Iic b).val from zero_le
  have E : (⊥ : Set.Iic b)=t := le_antisymm (show (⊥ : Set.Iic b)≤t from bot_le) L
  exact congrArg Subtype.val E

theorem top_pos {b : Ordinal.{u}} (H : 0<b) : (⊥ : Set.Iic b)<⊤ := by
  change (⊥ : Set.Iic b).val<(⊤ : Set.Iic b).val
  rwa [top_value,bot_value]

theorem below_top {b : Ordinal.{u}} (x : Set.Iic b) : x<⊤↔x.val<b := by
  change x.val<(⊤:Set.Iic b).val↔_
  rw [top_value]

#print axioms capComplete
#print axioms top_value
#print axioms bot_value
end LogicUnity.CrossRepo.DotRecoverFullOrdinalCap
