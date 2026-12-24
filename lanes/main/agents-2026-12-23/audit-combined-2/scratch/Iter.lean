import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeas
import LogicUnity.CrossRepo.RoadWeakBaseModel
import Mathlib.Order.CountableDenseLinearOrder

/-! Audit, scratch. 1. Along the rationals each structure is an iterate of itself, by the definition `IsIterate`.
-/

namespace AuditTwo
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PlainMeas
universe u v

theorem no_cov (a b : WithTop ℚ) : ¬ a ⋖ b := fun h => (not_covBy h).elim

theorem no_min (a : WithTop ℚ) : ¬ IsMin a := not_isMin a

/-- The constant system. -/
def const (S₀ : Str.{v}) : System S₀ (WithTop ℚ) := ⟨fun _ => S₀, fun _ x => x, fun _ x => x⟩

theorem trivial_iterate (S₀ : Str.{v}) (K₀ : S₀.M) : IsIterate K₀ ℚ S₀ (fun x => x) := by
  refine ⟨const S₀, ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun a h => (no_min a h).elim, fun h => (no_cov _ _ h).elim, ?_, ?_, ?_, ?_⟩,
    fun x => x, ⟨Function.bijective_id, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩, fun _ => rfl⟩
  · intro b hb z
    obtain ⟨a, ha⟩ := not_isMin_iff.mp hb.1
    exact ⟨a, ha, z, rfl⟩
  · exact fun b _ a h x y => ⟨fun e => ⟨a, le_rfl, h, e⟩, fun ⟨_, _, _, e⟩ => e⟩
  · exact fun b _ a h x y => ⟨fun e => ⟨a, le_rfl, h, e⟩, fun ⟨_, _, _, e⟩ => e⟩
  · exact fun b _ a h x => ⟨fun e => ⟨a, le_rfl, h, e⟩, fun ⟨_, _, _, e⟩ => e⟩

end AuditTwo
#print axioms AuditTwo.trivial_iterate
