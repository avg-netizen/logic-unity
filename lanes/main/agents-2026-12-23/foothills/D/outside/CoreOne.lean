import RunN
import LogicUnity.CrossRepo.RoadCompensOnePlainProof

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The core of R₁⁺ has order type |Π¹₁-CA₀|, the core of R₂⁺ has order type |Π¹₂-CA₀|.** The first comes from the comparison with the matrices of two rows (`CompensOne.sameTypes` in our library and
`pto_matrices`), not from a count by reflection; the second is `core_two_pto`. -/
namespace QiOutside

open LogicUnity.Strength (HasType MatLt)
open LogicUnity.OrderThree (Core)

/-- **The order type of the core of R₁⁺ is the ordinal of Π¹₁-CA₀.** -/
theorem core_one_pto : HasType (fun x y : Core 1 true => x < y) (BMSBounds.pto 1) := by
  obtain ⟨σ, hσ, -⟩ := LogicUnity.CompensOne.oneInfUnique
  obtain ⟨h1, -, h3⟩ := LogicUnity.CompensOne.sameTypes σ hσ
  exact LogicUnity.Strength.hasType_unique h3 (pto_matrices 1) ▸ h1
/-- Wilken's ordinal 1^∞ is the ordinal of Π¹₁-CA₀. -/
theorem oneInf_pto : LogicUnity.Strength.IsOneInf (BMSBounds.pto 1) := by
  obtain ⟨σ, hσ, -⟩ := LogicUnity.CompensOne.oneInfUnique
  exact LogicUnity.Strength.hasType_unique (LogicUnity.CompensOne.sameTypes σ hσ).2.2 (pto_matrices 1) ▸ hσ
/-- The core of R₂, without addition, has the same type. -/
theorem core_pure_two_pto : HasType (fun x y : Core 2 false => x < y) (BMSBounds.pto 1) := (LogicUnity.CompensOne.sameTypes _ oneInf_pto).2.1
/-- **Orders 1 and 2 together.** -/
theorem cores_pto : HasType (fun x y : Core 1 true => x < y) (BMSBounds.pto 1) ∧ HasType (fun x y : Core 2 true => x < y) (BMSBounds.pto 2) := ⟨core_one_pto, core_two_pto⟩

#print axioms cores_pto
#print axioms oneInf_pto
#print axioms core_pure_two_pto
end QiOutside
