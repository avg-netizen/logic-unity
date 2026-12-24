import LogicUnity.CrossRepo.RoadWeakBaseFosCan
namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
/-- One formula for the order of sources, in every model of RCA₀. -/
theorem sLt_one : ∃ φ : Fml Tm 2 0, ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (p q : 𝔐.N), Sat φ ![p, q] ![] ↔ sLt p q := ⟨dsLt.φ, fun 𝔐 _ p q => dsLt.sat 𝔐 ![p, q] ![]⟩
/-- One formula for the graph of the canonical form. -/
theorem can_one : ∃ φ : Fml Tm 2 0, ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (y p : 𝔐.N), Sat φ ![y, p] ![] ↔ y = can p := ⟨dcan.d.φ, fun 𝔐 _ y p => dcan.d.sat 𝔐 ![y, p] ![]⟩
theorem sh_one : ∃ φ : Fml Tm 2 0, ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (y p : 𝔐.N), Sat φ ![y, p] ![] ↔ y = sh p := ⟨dsh.d.φ, fun 𝔐 _ y p => dsh.d.sat 𝔐 ![y, p] ![]⟩
#print axioms sLt_one
#print axioms can_one
#print axioms sh_one
#print axioms dcE
#print axioms dnth
#print axioms dmns
#print axioms ddigs
#print axioms dmov
#print axioms dldg
end LogicUnity.CrossRepo.WeakBase.Uni
