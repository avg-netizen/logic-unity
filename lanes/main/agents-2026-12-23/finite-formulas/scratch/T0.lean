import LogicUnity.CrossRepo.RoadWeakBaseDrvCmp
import LogicUnity.CrossRepo.RoadWeakBaseSynExt
import LogicUnity.CrossRepo.RoadWeakBaseTapLegal
namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase
theorem rca_prv' {φ : Sentence} (h : ∀ 𝔐 : Model.{0}, RCA0 𝔐 → Tru 𝔐 φ) : Prv RCA φ := prv_iff.{0}.mpr fun 𝔐 m => h 𝔐 (rca_iff.mp m)
#print axioms rca_prv'
end LogicUnity.CrossRepo.WeakBase.Syn
