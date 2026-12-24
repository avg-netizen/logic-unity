import Again
import LogicUnity.CrossRepo.RoadWeakBaseKrsMain

universe u
namespace LogicUnity.CrossRepo.WeakBase
open Syn Kru Uni RCA0
/-- The sentence `ktlSent` says KT_ℓ(3) with the printed clauses of Definition 1.5, as C wrote them from the page. -/
theorem ktl_again (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ktlSent ↔ AuditKru.Again 𝔐 three := (tru_ktlSent 𝔐).trans (AuditKru.again_iff three)

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.ktl_again
