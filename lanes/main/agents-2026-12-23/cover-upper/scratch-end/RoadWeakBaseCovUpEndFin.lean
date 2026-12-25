-- DRAFT, NOT CHECKED (2026-12-24): never run in Lean; needs RoadWeakBaseCovUpEndK2 (also a draft) and lane B's RoadWeakBaseCovUpSys with `Dw`.
import RoadWeakBaseCovUpEndK2
import LogicUnity.CrossRepo.RoadWeakBaseCovUpSys

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side: the end

* `dw`: Lemma 6 of `cover-order/PROOF.md`, section 4, in the form `Dw` that `upSys` asks.
* **`ml_covc`**: RCA₀ ⊢ mlSent ⟹ covcSent.
-/

namespace LogicUnity.CrossRepo.WeakBase
open RCA0

theorem Cup.Box.dw {𝔐 : Model.{0}} [RCA0 𝔐] : Cup.Box.Dw 𝔐 := fun _ _ h _ n m => (Cup.Box.down_all _ (Cup.Box.cq_cs (.inr h)) m n).symm
theorem Uni.ml_covc : Prv RCA (mlSent ⟹ covcSent) := Uni.ml_covc_of_down fun _ _ => Cup.Box.dw

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.ml_covc
