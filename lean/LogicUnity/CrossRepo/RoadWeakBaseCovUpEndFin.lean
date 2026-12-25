import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndK2
import LogicUnity.CrossRepo.RoadWeakBaseCovUpSys

/-!
# WEAK BASE, the well-order for the covering of the canonical codes: both directions over RCA₀

* `dw`: Lemma 6 of `cover-order/PROOF.md`, section 4, in the form `Dw` that `upSys` asks.
* **`ml_covc`**: RCA₀ ⊢ mlSent ⟹ covcSent: if no sequence in M_ℓ descends, then each sequence of canonical codes has a good pair under covering.
* **`covc_iff_ml`**: with `covc_ml`: RCA₀ ⊢ covcSent ⟺ mlSent.
-/

namespace LogicUnity.CrossRepo.WeakBase
open RCA0 Syn

theorem Cup.Box.dw {𝔐 : Model.{0}} [RCA0 𝔐] : Cup.Box.Dw 𝔐 := fun _ _ h _ n m => (Cup.Box.down_all _ (Cup.Box.cq_cs (.inr h)) m n).symm
/-- **RCA₀ derives: if no sequence in M_ℓ descends, then each sequence of canonical codes has a good pair under covering.** -/
theorem Uni.ml_covc : Prv RCA (Uni.mlSent ⟹ Uni.covcSent) := Uni.ml_covc_of_down fun _ _ => Cup.Box.dw
/-- **RCA₀ derives that the two are equivalent.** -/
theorem Uni.covc_iff_ml : Prv RCA (Uni.covcSent ⟺ Uni.mlSent) := prv_iff.{0}.mpr fun 𝔐 M =>
  sat_iff.mpr ⟨sat_imp.mp (prv_iff.{0}.mp Uni.covc_ml 𝔐 M), sat_imp.mp (prv_iff.{0}.mp Uni.ml_covc 𝔐 M)⟩

end LogicUnity.CrossRepo.WeakBase
