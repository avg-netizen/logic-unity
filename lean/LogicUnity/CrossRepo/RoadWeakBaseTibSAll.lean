import LogicUnity.CrossRepo.RoadWeakBaseTibSSen
import LogicUnity.CrossRepo.RoadWeakBaseUnpTcCod

/-!
# WEAK BASE: the finite forms, for the theory whose axioms speak of the canonical codes only

* **`tdx_finite`**: `TDx` (ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed canonical code, `RoadWeakBaseUnpTcCod`) derives none of the finite forms `ftmSent`, `fndSent`, `flmArSent`. From `tcx_finite` and `tdx_tcx`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ras.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

/-- **ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed canonical code derives none of the three finite forms.** -/
theorem tdx_finite : ¬ Prv Unp.TDx Ftm.ftmSent ∧ ¬ Prv Unp.TDx Feq.fndSent ∧ ¬ Prv Unp.TDx Fnl.flmArSent :=
  ⟨fun p => tcx_finite.1 (Unp.tdx_tcx p), fun p => tcx_finite.2.1 (Unp.tdx_tcx p), fun p => tcx_finite.2.2 (Unp.tdx_tcx p)⟩
end LogicUnity.CrossRepo.WeakBase.Ras.Tib
