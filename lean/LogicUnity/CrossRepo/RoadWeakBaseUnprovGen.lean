import LogicUnity.CrossRepo.RoadWeakBaseUnprovDrv
import LogicUnity.CrossRepo.RoadWeakBaseDrvRca
import LogicUnity.CrossRepo.RoadWeakBaseSigComp

/-!
# WEAK BASE: `Gen` holds: what is true in all models of RCA₀ is derivable in PAT, on codes

`Gen` is the hypothesis of the module `RoadWeakBaseSigComp`. The proof: the closure of φ is true in all models of RCA₀, so RCA₀ derives it (completeness); φ has no set variables, so `PAx` derives it (`cons_rca`); so PAT derives its code in every model (`dv_of_prv`); then the closed codes are put in.
-/

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

/-- **`Gen` holds.** -/
theorem gen : Gen := fun φ a h _ _ c hc =>
  dv_clN_inst φ (dv_of_prv (cons_rca (rca_prv.{0} fun 𝔑 _ => (sat_clN φ).mpr fun v => h 𝔑 v) ((ar_clN φ).trans a))) c hc
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.gen
