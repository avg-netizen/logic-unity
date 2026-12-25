import RoadWeakBaseSepFGMain
import RoadWeakBaseSepFRed

/-!
# WEAK BASE: the first separation for ACA₀ with induction for all formulas

* **`con_mo_prv`**: RCA₀ derives: if no sequence in M descends, then S with transfinite induction along the canonical codes has no derivation of the empty sequent.
* **`tco_mo`**: `TCo` (ACA₀, induction for all formulas, transfinite induction along the canonical codes for all formulas) derives `ndSent` and not `moSent`.
* **`full`**: ACA₀ with induction for all formulas derives none of the implications from `gfSent`, `ndSent`, `codSent` to `moSent`, `swSent`, `foSent`, `covcSent`, `ntSent`, `ktSent`.

No hypothesis is left, and no theorem is quoted.
"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepFG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **RCA₀ derives the consistency of the coded system from the well-order of M.** -/
theorem con_mo_prv : Prv RCA (Uni.moSent ⟹ SepF.Pit.tcPi1) :=
  rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w => (SepF.Pit.tru_tcPi1 𝔐).mpr (SepF.con_of_mo ((Uni.tru_moSent 𝔐).mp w))
/-- **Transfinite induction along all canonical codes gives their well-order, and not that of M.** -/
theorem tco_mo : Prv TCo Uni.ndSent ∧ ¬ Prv TCo Uni.moSent := ⟨tco_nd, tco_not con_mo_prv⟩
/-- **ACA₀ with induction for all formulas derives none of these eighteen implications.** -/
theorem full {φ ψ : Sentence} (hφ : φ = Uni.gfSent ∨ φ = Uni.ndSent ∨ φ = Uni.codSent)
    (hψ : ψ = Uni.moSent ∨ ψ = Uni.swSent ∨ ψ = Uni.foSent ∨ ψ = Uni.covcSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (φ ⟹ ψ) := full_red con_mo_prv hφ hψ
end LogicUnity.CrossRepo.WeakBase.Gts.SepFG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepFG.tco_mo
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepFG.full
