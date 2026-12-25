import LogicUnity.CrossRepo.RoadWeakBaseTibSPath
import LogicUnity.CrossRepo.RoadWeakBaseUnpTcMain
import LogicUnity.CrossRepo.RoadWeakBaseRasHilSen
import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqSen

/-!
# WEAK BASE: ACA₀ with transfinite induction for all formulas along each fixed canonical code does not derive the finite forms

`ftmSent` is the finite form of Kruskal's theorem for the terms over c, g, f with k + i symbols, `fndSent` the one for descents of canonical codes with k + i rows, `flmArSent` the one of covering with k + i rows. None of them has a set variable.
`tcSent`: from no list `VK K` does S + TI along the sums of the comparator (`RoadWeakBaseRas*`) derive the empty sequent. `ucSent`: the usual system on codes with transfinite induction for all formulas along each sum does not derive ⊥.
`TCx` (`RoadWeakBaseUnpTcThy`): ACA₀ with induction for all formulas and, for each fixed sum N of the comparator and each formula, transfinite induction along the sums below N.
* **`ftm_tc_prv`**, **`fnd_tc_prv`**, `flm_tc_prv`: RCA₀ derives that each of the three finite forms implies `tcSent`; `ftm_uc_prv`, `fnd_uc_prv`: … and `ucSent`.
* **`tcx_finite`**: so `TCx` derives none of the three.

Not here: the finite forms for exponents above the canonical codes; that these facts are derivable in RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ras.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 aFtm ftmSent)
open LogicUnity.CrossRepo.WeakBase.Feq (aFnd fndSent Fnd ftm_of_fnd ftm_of_flm)
open LogicUnity.CrossRepo.WeakBase.Fnl (aFlm flmArSent)
open LogicUnity.CrossRepo.WeakBase.Kcn (Tgf)

set_option autoImplicit false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- **The finite form excludes a derivation of the empty sequent in S + TI along canonical codes**, in every model of RCA₀. -/
theorem tc_of_ftm (w : Fin3 (𝔐 := 𝔐) Tgf) : ¬ ∃ K d : 𝔐.N, Der (VK K) d ∧ need d = 0 := fun ⟨K, d, h⟩ => s_of_ftm w (val_VK K) ⟨d, h⟩
end

noncomputable section
/-- **RCA₀ derives: the finite form of Kruskal's theorem for terms over c, g, f implies that S + TI along canonical codes does not derive the empty sequent.** -/
theorem ftm_tc_prv : Prv RCA (ftmSent ⟹ tcSent) := Uni.prv_imp aFtm.df dTI fun _ _ => tc_of_ftm
/-- **The same from the finite form for descents of canonical codes.** -/
theorem fnd_tc_prv : Prv RCA (fndSent ⟹ tcSent) := Uni.prv_imp aFnd.df dTI fun _ _ w => tc_of_ftm (ftm_of_fnd w)
/-- The same from the finite form of covering with k + i rows. -/
theorem flm_tc_prv : Prv RCA (flmArSent ⟹ tcSent) := Uni.prv_imp aFlm.df dTI fun _ _ w => tc_of_ftm (ftm_of_flm w)
/-- … and that the usual system with transfinite induction along each sum does not derive ⊥. -/
theorem ftm_uc_prv : Prv RCA (ftmSent ⟹ Hil.ucSent) := Uni.prv_imp aFtm.df Hil.dUT fun _ _ w ⟨d, hd, b⟩ => s_of_ftm w (val_VK d) (Hil.hder_bot hd b)
theorem fnd_uc_prv : Prv RCA (fndSent ⟹ Hil.ucSent) := Uni.prv_imp aFnd.df Hil.dUT fun _ _ w ⟨d, hd, b⟩ => s_of_ftm (ftm_of_fnd w) (val_VK d) (Hil.hder_bot hd b)
/-- **ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed canonical code derives none of the three finite forms.** -/
theorem tcx_finite : ¬ Prv Unp.TCx ftmSent ∧ ¬ Prv Unp.TCx fndSent ∧ ¬ Prv Unp.TCx flmArSent := ⟨Unp.tcx_not ftm_tc_prv, Unp.tcx_not fnd_tc_prv, Unp.tcx_not flm_tc_prv⟩
end
end LogicUnity.CrossRepo.WeakBase.Ras.Tib
