import LogicUnity.CrossRepo.RoadWeakBaseTibDesc
import LogicUnity.CrossRepo.RoadWeakBaseRamHilSen
import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqSen

/-!
# WEAK BASE, the system S + TI: the finite forms imply `tiSent` and `utSent`, derived in RCA₀

`ftmSent` is the finite form of Kruskal's theorem for the terms over c, g, f with k + i symbols, `fndSent` the one for descents of canonical codes with k + i rows, `flmArSent` the one of covering with k + i rows. None of them has a set variable.
`tiSent`: from no list `VK K` does S + TI derive the empty sequent. `utSent`: the usual system with set variables, comprehension without quantifiers over sets, induction for all formulas and transfinite induction for all formulas along each fixed
notation below φ(1,0,0,0) does not derive ⊥.
* **`ftm_ti_prv`**, **`fnd_ti_prv`**, `flm_ti_prv`: RCA₀ derives that each of the three implies `tiSent`.
* **`ftm_ut_prv`**, **`fnd_ut_prv`**, `flm_ut_prv`: … and `utSent`.

Not here: that some system does not derive these finite forms; for that Gödel's second theorem for the system of `utSent` is needed.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ram.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 aFtm ftmSent)
open LogicUnity.CrossRepo.WeakBase.Feq (aFnd fndSent Fnd ftm_of_fnd ftm_of_flm)
open LogicUnity.CrossRepo.WeakBase.Fnl (aFlm flmArSent)
open LogicUnity.CrossRepo.WeakBase.Kcn (Tgf)

set_option autoImplicit false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
theorem ti_of_ftm (w : Fin3 (𝔐 := 𝔐) Tgf) : ¬ ∃ K d : 𝔐.N, Der (VK K) d ∧ need d = 0 := fun ⟨K, d, h⟩ => s_of_ftm w (val_VK K) ⟨d, h⟩
/-- The finite form excludes a derivation of ⊥ in the usual system with transfinite induction, in every model of RCA₀. -/
theorem ut_of_ftm (w : Fin3 (𝔐 := 𝔐) Tgf) : ¬ ∃ d : 𝔐.N, Hil.HDer d ∧ Hil.fml d = Hil.Fa := fun ⟨d, hd, b⟩ => s_of_ftm w (val_VK d) (Hil.hder_bot hd b)
end

noncomputable section
/-- **RCA₀ derives: the finite form of Kruskal's theorem for terms over c, g, f implies that S + TI does not derive the empty sequent.** -/
theorem ftm_ti_prv : Prv RCA (ftmSent ⟹ tiSent) := Uni.prv_imp aFtm.df dTI fun _ _ => ti_of_ftm
/-- **RCA₀ derives: … and that the usual system with transfinite induction along each fixed notation below φ(1,0,0,0) does not derive ⊥.** -/
theorem ftm_ut_prv : Prv RCA (ftmSent ⟹ Hil.utSent) := Uni.prv_imp aFtm.df Hil.dUT fun _ _ => ut_of_ftm
/-- **The same from the finite form for descents of canonical codes.** -/
theorem fnd_ti_prv : Prv RCA (fndSent ⟹ tiSent) := Uni.prv_imp aFnd.df dTI fun _ _ w => ti_of_ftm (ftm_of_fnd w)
theorem fnd_ut_prv : Prv RCA (fndSent ⟹ Hil.utSent) := Uni.prv_imp aFnd.df Hil.dUT fun _ _ w => ut_of_ftm (ftm_of_fnd w)
/-- The same from the finite form of covering with k + i rows. -/
theorem flm_ti_prv : Prv RCA (flmArSent ⟹ tiSent) := Uni.prv_imp aFlm.df dTI fun _ _ w => ti_of_ftm (ftm_of_flm w)
theorem flm_ut_prv : Prv RCA (flmArSent ⟹ Hil.utSent) := Uni.prv_imp aFlm.df Hil.dUT fun _ _ w => ut_of_ftm (ftm_of_flm w)
end
end LogicUnity.CrossRepo.WeakBase.Ram.Tib
