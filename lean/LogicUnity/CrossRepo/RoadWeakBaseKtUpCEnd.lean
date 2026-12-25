import LogicUnity.CrossRepo.RoadWeakBaseKtUpCGMain
import LogicUnity.CrossRepo.RoadWeakBaseKtUpCRed

/-!
# WEAK BASE: Kruskal's theorem for the trees over Σ, KT(Σ), is not derivable from the well-order of K, in ACA₀ with induction for all formulas

* **`con_kp_prv`**: RCA₀ derives: if no sequence in K⁺ descends, then S with transfinite induction along the system K has no derivation of the empty sequent.
* **`tkk_kp`**: `TKk` (ACA₀, induction for all formulas, transfinite induction along K for all formulas) derives `kkSent` and not `kpSent`.
* **`full`**: ACA₀ with induction for all formulas derives none of the implications from `kkSent` to `kpSent`, `ktSent`. No hypothesis.

So over this theory the well-order of K alone does not give KT(Σ): the three members w₀, w₁, w₂ of K⁺ cannot all be left out. Whether one or two of them would be enough is not decided here. "Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.OrdCG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **RCA₀ derives the consistency of the coded system from the well-order of K⁺.** -/
theorem con_kp_prv : Prv RCA (Uni.kpSent ⟹ OrdC.Pit.tcPi1) :=
  rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w => (OrdC.Pit.tru_tcPi1 𝔐).mpr (OrdC.con_of_kp ((Uni.tru_kpSent 𝔐).mp w))
/-- **Transfinite induction along K for all formulas gives its well-order, and not that of K⁺.** -/
theorem tkk_kp : Prv TKk Uni.kkSent ∧ ¬ Prv TKk Uni.kpSent := ⟨tkk_kk, tkk_not con_kp_prv⟩
/-- `TKk` derives none of the sentences above `kpSent`. -/
theorem tkk_none {ψ : Sentence} (hψ : ψ = Uni.kpSent ∨ ψ = Uni.ktSent) : ¬ Prv TKk ψ := fun p => by
  rcases hψ with rfl | rfl
  · exact tkk_kp.2 p
  · exact tkk_kp.2 (tkk_mp Uni.kt_kp_prv p)
/-- **ACA₀ with induction for all formulas derives none of these implications from the well-order of K.** -/
theorem full {ψ : Sentence} (hψ : ψ = Uni.kpSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.kkSent ⟹ ψ) := fun p =>
  tkk_none hψ (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tkk p).sound 𝔐 M) (tkk_kk.sound 𝔐 M))
end LogicUnity.CrossRepo.WeakBase.Gts.OrdCG
