import LogicUnity.CrossRepo.RoadWeakBaseKtOrdBGMain
import LogicUnity.CrossRepo.RoadWeakBaseKtOrdBRed

/-!
# WEAK BASE: Kruskal's theorem for the trees over Σ, KT(Σ), is not derivable from the well-order of F, in ACA₀ with induction for all formulas

* **`con_kk_prv`**: RCA₀ derives: if no sequence in K descends, then S with transfinite induction along the system F has no derivation of the empty sequent.
* **`tft_kk`**: `TFt` (ACA₀, induction for all formulas, transfinite induction along F for all formulas) derives `ftSent` and not `kkSent`.
* **`full`**: ACA₀ with induction for all formulas derives none of the implications from `ftSent` to `kkSent`, `ktSent`. No hypothesis.

The premise is the well-order of F, not `fuSent`: that `ftSent` implies `fuSent` is not proved here. "Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.OrdBG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **RCA₀ derives the consistency of the coded system from the well-order of K.** -/
theorem con_kk_prv : Prv RCA (Uni.kkSent ⟹ OrdB.Pit.tcPi1) :=
  rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w => (OrdB.Pit.tru_tcPi1 𝔐).mpr (OrdB.con_of_kk ((Uni.tru_kkSent 𝔐).mp w))
/-- **Transfinite induction along F for all formulas gives its well-order, and not that of K.** -/
theorem tft_kk : Prv TFt Uni.ftSent ∧ ¬ Prv TFt Uni.kkSent := ⟨tft_ft, tft_not con_kk_prv⟩
/-- `TFt` derives none of the sentences above `kkSent`. -/
theorem tft_none {ψ : Sentence} (hψ : ψ = Uni.kkSent ∨ ψ = Uni.ktSent) : ¬ Prv TFt ψ := fun p => by
  rcases hψ with rfl | rfl
  · exact tft_kk.2 p
  · exact tft_kk.2 (tft_mp Uni.kt_kk_prv p)
/-- **ACA₀ with induction for all formulas derives none of these implications from the well-order of F.** -/
theorem full {ψ : Sentence} (hψ : ψ = Uni.kkSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.ftSent ⟹ ψ) := fun p =>
  tft_none hψ (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tft p).sound 𝔐 M) (tft_ft.sound 𝔐 M))
end LogicUnity.CrossRepo.WeakBase.Gts.OrdBG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdBG.con_kk_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdBG.tft_kk
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdBG.full
