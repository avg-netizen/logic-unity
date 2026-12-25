import LogicUnity.CrossRepo.RoadWeakBaseFuUpSen
import LogicUnity.CrossRepo.RoadWeakBaseKtOrdBEnd

/-!
# WEAK BASE: Kruskal's theorem for the trees over Σ, KT(Σ), is not derivable from Kruskal's theorem for the terms over c, g, h, k, f, in ACA₀ with induction for all formulas

* **`full_fu`**: ACA₀ with induction for all formulas derives neither `fuSent ⟹ ktSent` nor `fuSent ⟹ kkSent`. No hypothesis.
* **`full_cov`**: nor does it derive KT(Σ) or `kkSent` from `covSent`, the covering of all recognized tapes, or from `ntSent`, since RCA₀ derives both from `fuSent`.
* `tft_fu`: `TFt` (ACA₀, induction for all formulas, transfinite induction along F for all formulas) derives `fuSent`, and neither `kkSent` nor `ktSent`.

From `Gts.OrdBG.full`, where the premise is the well-order of F, and `Uni.ft_fu`. "Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms. Nothing is stated about `ntSent ⟹ fuSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.OrdBG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **Transfinite induction along F for all formulas gives Kruskal's theorem for all terms over c, g, h, k, f, and not KT(Σ).** -/
theorem tft_fu : Prv TFt Uni.fuSent ∧ ¬ Prv TFt Uni.kkSent ∧ ¬ Prv TFt Uni.ktSent := ⟨tft_mp Uni.ft_fu tft_ft, tft_none (.inl rfl), tft_none (.inr rfl)⟩
/-- **ACA₀ with induction for all formulas derives neither KT(Σ) nor the well-order of K from Kruskal's theorem for all terms over c, g, h, k, f.** -/
theorem full_fu {ψ : Sentence} (hψ : ψ = Uni.kkSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.fuSent ⟹ ψ) := fun p =>
  tft_none hψ (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tft p).sound 𝔐 M) (tft_fu.1.sound 𝔐 M))
/-- **ACA₀ with induction for all formulas derives neither KT(Σ) nor the well-order of K from the covering of all recognized tapes.** The same for `ntSent`. -/
theorem full_cov {φ ψ : Sentence} (hφ : φ = Uni.covSent ∨ φ = Uni.ntSent) (hψ : ψ = Uni.kkSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (φ ⟹ ψ) := fun p => by
  have a : Prv TFt φ := by
    rcases hφ with rfl | rfl
    · exact tft_mp Uni.fu_cov_prv tft_fu.1
    · exact tft_mp Uni.covc_between.2.1 tft_fu.1
  exact tft_none hψ (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tft p).sound 𝔐 M) (a.sound 𝔐 M))
end LogicUnity.CrossRepo.WeakBase.Gts.OrdBG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdBG.tft_fu
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdBG.full_fu
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdBG.full_cov
