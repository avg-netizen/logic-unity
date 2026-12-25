import LogicUnity.CrossRepo.RoadWeakBaseKtOrdAGMain
import LogicUnity.CrossRepo.RoadWeakBaseKtOrdARed

/-!
# WEAK BASE: Kruskal's theorem for all terms over c, g, h, k, f is not derivable from the well-order of M_Γ, in ACA₀ with induction for all formulas

* **`con_ft_prv`**: RCA₀ derives: if no sequence in F descends, then S with transfinite induction along the system M_Γ has no derivation of the empty sequent.
* **`tmg_ft`**: `TMg` (ACA₀, induction for all formulas, transfinite induction along M_Γ for all formulas) derives `mgSent` and not `ftSent`.
* **`full`**: ACA₀ with induction for all formulas derives none of the implications from `mgSent` to `ftSent`, `fuSent`, `kkSent`, `ktSent`. No hypothesis.

The premise is the well-order of M_Γ, not `ntSent`: that `mgSent` implies `ntSent` is not proved here. "Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.OrdAG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **RCA₀ derives the consistency of the coded system from the well-order of F.** -/
theorem con_ft_prv : Prv RCA (Uni.ftSent ⟹ OrdA.Pit.tcPi1) :=
  rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w => (OrdA.Pit.tru_tcPi1 𝔐).mpr (OrdA.con_of_ft ((Uni.tru_ftSent 𝔐).mp w))
/-- **Transfinite induction along M_Γ for all formulas gives its well-order, and not that of F.** -/
theorem tmg_ft : Prv TMg Uni.mgSent ∧ ¬ Prv TMg Uni.ftSent := ⟨tmg_mg, tmg_not con_ft_prv⟩
/-- `TMg` derives none of the sentences above `ftSent`. -/
theorem tmg_none {ψ : Sentence} (hψ : ψ = Uni.ftSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.kkSent ∨ ψ = Uni.ktSent) : ¬ Prv TMg ψ := fun p => by
  rcases hψ with rfl | rfl | rfl | rfl
  · exact tmg_ft.2 p
  · exact tmg_ft.2 (tmg_mp Uni.fu_ft_prv p)
  · exact tmg_ft.2 (tmg_mp Uni.kk_ft_prv p)
  · exact tmg_ft.2 (tmg_mp Uni.kk_ft_prv (tmg_mp Uni.kt_kk_prv p))
/-- **ACA₀ with induction for all formulas derives none of these implications from the well-order of M_Γ.** -/
theorem full {ψ : Sentence} (hψ : ψ = Uni.ftSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.kkSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.mgSent ⟹ ψ) := fun p =>
  tmg_none hψ (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tmg p).sound 𝔐 M) (tmg_mg.sound 𝔐 M))
end LogicUnity.CrossRepo.WeakBase.Gts.OrdAG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdAG.con_ft_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdAG.tmg_ft
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdAG.full
