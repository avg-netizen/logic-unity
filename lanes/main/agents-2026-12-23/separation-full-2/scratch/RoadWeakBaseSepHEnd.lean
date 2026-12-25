import RoadWeakBaseSepHGMain
import RoadWeakBaseSepHRed

/-!
# WEAK BASE: the second separation for ACA₀ with induction for all formulas, from one hypothesis

* **`con_ml_prv`**: RCA₀ derives: if no sequence in M_ℓ descends, then S with transfinite induction along the system M has no derivation of the empty sequent.
* **`tmo_ml`**: `TMo` (ACA₀, induction for all formulas, transfinite induction along M for all formulas) derives `moSent`, `foSent`, `swSent` and not `mlSent`. No hypothesis.
* **`full_of`**: if RCA₀ derives `covcSent` ⟹ `mlSent`, then ACA₀ with induction for all formulas derives none of the implications from `moSent`, `foSent`, `swSent` to `covcSent`, `ntSent`, `ktSent`. The hypothesis is not proved here.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepHG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **RCA₀ derives the consistency of the coded system from the well-order of M_ℓ.** -/
theorem con_ml_prv : Prv RCA (Uni.mlSent ⟹ SepH.Pit.tcPi1) :=
  rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w => (SepH.Pit.tru_tcPi1 𝔐).mpr (SepH.con_of_ml ((Uni.tru_mlSent 𝔐).mp w))
/-- **Transfinite induction along M gives its well-order and Kruskal's theorem for the terms over c, g, h, f, and not the well-order of M_ℓ.** -/
theorem tmo_ml : (Prv TMo Uni.moSent ∧ Prv TMo Uni.foSent ∧ Prv TMo Uni.swSent) ∧ ¬ Prv TMo Uni.mlSent := ⟨⟨tmo_mo, tmo_fo⟩, tmo_not con_ml_prv⟩
/-- So ACA₀ with induction for all formulas does not derive the well-order of M_ℓ from that of M, nor from the two forms of Kruskal's theorem. -/
theorem full_ml {φ : Sentence} (hφ : φ = Uni.moSent ∨ φ = Uni.foSent ∨ φ = Uni.swSent) : ¬ Prv SOx (φ ⟹ Uni.mlSent) := fun p => by
  have a : Prv TMo φ := by rcases hφ with rfl | rfl | rfl; exacts [tmo_mo, tmo_fo.1, tmo_fo.2]
  exact tmo_ml.2 (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tmo p).sound 𝔐 M) (a.sound 𝔐 M))
/-- **The nine implications**, from the hypothesis that RCA₀ derives `covcSent` ⟹ `mlSent`. -/
theorem full_of (k : Prv RCA (Uni.covcSent ⟹ Uni.mlSent)) {φ ψ : Sentence} (hφ : φ = Uni.moSent ∨ φ = Uni.foSent ∨ φ = Uni.swSent)
    (hψ : ψ = Uni.covcSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (φ ⟹ ψ) := full_red con_ml_prv k hφ hψ
end LogicUnity.CrossRepo.WeakBase.Gts.SepHG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.tmo_ml
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.full_ml
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.full_of
