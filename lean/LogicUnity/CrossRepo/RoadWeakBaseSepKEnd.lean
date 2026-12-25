import LogicUnity.CrossRepo.RoadWeakBaseSepKGMain
import LogicUnity.CrossRepo.RoadWeakBaseSepKRed
import LogicUnity.CrossRepo.RoadWeakBaseNtOrdMap

/-!
# WEAK BASE: Kruskal's theorem for the terms behind all recognized tapes is not derivable from the well-order of M_ℓ, in ACA₀ with induction for all formulas

* **`con_mg_prv`**: RCA₀ derives: if no sequence in M_Γ descends, then S with transfinite induction along the system M_ℓ has no derivation of the empty sequent.
* **`tml_mg`**: `TMl` (ACA₀, induction for all formulas, transfinite induction along M_ℓ for all formulas) derives `mlSent` and not `mgSent`.
* **`full`**: ACA₀ with induction for all formulas derives none of the implications from `mlSent` to `mgSent`, `ntSent`, `covSent` (the covering of all recognized tapes), `fuSent`, `ktSent`. No hypothesis.
* **`full_covc`**: if RCA₀ derives `mlSent` ⟹ `covcSent`, then the same holds with `covcSent`, the covering of the canonical codes, in place of `mlSent`. **The hypothesis is not proved here.**

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepKG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **RCA₀ derives the consistency of the coded system from the well-order of M_Γ.** -/
theorem con_mg_prv : Prv RCA (Uni.mgSent ⟹ SepK.Pit.tcPi1) :=
  rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w => (SepK.Pit.tru_tcPi1 𝔐).mpr (SepK.con_of_mg ((Uni.tru_mgSent 𝔐).mp w))
/-- **Transfinite induction along M_ℓ for all formulas gives its well-order, and not that of M_Γ.** -/
theorem tml_mg : Prv TMl Uni.mlSent ∧ ¬ Prv TMl Uni.mgSent := ⟨tml_ml, tml_not con_mg_prv⟩
/-- From all terms over c, g, h, k, f to those of `ntSent`. -/
theorem fu_nt_prv : Prv RCA (Uni.fuSent ⟹ Uni.ntSent) :=
  rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w => (Uni.tru_ntSent 𝔐).mpr (Uni.good_sub ((Uni.tru_fuSent 𝔐).mp w) fun _ => Ktc.nt_fu)
/-- `TMl` derives none of the sentences above `mgSent`. -/
theorem tml_none {ψ : Sentence} (hψ : ψ = Uni.mgSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.covSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv TMl ψ := fun p => by
  have nt (q : Prv TMl Uni.ntSent) : False := tml_mg.2 (tml_mp Uni.nt_mg q)
  have fu (q : Prv TMl Uni.fuSent) : False := nt (tml_mp fu_nt_prv q)
  rcases hψ with rfl | rfl | rfl | rfl | rfl
  · exact tml_mg.2 p
  · exact nt p
  · exact nt (prv_iff.{0}.mpr fun 𝔐 M => (sat_iff.mp ((of_rca Uni.cov_nt_prv).sound 𝔐 M)).mp (p.sound 𝔐 M))
  · exact fu p
  · exact fu (tml_mp Uni.kt_fu_prv p)
/-- What `TMl` derives does not imply them in ACA₀ with induction for all formulas. -/
theorem not_of {φ ψ : Sentence} (a : Prv TMl φ) (hψ : ψ = Uni.mgSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.covSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (φ ⟹ ψ) := fun p =>
  tml_none hψ (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tml p).sound 𝔐 M) (a.sound 𝔐 M))
/-- **ACA₀ with induction for all formulas derives none of these five implications from the well-order of M_ℓ.** -/
theorem full {ψ : Sentence} (hψ : ψ = Uni.mgSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.covSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.mlSent ⟹ ψ) := not_of tml_ml hψ
/-- **The same from the covering of the canonical codes**, with the hypothesis that RCA₀ derives `mlSent` ⟹ `covcSent`. -/
theorem full_covc (k : Prv RCA (Uni.mlSent ⟹ Uni.covcSent)) {ψ : Sentence} (hψ : ψ = Uni.mgSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.covSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.covcSent ⟹ ψ) :=
  not_of (tml_mp k tml_ml) hψ
end LogicUnity.CrossRepo.WeakBase.Gts.SepKG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepKG.con_mg_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepKG.tml_mg
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepKG.full
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepKG.full_covc
