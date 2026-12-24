import LogicUnity.CrossRepo.RoadWeakBaseUnprovPat

/-!
# WEAK BASE: Peano arithmetic and ACA₀ do not derive the finite forms

All conditions for Gödel's second theorem stand for one predicate (`condPA`), so there is no hypothesis here.

* **`pax_pat`**: `PAx` does not derive `patArSent`, "the coded system PAT has no derivation of the empty sequent".
* **`pax_not`**: so it derives no sentence φ without set variables from which RCA₀ derives `patArSent`. **`aca_not`**: ACA₀ derives no such φ, also with set variables.
* **`finite_unprov`**: so neither `PAx` nor ACA₀ derives the finite forms `ftcSent`, `ftmSent` (terms), `flmArSent`, `ffmArSent`. `eps_unprov`: ACA₀ derives neither `epsSent` nor `ndSent`.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms. `PAx` is a set of sentences of the language of second-order arithmetic without set variables; its language has 0, 1, +, ·, <.
Not claimed: the same for `paArSent` (the usual Peano arithmetic on codes), for `SOx` or for systems above ACA₀; that these facts are derivable in RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar ar_pat patArSent)

set_option autoImplicit false

/-- **Gödel's second theorem for Peano arithmetic**, with the consistency of the coded system PAT. -/
theorem pax_pat : ¬ Prv PAx patArSent := condPA.second pax_nat
/-- **What implies `patArSent` over RCA₀ is not derivable from `PAx`.** -/
theorem pax_not {φ : Sentence} (a : Ar φ = true) (h : Prv RCA (φ ⟹ patArSent)) : ¬ Prv PAx φ := fun p =>
  pax_pat (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((cons_rca h (ar_and.mpr ⟨a, ar_pat⟩)).sound 𝔐 M) (p.sound 𝔐 M))
/-- **The same for ACA₀**, for all sentences φ. -/
theorem aca_not {φ : Sentence} (h : Prv RCA (φ ⟹ patArSent)) : ¬ Prv ACA φ := fun p =>
  pax_pat (cons_aca (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp (h.sound 𝔐 (rca_iff.mpr (aca_iff.mp M).1)) (p.sound 𝔐 M)) ar_pat)
/-- **Neither Peano arithmetic nor ACA₀ derives the finite forms.** -/
theorem finite_unprov : (¬ Prv PAx Ftm.ftcSent ∧ ¬ Prv PAx Ftm.ftmSent ∧ ¬ Prv PAx Fnl.flmArSent ∧ ¬ Prv PAx Fnf.ffmArSent) ∧
    ¬ Prv ACA Ftm.ftcSent ∧ ¬ Prv ACA Ftm.ftmSent ∧ ¬ Prv ACA Fnl.flmArSent ∧ ¬ Prv ACA Fnf.ffmArSent :=
  ⟨⟨pax_not Ftm.ar_ftm.2 Ftm.ftc_pat_prv, pax_not Ftm.ar_ftm.1 Ftm.ftm_pat_prv, pax_not Fnl.ar_flm Fnl.flmAr_patAr_prv, pax_not Fnf.ar_ffm Fnf.ffmAr_patAr_prv⟩,
    aca_not Ftm.ftc_pat_prv, aca_not Ftm.ftm_pat_prv, aca_not Fnl.flmAr_patAr_prv, aca_not Fnf.ffmAr_patAr_prv⟩
/-- **ACA₀ does not derive `epsSent`, `ndSent`.** -/
theorem eps_unprov : ¬ Prv ACA Uni.epsSent ∧ ¬ Prv ACA Uni.ndSent := ⟨aca_not Gtz.eps_patAr_prv, aca_not Gtz.nd_patAr_prv⟩
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.finite_unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.eps_unprov
