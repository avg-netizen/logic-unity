import LogicUnity.CrossRepo.RoadWeakBaseUnprovPaRev
import LogicUnity.CrossRepo.RoadWeakBaseUnprovRest

/-!
# WEAK BASE: the consistency of the usual coded Peano arithmetic is derivable neither in Peano arithmetic nor in ACA₀

* **`pa_pat_prv`**: RCA₀ derives `paArSent ⟹ patArSent`; **`pa_pat_iff_prv`**: the two consistency sentences are equivalent over RCA₀.
* **`pa_con_unprov`**: `paArSent` (no derivation in the usual coded system ends with ⊥) is derivable neither from `PAx` nor in ACA₀; Π¹₁-CA₀ derives it.

This is Gödel's second theorem for these systems; the result is known, the sentence is the one written in `RoadWeakBaseFnfPa`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Uni Kpi
open LogicUnity.CrossRepo.WeakBase.Gtz (patArSent aPat)
open LogicUnity.CrossRepo.WeakBase.Fnf (paArSent aPa ar_pa)

set_option autoImplicit false

/-- **RCA₀ derives: if the usual coded Peano arithmetic is consistent, PAT is.** -/
theorem pa_pat_prv : Prv RCA (paArSent ⟹ patArSent) := prv_imp aPa.df aPat fun _ _ h c => h (Gtz.Hil.pat_pa c)
/-- **RCA₀ derives that the two consistency sentences are equivalent.** -/
theorem pa_pat_iff_prv : Prv RCA (paArSent ⟺ patArSent) := (aPa.df.iff aPat).prv fun _ _ => not_congr Gtz.Hil.pat_iff.symm
/-- **The consistency of the usual coded Peano arithmetic is derivable neither in Peano arithmetic nor in ACA₀, but in Π¹₁-CA₀.** -/
theorem pa_con_unprov : ¬ Prv PAx paArSent ∧ ¬ Prv ACA paArSent ∧ Prv PI1 paArSent :=
  ⟨pax_not ar_pa pa_pat_prv, aca_not pa_pat_prv, pi1_mp (iff_r pa_pat_iff_prv) (between patArSent (by simp [principles])).2⟩
end LogicUnity.CrossRepo.WeakBase.Unprov
