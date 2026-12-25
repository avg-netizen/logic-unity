import RoadWeakBaseUnpSetUMain
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetMain
import LogicUnity.CrossRepo.RoadWeakBaseUnprovRest

/-!
# WEAK BASE: ACA₀ with induction for all formulas does not derive the consistency of the usual coded second-order arithmetic

* **`u2_s_prv`**: RCA₀ derives `u2Sent ⟹ sSent`; **`u2_s_iff_prv`**: the two consistency sentences are equivalent over RCA₀.
* **`sox_u2`**: `SOx` (ACA₀ with induction for all formulas) derives neither `u2Sent` nor the equivalent sentence `u2Pi1` of the form ∀x θ. `u2Sent` says: no derivation, on codes, in the system with set variables, comprehension for formulas without quantifiers over sets and induction for all formulas ends with ⊥.
* `u2_between`: ACA₀ does not derive `u2Sent`, Π¹₁-CA₀ does.

This is Gödel's second theorem for this system; the result is known. That the axioms coded in `Gts.Hil` are those of `SOx` is a matter of reading the two definitions, not a theorem here.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni LogicUnity.CrossRepo.WeakBase.Kpi
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx between principles)
open LogicUnity.CrossRepo.WeakBase.Gts.Hil (u2Sent dU2 s_u2 s_u2_iff)
open LogicUnity.CrossRepo.WeakBase.Gts.Hil.Pit (u2Pi1)
open LogicUnity.CrossRepo.WeakBase.Gts.Pit (u2_pi1_prv)

set_option autoImplicit false

/-- **RCA₀ derives: if the usual system with set variables is consistent, S is.** -/
theorem u2_s_prv : Prv RCA (u2Sent ⟹ sSent) := prv_imp dU2 dSno fun _ _ h c => h (s_u2 c)
/-- **RCA₀ derives that the two consistency sentences are equivalent.** -/
theorem u2_s_iff_prv : Prv RCA (u2Sent ⟺ sSent) := (dU2.iff dSno).prv fun _ _ => not_congr s_u2_iff.symm
/-- **ACA₀ with induction for all formulas does not derive that the usual coded system with set variables is consistent.** -/
theorem sox_u2 : ¬ Prv SOx u2Sent ∧ ¬ Prv SOx u2Pi1 :=
  have h := sox_not u2_s_prv
  ⟨h, fun p => h (sox_mp (Fnf.Pit.prv_impl fun 𝔐 M a => (sat_iff.mp (u2_pi1_prv.sound 𝔐 (rca_iff.mpr M))).mpr a) p)⟩
/-- ACA₀ does not derive `u2Sent`; Π¹₁-CA₀ does. -/
theorem u2_between : ¬ Prv ACA u2Sent ∧ Prv PI1 u2Sent :=
  ⟨fun p => sox_u2.1 (Unprov.Prv.mono (fun _ h => .inl h) p), pi1_mp Hil.s_u2_prv (between sSent (by simp [principles])).2⟩
end LogicUnity.CrossRepo.WeakBase.Gts.Unp
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.u2_s_iff_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.sox_u2
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.u2_between
