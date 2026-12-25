import LogicUnity.CrossRepo.RoadWeakBaseTibCRfn
import LogicUnity.CrossRepo.RoadWeakBaseExactAcaRfn

/-!
# WEAK BASE: the strength of the finite statement, with ACA₀

`TP₀`, `RfT₀`, `RFN₀` (`RoadWeakBaseExactAcaRfn`): as `TP`, `RfT`, `RFN`, with ACA₀ in place of S, that is, induction only for formulas without quantifiers over sets. From `RoadWeakBaseTibCRfn` and the implication `RfT θ ⟹ RfT₀ θ`:
* **`fnd_rft₀`**, **`ftm_rft₀`**: RCA₀ derives `fndSent ⟹ RfT₀ θ` and `ftmSent ⟹ RfT₀ θ`, for each bounded θ.
* **`strength`**: over RCA₀ these have the same theorems: `fndSent`; `ftmSent`; the scheme `RFN₀`: each ∃x θ(x, y), θ bounded, that is derivable from ACA₀ and the formulas "no sequence of codes below c descends", c each canonical code, is true; the scheme `RFN`: the same with induction for all formulas.
-/

namespace LogicUnity.CrossRepo.WeakBase.Rac.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Exact
open LogicUnity.CrossRepo.WeakBase.Ftm (ftmSent)
open LogicUnity.CrossRepo.WeakBase.Feq (fndSent ftm_fnd_iff_prv)

set_option autoImplicit false

theorem fnd_rft₀ {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv RCA (fndSent ⟹ RfT₀ θ) :=
  Fnf.Pit.prv_impl fun 𝔐 M h => sat_imp.mp ((rft_rft₀_prv θ).sound 𝔐 (rca_iff.mpr M)) (sat_imp.mp ((fnd_rft b).sound 𝔐 (rca_iff.mpr M)) h)
theorem ftm_rft₀ {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv RCA (ftmSent ⟹ RfT₀ θ) :=
  Fnf.Pit.prv_impl fun 𝔐 M h => sat_imp.mp ((rft_rft₀_prv θ).sound 𝔐 (rca_iff.mpr M)) (sat_imp.mp ((ftm_rft b).sound 𝔐 (rca_iff.mpr M)) h)
/-- Two extensions of RCA₀ whose axioms follow from each other in every model. -/
theorem eqv_of {A B : Set Sentence} (h : ∀ 𝔐 : Model.{0}, Mod 𝔐 (RCA ∪ A) → ∀ χ ∈ B, Syn.Tru 𝔐 χ) (k : ∀ 𝔐 : Model.{0}, Mod 𝔐 (RCA ∪ B) → ∀ χ ∈ A, Syn.Tru 𝔐 χ) (φ : Sentence) : Prv (RCA ∪ A) φ ↔ Prv (RCA ∪ B) φ := by
  constructor <;> intro p <;> refine prv_iff.{0}.mpr fun 𝔐 M => p.sound 𝔐 ?_
  · rintro χ (r | r); exacts [M χ (.inl r), k 𝔐 M χ r]
  · rintro χ (r | r); exacts [M χ (.inl r), h 𝔐 M χ r]
/-- **The strength of the finite statements over RCA₀.** -/
theorem strength (φ : Sentence) : (Prv (RCA ∪ {fndSent}) φ ↔ Prv (RCA ∪ {ftmSent}) φ) ∧ (Prv (RCA ∪ {fndSent}) φ ↔ Prv (RCA ∪ RFN₀) φ) ∧ (Prv (RCA ∪ {fndSent}) φ ↔ Prv (RCA ∪ RFN) φ) := by
  have i {A : Set Sentence} {𝔐 : Model.{0}} (M : Mod 𝔐 (RCA ∪ A)) : Mod 𝔐 RCA := fun χ r => M χ (.inl r)
  refine ⟨eqv_of ?_ ?_ φ, eqv_of ?_ ?_ φ, rfn_eqv⟩
  · rintro 𝔐 M χ rfl; exact (Syn.sat_iff.mp (ftm_fnd_iff_prv.sound 𝔐 (i M))).mpr (M _ (.inr rfl))
  · rintro 𝔐 M χ rfl; exact (Syn.sat_iff.mp (ftm_fnd_iff_prv.sound 𝔐 (i M))).mp (M _ (.inr rfl))
  · rintro 𝔐 M χ ⟨θ, b, rfl⟩; exact sat_imp.mp ((fnd_rft₀ b).sound 𝔐 (i M)) (M _ (.inr rfl))
  · rintro 𝔐 M χ rfl; exact rfn₀_fnd.sound 𝔐 M
end LogicUnity.CrossRepo.WeakBase.Rac.Tib
