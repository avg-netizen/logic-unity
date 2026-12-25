import LogicUnity.CrossRepo.RoadWeakBaseExactSen

/-!
# WEAK BASE, the exact strength, part 5: the scheme

* `RFN`: the sentences `RfT θ`, θ bounded: 1-consistency of S with the formulas `Nd c`, one sentence for each θ. **`rfn_fnd`, `rfn_ftm`**: RCA₀ with `RFN` derives the finite statement on notations and the one on terms.
* `tp_dk`: in every model of RCA₀ and for each k, ∃n `Dk k n` is derivable from S and the `Nd c`. So **`rft_iff_prv`**: for the one formula of `dkT`, RCA₀ derives `RfT dkT ⟺ fndSent`. `rft_nat`: this sentence is true on ℕ.

Not claimed: that `fndSent` implies `RfT θ` for every bounded θ.
-/

namespace LogicUnity.CrossRepo.WeakBase.Exact
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Feq (fndSent tru_fndSent fndSent_nat)
open LogicUnity.CrossRepo.WeakBase.Ftm (ftmSent)

set_option autoImplicit false

/-- For each k, the statement is derivable from S and the `Nd c`. -/
theorem tp_dk {𝔐 : Model.{0}} [RCA0 𝔐] (k : 𝔐.N) : TP (at1 dkF k) := dk_of_ext tp_ext k
/-- **For this one formula the truth of its derivable instances is equivalent to the finite statement.** -/
theorem rft_iff (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 (RfT dkT) ↔ Syn.Tru 𝔐 fndSent := by
  refine ⟨fun h => sat_imp.mp (rft_fnd_prv.sound 𝔐 (rca_iff.mpr inferInstance)) h, fun h => (tru_RfT 𝔐 dkT).mpr fun y _ => ?_⟩
  have a : Sat dkF (fun _ => y) nil := (sat_dkF 𝔐 (fun _ => y) nil).mpr (fnd_iff.mp ((tru_fndSent 𝔐).mp h) y)
  rwa [dkF_eq] at a
theorem rft_iff_prv : Prv RCA (RfT dkT ⟺ fndSent) := Fnf.Pit.prv_eqv fun 𝔐 _ => rft_iff 𝔐
theorem rft_nat : Syn.Tru standard (RfT dkT) := (rft_iff standard).mpr fndSent_nat

/-- **1-consistency of S with the formulas `Nd c`**, one sentence for each bounded θ with one parameter. -/
def RFN : Set Sentence := {χ | ∃ θ : Fml Tm 2 0, Bdd θ ∧ χ = RfT θ}
theorem rfn_mp {φ : Sentence} (h : Prv RCA (RfT dkT ⟹ φ)) : Prv (RCA ∪ RFN) φ := prv_iff.{0}.mpr fun 𝔐 M =>
  sat_imp.mp (h.sound 𝔐 fun χ m => M χ (.inl m)) (M _ (.inr ⟨dkT, dkT_bdd, rfl⟩))
/-- **RCA₀ with this scheme derives the finite statement on notations.** -/
theorem rfn_fnd : Prv (RCA ∪ RFN) fndSent := rfn_mp rft_fnd_prv
/-- **… and the finite form of the tree theorem for terms over c, g, f.** -/
theorem rfn_ftm : Prv (RCA ∪ RFN) ftmSent := rfn_mp rft_ftm_prv
end LogicUnity.CrossRepo.WeakBase.Exact
#print axioms LogicUnity.CrossRepo.WeakBase.Exact.rft_iff_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Exact.rfn_ftm
