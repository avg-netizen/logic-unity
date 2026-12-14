import LogicUnity.CrossRepo.ReflectionFullStars
import LogicUnity.CrossRepo.RawRankCutCertificates

/-! A reference route for enlarging the virtual certificate class:
the all-row certificates are closed under genuine literal reachability,
not just one reflection, and include an exact descendant rank spectrum. -/

namespace LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open ReflectionCertificates ReflectionCertificates.FullStars
open RawBLPWellFormed RawCallOrder RawMacroLeaves RawLiteralReach
open RawRankCutCertificates ReflectionOrbitIndex

variable {Ω : Type*} [LinearOrder Ω]

theorem cert_reaches_chain (S : Sys Ω) (supply : ChainImage S) {P Q : Pat} {θ : ℕ → Ω}
    (path : Reaches P Q) (v : Valid P) (c : Cert S P θ) :
    ∃ θ', Valid Q ∧ Cert S Q θ' := by
  induction path generalizing θ with
  | refl => exact ⟨θ, v, c⟩
  | tail _ edge ih =>
    obtain ⟨θ', c', _⟩ := cert_call_chain S supply v c edge
    obtain ⟨_, hm⟩ := edge
    exact ih (raw_call_valid v hm) c'

/-- It suffices to reach the target from any valid affine seed. The target
need not itself have affine index data. -/
theorem cert_below_affine (S : Sys Ω) (J : ChainSingleInterp S) {X : ℕ → Ω}
    (ord : StrictMono X) (orb : Orbit S X) {P Q : Pat}
    (path : Reaches P Q) (v : Valid P) {n : ℕ → ℕ} (mono : StrictMono n)
    (rowAffine : ∀ r ∈ P, Affine n r) : ∃ θ, Valid Q ∧ Cert S Q θ :=
  cert_reaches_chain S J.chainImage path v (cert_of_affine S ord orb v mono rowAffine)

theorem certified_spectrum (S : Sys Ω) (J : ChainSingleInterp S) {P : Pat}
    {θ : ℕ → Ω} (v : Valid P) (c : Cert S P θ) {α β : Ordinal.{0}} (r : HasRankRaw P α) :
    (∃ Q θ', Reaches P Q ∧ HasRankRaw Q β ∧ Valid Q ∧ Cert S Q θ') ↔ β ≤ α := by
  constructor
  · rintro ⟨Q, _, h, hβ, _, _⟩
    exact (literal_rank_spectrum r).mp ⟨Q,h,hβ⟩
  · intro le
    obtain ⟨Q,h,hβ⟩ := (literal_rank_spectrum r).mpr le
    obtain ⟨θ',v',c'⟩ := cert_reaches_chain S J.chainImage h v c
    exact ⟨Q,θ',h,hβ,v',c'⟩

end LogicUnity.CrossRepo.ReflectionCompletion

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.cert_call_chain
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.cert_reaches_chain
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.cert_below_affine
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.certified_spectrum
