import LogicUnity.CrossRepo.ReflectionFullStars

/-! A virtual route to the first six rows of Named.init, not the final
eight-entry excess row. The affine seed uses a stationary triangular caller;
two literal copies create the non-affine completion input. -/

namespace LogicUnity.CrossRepo.ReflectionCompletion.InitPrefix

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder
open ReflectionCertificates ReflectionCertificates.FullStars

def seed : Pat := transientPrefix ++ [([4,5,6],1)]
def first : Pat := transientPrefix ++ [([0,1,2,3,5,6],2)]
def second : Pat := transientPrefix ++ [([2,3,5,6],1)]
def third : Pat := Named.init.dropLast ++ [([0,1,3,5,7,8],2)]

theorem seed_valid : Valid seed := valid_iff_syntax.mpr (by decide)

theorem calls : M seed = some first ∧ M first = some second ∧ M second = some third := by decide

theorem call_cases : Raw.case seed = .M ∧ Raw.case first = .M ∧ Raw.case second = .M := by decide

theorem first_valid : Valid first := valid_iff_syntax.mpr (by decide)
theorem second_valid : Valid second := valid_iff_syntax.mpr (by decide)

variable {Ω : Type*} [LinearOrder Ω]

theorem seed_cert (S : Sys Ω) {X : ℕ → Ω} (ord : StrictMono X) (orb : Orbit S X) :
    Cert S seed X := by
  refine ⟨fun _ _ h _ => ord h, ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact transientPrefix_fact S orb _ h
  · obtain rfl := List.mem_singleton.mp h
    exact orb _ _ 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- This is the actual first six rows. The last row of Named.init is not a
consequence of taking this prefix. -/
theorem init_dropLast_cert (S : Sys Ω) (J : ChainSingleInterp S)
    {X : ℕ → Ω} (ord : StrictMono X) (orb : Orbit S X) :
    ∃ θ, Cert S (Named.init.dropLast) θ := by
  obtain ⟨θ₁, c₁, _⟩ := cert_M_chain S J.chainImage seed_valid calls.1 (seed_cert S ord orb)
  obtain ⟨θ₂, c₂, _⟩ := cert_M_chain S J.chainImage first_valid calls.2.1 c₁
  obtain ⟨θ, c, _⟩ := cert_M_chain S J.chainImage second_valid calls.2.2 c₂
  have cf := (cert_dropLast c (by decide)).1
  exact ⟨θ, by simpa [third] using cf⟩

end LogicUnity.CrossRepo.ReflectionCompletion.InitPrefix

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.InitPrefix.calls
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.InitPrefix.init_dropLast_cert
