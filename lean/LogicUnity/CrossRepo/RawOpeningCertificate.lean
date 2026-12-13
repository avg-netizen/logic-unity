import LogicUnity.CrossRepo.RawThreePairFirst

/-! Certificate for the two complete native openings. Each
no-write step checks the copy plus local stability. Each
one-insertion step uses the parametric Stages.grow theorem.
The rank argument does not depend on native_decide. -/
namespace LogicUnity.CrossRepo.RawOpeningCertificate
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawThreePairFirst RawBLPWellFormed
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
variable {P Q R : Pat} {n k : ℕ}

theorem one (h : Raw.case P=.M ∧ M P=some Q) :
    mChain 1 P=some Q := by rw [mChain,if_pos h.1,h.2,Option.bind_some,mChain]

theorem ordinary (h : Raw.case P=.M) (c : copied P=some Q) (s : Stable Q) :
    mChain 1 P=some Q :=
  one ⟨h,M_of_triv c (by simpa only [List.append_nil] using s [])⟩

theorem mChain_concat (h₁ : mChain n P=some Q) (h₂ : mChain k Q=some R) :
    mChain (n+k) P=some R := by
  induction n generalizing P with
  | zero =>
    have eq : P=Q := Option.some.inj h₁
    simpa [eq] using h₂
  | succ n ih =>
    simp only [mChain] at h₁
    split at h₁
    · rename_i e
      obtain ⟨S,step,cont⟩ := Option.bind_eq_some_iff.mp h₁
      rw [Nat.succ_add,mChain,if_pos e,step,Option.bind_some]
      exact ih cont
    · contradiction


end LogicUnity.CrossRepo.RawOpeningCertificate
