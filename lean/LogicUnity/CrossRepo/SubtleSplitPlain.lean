import LogicUnity.CrossRepo.SubtleSplitClub
import LogicUnity.CrossRepo.SubtlePlainCalls

/-! The ZFC dichotomy without completion.

For the facts `Act` (finite positive reflection only, A-R1233) the relevant assignment is
`types`, which is computed by recursion on ordinals from finite sets alone.  So:

* `plain_or_split`: in ZFC, either every valid clean pattern has a rank and plain calls terminate
  on every valid pattern, or a subset of `ω₁` derived from `types` is stationary and
  co-stationary. -/

namespace LogicUnity.CrossRepo.SubtleOmega

open LogicUnity.CrossRepo.RnKunenCoiterationFodor
open LogicUnity.CrossRepo.SubtleReflection
open Cardinal

universe u

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA8

section General

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

omit [WellFoundedLT Ω] in
theorem homogFor_of_chartFor {A : List Ω → Set (List Ω × ℕ)} {X : ℕ → Ω} (H : ChartFor A X)
    (N : ℕ) : HomogFor A N X :=
  ⟨fun _ _ ij _ => H.1 ij, fun I J pI pJ IJ _ => H.2 I J pI pJ IJ⟩

end General

/-- **ZFC dichotomy for everything except completion.** -/
theorem plain_or_split :
    ((∀ P : Pat, Valid P → Clean P → Ranked P) ∧ ∀ P : Pat, Valid P → Acc PlainStep P) ∨
      ∃ p m k s,
        IsStationary (derived (clubOn reg1 unc1 Set.univ) (fun t => (p, m) ∈ types t) k s) ∧
        IsStationary (derived (clubOn reg1 unc1 Set.univ) (fun t => (p, m) ∈ types t) k s)ᶜ := by
  let M := clubNormal reg1 unc1 (univ_stationary unc1)
  by_cases D : ∀ q : List (RnKunenCoiterationFodor.Pt (aleph 1 : Cardinal.{0})) × ℕ, Decides M.F fun t => q ∈ types t
  · obtain ⟨X, H⟩ := M.chart_of_decides (A := types) D
    refine Or.inl ⟨fun P v cl => ?_, fun P v => ?_⟩
    · exact ReflectionCertificates.CleanRows.clean_ranked_of_cert (cleanSystem _) v cl
        (clean_cert_of_homog v (homogFor_of_chartFor H _))
    · exact plain_acc_of_cert _ v (cert_of_homog v (homogFor_of_chartFor H _))
  · simp only [Decides] at D
    push Not at D
    obtain ⟨⟨p, m⟩, k, s, h1, h2⟩ := D
    refine Or.inr ⟨p, m, k, s, ?_, ?_⟩
    · have := stationary_of_notMem (hθ := reg1) (hω := unc1) h2
      rwa [compl_compl, Set.univ_inter] at this
    · have := stationary_of_notMem (hθ := reg1) (hω := unc1) h1
      rwa [Set.univ_inter] at this

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.plain_or_split
