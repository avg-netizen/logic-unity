import LogicUnity.CrossRepo.DotWitnessReverseAtomicFiber

namespace LogicUnity.CrossRepo.DotWitnessReverseScalarVerdict

open LogicUnity.TrackA.Raw AppDyadicCritical RealizeCompletion RoadmapFront
open DotWitnessReversePartialCut DotWitnessReversePartialSnoc DotWitnessReverseAtomicVerdict
open DotWitnessReverseAtomicExact DotWitnessReverseAtomicFiber

variable {P : Pat} {k : ℕ}

def ScalarBad (H : Leveled) (P : Pat) (k : ℕ) (S : Row) : Prop :=
  ∃ T t U, S=(T++[t])++U ∧ ∃ C : Cut (cutTape P k T) (k+T.length) [t],
    ∃ xs r, Wedge H C xs r ∧ xs ∉ front H (cutTape P k T) ∧
      cutProject P k T.length xs ∉ front H P

/-- Exact scalar counterexample criterion for general full completion.
No completed chart is needed for the certificate itself; only a valid partial
source, one scalar feasible reply, and comparison against its older charts. -/
theorem full_failure_iff_scalar (s : Step P k) (H : Leveled) :
    ¬ Descends H P k ↔ ScalarBad H P k (ask P k) := by
  rw [full_failure_iff_atomic s H]
  have A : Cut P k (ask P k) := ⟨s.valid,s.fit,s.suit,s.gap.1,s.gap.2⟩
  have Prep : ∀ T t U, ask P k=(T++[t])++U → Cut P k (T++[t]) := by
    intro T t U E
    have C : Cut P k ((T++[t])++U) := E ▸ A
    exact ⟨C.valid,C.fit,C.suit,(List.pairwise_append.mp C.ord).1,
      fun q Q => C.window q (List.mem_append_left _ Q)⟩
  constructor
  · rintro ⟨T,t,U,E,y,Y,G,V⟩
    have P0 := Prep T t U E
    have C := (next_atomic P0).1
    let xs := cutProject (cutTape P k T) (k+T.length) 1 y
    let r := newValue (k+T.length) y
    have W : Wedge H C xs r := (wedge_iff H C).mpr ⟨y,Y,rfl,rfl⟩
    refine ⟨T,t,U,E,C,xs,r,W,G,?_⟩
    dsimp [xs]
    rwa [project_snoc (cut_prefix P0)]
  · rintro ⟨T,t,U,E,C,xs,r,W,G,V⟩
    obtain ⟨y,Y,L,R⟩ := (wedge_iff H C).mp W
    refine ⟨T,t,U,E,y,Y,?_,?_⟩
    · rwa [L]
    · rw [←project_snoc (cut_prefix (Prep T t U E)),L]
      exact V

#print axioms full_failure_iff_scalar

end LogicUnity.CrossRepo.DotWitnessReverseScalarVerdict

