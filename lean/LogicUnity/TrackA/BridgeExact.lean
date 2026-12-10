import LogicUnity.Lanes.OpusA.BridgeReflect
import LogicUnity.Lanes.OpusA3.UpperBlock

/-!
# LogicUnity.TrackA.BridgeExact

The first exact two-sided theorem of the bridge above `ω^ω` (A-R42): the reflection-side
pattern `a ≤₁ a·2` and its translation (the rows `N(0) N(3) C(3,4) N(5)` after the base)
determine the same ordinal `ε₀` — on the reflection side as the least realization
(lanes OpusA lower bound, OpusA3 upper bound, from the definition `presents` with rows 0
and 1), on the application side as Qi's rank of the literal rows.
-/

namespace LogicUnity.TrackA

open OriginalProblems.Patterns Ordinal LogicUnity.TrackA.Raw LogicUnity.Lanes.OpusA
  LogicUnity.Lanes.OpusA3

theorem bridge_epsilon_zero_exact :
    HasRankRaw (pat4 (place4 (arcTermSucc []))) (veblen 1 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      (∀ k, allowed k → k ≤ 1) →
      IsLeast {a : Ordinal.{0} | 0 < a ∧ R 1 a (a + a)} (veblen 1 0) := by
  refine ⟨?_, fun allowed R hR h1 hal => isLeast_reach_double hR h1 hal⟩
  have := (bridge_arc_mul 0).1
  simpa using this

/-- The same for the canonical relation `canon (· ≤ 1) true` (unconditional). -/
theorem bridge_epsilon_zero_canon :
    HasRankRaw (pat4 (place4 (arcTermSucc []))) (veblen 1 0) ∧
    IsLeast {a : Ordinal.{0} | 0 < a ∧ Proofs.N27.canon (· ≤ 1) true 1 a (a + a)} (veblen 1 0) :=
  ⟨bridge_epsilon_zero_exact.1,
    bridge_epsilon_zero_exact.2 _ _ (Proofs.N27.presents_canon _ _) (by decide) (fun _ h => h)⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.bridge_epsilon_zero_exact
#print axioms LogicUnity.TrackA.bridge_epsilon_zero_canon
