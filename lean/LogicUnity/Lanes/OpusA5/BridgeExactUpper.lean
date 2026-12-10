import LogicUnity.Lanes.OpusA.BridgeReflect
import LogicUnity.Lanes.OpusA5.ReachPrincipalTop

/-!
# LogicUnity.Lanes.OpusA5.BridgeExactUpper

Exact two-sided theorems in the style of `TrackA.bridge_epsilon_zero_exact`, for every
finite shape `a ≤₁ a·k` (`k = m + 2`) and for the principal shape `a <₁ b`:
the application side (Qi's rank of the translated rows, lane OpusA's `bridge_arc_mul`,
`bridge_arc_principal`) and the reflection side (least realization, rows `0, 1`, from the
definition `presents`; lower bound lane OpusA, upper bound this lane) give the same ordinal.
-/

namespace LogicUnity.Lanes.OpusA5

open OriginalProblems.Patterns Ordinal LogicUnity.TrackA.Raw LogicUnity.Lanes.OpusA

/-- **Exact, `a ≤₁ a·(m+2)`**: both sides are `φ(m+1, 0)`. -/
theorem bridge_mul_exact (m : ℕ) :
    HasRankRaw (pat4 (LogicUnity.TrackA.place4 (arcTermSucc (List.replicate m 0))))
        (veblen ((m + 1 : ℕ) : Ordinal.{0}) 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      (∀ k, allowed k → k ≤ 1) →
      IsLeast {a : Ordinal.{0} | 0 < a ∧ R 1 a (a * ((m + 2 : ℕ) : Ordinal))}
        (veblen ((m + 1 : ℕ) : Ordinal) 0) :=
  ⟨(bridge_arc_mul m).1, fun _ _ hR h1 hal => isLeast_reach_mul hR h1 hal m⟩

/-- The same for the canonical relation `canon (· ≤ 1) true` (unconditional). -/
theorem bridge_mul_canon (m : ℕ) :
    HasRankRaw (pat4 (LogicUnity.TrackA.place4 (arcTermSucc (List.replicate m 0))))
        (veblen ((m + 1 : ℕ) : Ordinal.{0}) 0) ∧
    IsLeast {a : Ordinal.{0} | 0 < a ∧
        Proofs.N27.canon (· ≤ 1) true 1 a (a * ((m + 2 : ℕ) : Ordinal))}
      (veblen ((m + 1 : ℕ) : Ordinal) 0) :=
  ⟨(bridge_arc_mul m).1, canon_isLeast_reach_mul m⟩

/-- **Exact, `a <₁ b` with `b` additively principal**: both sides are `φ(ω, 0)`. -/
theorem bridge_principal_exact :
    HasRankRaw (pat4 (LogicUnity.TrackA.place4 (arcTerm [1]))) (veblen ω 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      (∀ k, allowed k → k ≤ 1) →
      IsLeast {a : Ordinal.{0} | 0 < a ∧ ∃ b, a < b ∧ IsPrincipal (· + ·) b ∧ R 1 a b}
        (veblen ω 0) :=
  ⟨bridge_arc_principal.1, fun _ _ hR h1 hal => isLeast_reach_principal hR h1 hal⟩

/-- The same for the canonical relation (unconditional). -/
theorem bridge_principal_canon :
    HasRankRaw (pat4 (LogicUnity.TrackA.place4 (arcTerm [1]))) (veblen ω 0) ∧
    IsLeast {a : Ordinal.{0} | 0 < a ∧ ∃ b, a < b ∧ IsPrincipal (· + ·) b ∧
      Proofs.N27.canon (· ≤ 1) true 1 a b} (veblen ω 0) :=
  ⟨bridge_arc_principal.1, canon_isLeast_reach_principal⟩

end LogicUnity.Lanes.OpusA5

#print axioms LogicUnity.Lanes.OpusA5.bridge_mul_exact
#print axioms LogicUnity.Lanes.OpusA5.bridge_mul_canon
#print axioms LogicUnity.Lanes.OpusA5.bridge_principal_exact
#print axioms LogicUnity.Lanes.OpusA5.bridge_principal_canon
