-- Origin: logic-unity, module LogicUnity.CrossRepo.RnFirstPairWitness; 3 of 468 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The actual pure-R₂ first pair: `ε₀·ω <₂ ε₀·(ω+1)`

Under `presents (· ≤ 2) false rows` alone,

  `rows 2 (ε₀·ω) (ε₀·ω + ε₀)`.

Below `ε₀·(ω+1)` row two is diagonal (sharp target bound), so the defining
Σ₂-equivalence reduces to the pure-R₁ language. There, Σ₀ and Σ₁ follow from
`ε₀·ω ≤₁ ε₀·ω+ε₀`, and Σ₂ is a two-sided back-and-forth: the top block
`[ε₀·ω, ε₀·ω+ε₀)` is exchanged with a finite block `[ε₀·M, ε₀·(M+1))` above
all relevant lower points, and conversely arbitrary universal witnesses in
`[ε₀·N, ε₀·ω)` are folded into the top block by ε₀-universality.
Crossing edges are controlled by the epsilon-block periodicity laws.

Corollaries: a proper pair exists, the canonical first coordinates are
exactly `ε₀·ω` and `ε₀·(ω+1)`, and every finite ordinary Candidate A
wrapper is calibrated, with no remaining numerical premise.
-/

namespace LogicUnity.CrossRepo.RnFirstPairWitness

open Classical Ordinal OriginalProblems.Patterns

open scoped Ordinal

/-- The de Bruijn environment extension used by `sigma`. -/
def push (k : ℕ) (x : Fin k → Ord) (v : ℕ → Ord) : ℕ → Ord :=
  fun i => if h : i < k then x ⟨i, h⟩ else v (i - k)

end LogicUnity.CrossRepo.RnFirstPairWitness
