import R1Calculator.Ordinal
import R1Calculator.Patterns
import R1Calculator.Correctness
import OriginalProblems.Patterns
import Proofs.III25.DyadicLD
import Proofs.III25.DyadicRecurrence

/-!
# LogicUnity.Imports

Smoke-checks and documents the prebuilt upstream Lean 4 foundations imported
read-only from `logic-lineages-papers` (`R1Calculator`) and `logic-lineages`
(`OriginalProblems.Patterns`, `Proofs.III25`).
-/

namespace LogicUnity.Imports

-- Carlson pure R₁ calculator (below ε₀)
#check @R1Calculator.principalSum
#check @R1Calculator.endpoint
#check @R1Calculator.PureR1.R1_iff_global
#check @R1Calculator.PureR1.endpoint_semantic
#check @R1Calculator.PatternData.Valid

-- Multi-order patterns of resemblance (R₁, R₂, R₃, ...)
#check @OriginalProblems.Patterns.presents
#check @OriginalProblems.Patterns.pattern
#check @OriginalProblems.Patterns.covers
#check @OriginalProblems.Patterns.valueIs

-- Dyadic Laver tables Aₑ, left self-distributivity, and Dougherty–Jech hypothesis
#check @Proofs.III25.value
#check @Proofs.III25.value_range
#check @Proofs.III25.dyadic_left_distrib
#check @Proofs.III25.dyadicPeriod
#check @Proofs.III25.SourceUnbounded
#check @Proofs.III25.sourceUnbounded_iff_periods_unbounded

end LogicUnity.Imports
