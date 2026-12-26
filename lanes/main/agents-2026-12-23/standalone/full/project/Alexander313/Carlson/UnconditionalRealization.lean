-- Origin: alexander-open-problems-results, module Alexander313.Carlson.UnconditionalRealization; 32 of 86 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic.DeriveEncodable
import Alexander313.Carlson.FairOrdinalRealization
import Alexander313.Carlson.Tallness

/-! # UnconditionalRealization

10 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.PatternRealization:
`Alexander313.Carlson.PatternRealization`, `ofPattern`, `bound`, `label`, `seed_isIso`, `seed_covering`,
`seed_minimal`, `seed_label_lt_bound`.
-/

noncomputable section

namespace Alexander313.Carlson

open Ordinal Cardinal

theorem exists_fair_ordinalRealization_of_pattern (P : Str ℚ) (hP : P.IsPattern) :
    ∃ S : GeneratingSequence ℚ, S.stage 0 = P ∧ S.Fair ∧
      Nonempty (GeneratingSequence.OrdinalRealization S) :=
  GeneratingSequence.exists_fair_ordinalRealization P hP (every_pattern_covered P hP)

/-- A fair initial-segment realization preserving its given finite seed. -/
structure PatternRealization (P : Str ℚ) where
  sequence : GeneratingSequence ℚ
  seed : sequence.stage 0 = P
  fair : sequence.Fair
  ordinal : GeneratingSequence.OrdinalRealization sequence

theorem exists_patternRealization (P : Str ℚ) (hP : P.IsPattern) :
    Nonempty (PatternRealization P) := by
  obtain ⟨S, hzero, hfair, ⟨R⟩⟩ := exists_fair_ordinalRealization_of_pattern P hP
  exact ⟨⟨S, hzero, hfair, R⟩⟩

def PatternRealization.ofPattern (P : Str ℚ) (hP : P.IsPattern) : PatternRealization P :=
  Classical.choice (exists_patternRealization P hP)

namespace PatternRealization

variable {P : Str ℚ} (A : PatternRealization P)

abbrev bound : Ordinal.{0} := A.ordinal.bound

abbrev label : ℚ → Ordinal.{0} := A.ordinal.label

theorem seed_isIso : Str.IsIso P (Str.ofOrdinals (P.U.image A.label)) A.label := by
  simpa only [GeneratingSequence.OrdinalRealization.stagePattern, A.seed] using
    A.ordinal.stage_isIso 0

theorem seed_covering : P.CoveringR A.label := by
  simpa only [A.seed] using A.ordinal.stage_covering 0

theorem seed_minimal {g : ℚ → Ordinal.{0}} (hg : P.CoveringR g)
    {x : ℚ} (hx : x ∈ P.U) : A.label x ≤ g x := by
  apply A.ordinal.label_le_covering 0
  · simpa only [A.seed] using hg
  · simpa only [A.seed] using hx

theorem seed_label_lt_bound {x : ℚ} (hx : x ∈ P.U) : A.label x < A.bound := by
  apply A.ordinal.label_lt_bound
  apply A.sequence.mem_carrier 0
  simpa only [A.seed] using hx

end PatternRealization

end Alexander313.Carlson

end
