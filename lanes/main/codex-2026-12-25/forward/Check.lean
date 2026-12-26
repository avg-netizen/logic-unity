import LogicUnity.CrossRepo.CodexForwardMiddle
import LogicUnity.CrossRepo.CodexForwardOrigin
import LogicUnity.CrossRepo.CodexForwardMidpoint
import LogicUnity.CrossRepo.CodexForwardSmall
import LogicUnity.CrossRepo.CodexForwardGreatest

open LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.CrossRepo
open LogicUnity.CrossRepo.AppDyadicCritical (Leveled)

-- Expand Universal directly to check its original quantifiers.
example (H : Leveled) :
    ¬ (∀ P k, Step P k → ∀ xs ∈ RoadmapFront.front H P,
      forward H P k xs ∈ RoadmapFront.front H (target P k)) :=
  Raised.not_universal H

#print DyadicTests.Universal
#check Raised.counterexample
#check Raised.failures
#check Raised.streak
#check Raised.Range.strict_failure
#check Raised.Range.greatest_fit
#check Raised.Range.greatest_least
#check Raised.FirstLive.unique_good
#check Raised.Range.ambiguous_iff
#print axioms Raised.counterexample
#print axioms Raised.not_universal
#print axioms Raised.failures
#print axioms Raised.streak
#print axioms Raised.Range.strict_failure
#print axioms Raised.Range.greatest_fit
#print axioms Raised.Range.greatest_least
#print axioms Raised.FirstLive.unique_good
#print axioms Raised.Range.ambiguous_iff
#print axioms Raised.nested_quarter
#print axioms Raised.column_unique
#print axioms Raised.Range.window_iff
#print axioms Raised.Range.capped_iff
#print axioms Step.forward_below_double
#print axioms Step.double_failure
#print axioms Step.double_block
#print axioms Step.forward_double_power
#print axioms Step.forward_return
#print axioms Middle.output_seed
#print axioms Middle.seed_front
#print axioms Raised.four_every
#print axioms Raised.eight_every
#print axioms Raised.Range.pass_first_eight
#print axioms Raised.Range.sixteen_iff_three
#print axioms Raised.Range.sixteen_only_offset
#print axioms Raised.ExactCut.inner
#print axioms Raised.Range.bad_iff_shifted
#print axioms Raised.Range.four_compare
#print axioms Raised.Range.four_iff_shifted
#print axioms Raised.Range.shifted_failure
#print axioms Raised.Range.four_iff_cell
#print axioms Raised.relative_to_alt
#print axioms Raised.earlier_iff_cell
#print axioms Raised.Range.bad_window_iff
#print axioms Raised.Range.window_residue
#print axioms Raised.Frame.no_previous
#print axioms Raised.Range.offset_fit
#print axioms Raised.Range.offset_failure
#print axioms Raised.Range.window_cell_failure
