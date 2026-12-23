# RECOVER — reduction to a single-point forward-order profile (2026-12-22 17:23 CST)
Claim: 2026-12-22-1457-dot-recover-full-observations.md (ongoing).

**Lean checked, abstract:** A finite signed graph/order observation decomposes into a common weak system plus a finite list of strict comparisons. Elementary strictly monotone binary pairing lets us realize the strict comparisons separately and merge their solutions, preserving all weak comparisons. On the lower-image action, every weak column is the supremum of finite path values; any strict witness can be recovered on ONE column anchored at an original input. Braid and threshold transport normalize every path to one pair of codes. A successor seed at a continuity point makes the target column's strictness test equivalent to ordinary forward-image comparisons on that original seed; no simultaneous matching of distinct points or inverses is required. Named-cut anchors transfer boundedness. The central checked theorem is DotRecoverFullOnePointReduction.full_transfer, under the explicit SeedEncoding, original/lower finite-age comparison transfer, pairing and one-point profile hypotheses. DotRecoverFullWithIdentity.closed adjoins the identity to the compiler algebra.

**Hand proof / actual specialization pending:** use the seed succ(omega*(x+1)) (omega fixed by every Strong code) and pairing (x+1)*(y+1). Cofinality of the finite tail of omega*(x+1), plus elementary preservation of +, multiplication and finite ordinals, gives the required continuity. To transfer a lower-image weak pattern back to the original action, choose a high left composition factor, so the left-app codes fix all original inputs and predecessors. Lower-image transport yields exact actual copies of each image in the lower-action pattern, and application reflection transfers the comparisons back. Actual Lean specialization is still being worked on; the abstract implications do not establish the needed single-point profile agreement between arbitrary movers. The unconditional full RECOVER remains open.

The transition is substantive: it replaces a multivariable matching problem by ONE forward orbit profile (all term comparisons plus named bounds), rather than adding finite cases. The single-point profile can itself be infinite; finite profile transfer does not imply it by compactness in the fixed well-order. The next objective is a genuine existence/obstruction result for those profiles.

The lower-image quotient also inherits the exact equalizer/range law, braid, threshold transport and LD indefinitely. This is independent of the single-point transfer. The only actual specialization verified absolute so far in this sequence is Powers (separate earlier memo); do not count the pending actual modules as proved.

Absolute inbox Lean receipts:

## OrdinalCap
'LogicUnity.CrossRepo.DotRecoverFullOrdinalCap.capComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrdinalCap.top_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrdinalCap.bot_value' depends on axioms: [propext, Classical.choice, Quot.sound]

## ThresholdMonoid
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullThresholdMonoid.lean:24:6: warning: Variable name `a` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotRecoverFullThresholdMonoid.ceiling_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullThresholdMonoid.ceiling_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullThresholdMonoid.pull_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullThresholdMonoid.prefixed_pulls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## GapQuotient
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullGapQuotient.lean:65:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullGapQuotient.preserves_range`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotRecoverFullGapQuotient.lower_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullGapQuotient.preserves_range' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRecoverFullGapQuotient.gap_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullGapQuotient.gap_compare' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullGapQuotient.lower_braid' depends on axioms: [propext, Classical.choice, Quot.sound]

## LowerAction
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullLowerAction.lean:136:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullLowerAction.reflects_of_LD`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotRecoverFullLowerAction.lower_range_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullLowerAction.lower_transports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullLowerAction.reflects_of_LD' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRecoverFullLowerAction.ClosedAction.iterate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## LowerAge
'LogicUnity.CrossRepo.DotRecoverFullLowerAge.lift_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullLowerAge.lower_to_applied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullLowerAge.original_to_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## StrictSuperposition
'LogicUnity.CrossRepo.DotRecoverFullStrictSuperposition.Pairing.weak_merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullStrictSuperposition.Pairing.strict_merge_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullStrictSuperposition.Pairing.strict_merge_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullStrictSuperposition.Pairing.superpose_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## OrdinalPairing
'LogicUnity.CrossRepo.DotRecoverFullOrdinalPairing.pair_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrdinalPairing.pair_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## WeakPaths
'LogicUnity.CrossRepo.DotRecoverFullWeakPaths.adjoint_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullWeakPaths.Graph.column_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullWeakPaths.Graph.strict_column' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullWeakPaths.Graph.strict_column_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## BoundedPaths
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullBoundedPaths.lean:14:46: warning: Variable name `y` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullBoundedPaths.lean:19:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullBoundedPaths.adjoint_lub`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullBoundedPaths.lean:30:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullBoundedPaths.adjoint_mono`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullBoundedPaths.lean:31:6: warning: Variable name `x` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullBoundedPaths.lean:31:8: warning: Variable name `y` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotRecoverFullBoundedPaths.adjoint_lub' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRecoverFullBoundedPaths.Graph.column_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullBoundedPaths.Graph.strict_own' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullBoundedPaths.Graph.strict_path_backward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## LimitSeed
'LogicUnity.CrossRepo.DotRecoverFullLimitSeed.lower_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullLimitSeed.lower_idempotent_at_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullLimitSeed.pull_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullLimitSeed.lower_pull_lt' depends on axioms: [propext, Classical.choice, Quot.sound]

## LargeSeed
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullLargeSeed.lean:17:2: warning: `push_neg` has been deprecated. Prefer using `push Not` instead.
If you'd rather continue using `push_neg` in your project, you can implement it as follows:
```
open Lean.Parser.Tactic in
macro "push_neg" cfg:optConfig loc:(location)? : tactic =>
  `(tactic| push $cfg:optConfig Not $[$loc]?)
```
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullLargeSeed.lean:14:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullLargeSeed.not_limit_has_prev`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullLargeSeed.lean:21:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullLargeSeed.large_of_prev`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotRecoverFullLargeSeed.lower_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullLargeSeed.lower_pre_large' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullLargeSeed.lower_pull_large' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## SuccessorSeed
'LogicUnity.CrossRepo.DotRecoverFullSuccessorSeed.successor_pull_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## OneSeedPaths
'LogicUnity.CrossRepo.DotRecoverFullOneSeedPaths.walk_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOneSeedPaths.pull_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOneSeedPaths.path_image_compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOneSeedPaths.single_column_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## WeakComparisonTransfer
'LogicUnity.CrossRepo.DotRecoverFullWeakComparisonTransfer.graph_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullWeakComparisonTransfer.weak_strict_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## WithIdentity
'LogicUnity.CrossRepo.DotRecoverFullWithIdentity.extend_transports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullWithIdentity.closed' depends on axioms: [propext, Classical.choice, Quot.sound]

## OnePointReduction
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOnePointReduction.lean:36:32: warning: Variable name `y` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotRecoverFullOnePointReduction.profile_of_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOnePointReduction.full_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
