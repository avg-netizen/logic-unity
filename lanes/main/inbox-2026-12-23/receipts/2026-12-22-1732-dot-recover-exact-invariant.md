# RECOVER — exact single-point path-test invariant (17:32 CST)
Claim: 2026-12-22-1457-dot-recover-full-observations.md (ongoing).

**Lean checked, abstract exact iff:** DotRecoverFullExactInvariant.invariant_iff. Under the explicit closed-action, seed, named-cut, lower/original age and pairing/fixed-point interfaces, full finite signed graph-age inclusion between two actions is equivalent to inclusion of a particular family of successful SINGLE-point tests. Thus the earlier sufficient complete one-point-profile transfer hypothesis is no longer necessary: only successes of the following tests need agree.

A test is a finite syntactic weak comparison network W and one strict comparison e. Choose a single point x, one starting vertex p, one named cap n, and one path q to the strict target vertex. Every finite path r normalizes syntactically to a pair (a_r,b_r) of compiler codes, using only composition and application. Require every path's original numerator b_r(x) to be strictly below the named cut with index a_r(n). And require the chosen target path to beat every source path for the strict comparison, after translating the threshold comparisons to ordinary forward code comparisons on x by ExactColumn.less. No simultaneous tuple, inverse-image or closure ordinal occurs in Test. All paths and their normal forms are defined by finite edge syntax; the quantification over paths is countable and may be infinite. Necessity extracts a single weak column from an encoded solution; sufficiency takes bounded suprema of path values and uses the successor continuity seed to prevent a false strict witness from being approached cofinally. Separate strict witnesses merge by elementary ordinal pairing.

**Lean checked ordinal arithmetic interface:** DotRecoverFullOrdinalSeed gives the seed encoding succ(omega*(x+1)) and pairing (x+1)*(y+1) on any ordinal cut with cofinal arithmetic-closed named cuts, provided the actual action preserves ordinary arithmetic. DotRecoverFullGraphComparison transfers arbitrary comparisons using a finite enlargement of the graph tuple; DotRecoverFullIdentityAge adjoins identity without changing this transfer. DotRecoverFullProfileCriterion.profile_suffices gives the earlier sufficient profile theorem with graph observations, whereas ExactInvariant gives the exact test-success iff.

**Actual confirmed**: DotRecoverFullMixedActual now passes the required absolute checker with all four clean receipts: on all tuples in a common sufficiently deep power image, the full finite mixed compiler action age agrees between unrelated movers, even at different ranks. The first-image obstruction shows this is not enough for the whole age (the generator and its self-app agree in the first image but differ at the critical point). Actual full-interface specialization still under checking; no claim that arbitrary movers realize the same tests yet.

This qualifies as an exact invariant conditional on the stated action interfaces, not a decision procedure or unconditional equality. The remaining question is whether test success can be determined from critical table data, or whether some test distinguishes movers. No finite-case sweep is needed.

Absolute inbox receipts:

## OrdinalSeed
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrdinalSeed.lean:44:2: warning: try 'simp' instead of 'simpa'

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
'LogicUnity.CrossRepo.DotRecoverFullOrdinalSeed.base_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrdinalSeed.encoding' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrdinalSeed.pairing' depends on axioms: [propext, Classical.choice, Quot.sound]

## ComparisonAge
'LogicUnity.CrossRepo.DotRecoverFullComparisonAge.strict_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullComparisonAge.comparison_of_constraints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## GraphComparison
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullGraphComparison.lean:15:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullGraphComparison.left_mem`:
  FI
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit FI in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullGraphComparison.lean:19:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullGraphComparison.right_mem`:
  FI
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit FI in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotRecoverFullGraphComparison.comparison_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullGraphComparison.weak_strict_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## IdentityAge
'LogicUnity.CrossRepo.DotRecoverFullIdentityAge.lower_some' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullIdentityAge.extend_age' depends on axioms: [propext, Classical.choice, Quot.sound]

## ProfileCriterion
'LogicUnity.CrossRepo.DotRecoverFullProfileCriterion.profile_suffices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## ExactColumn
'LogicUnity.CrossRepo.DotRecoverFullExactColumn.test_of_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullExactColumn.lower_of_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## ExactInvariant
'LogicUnity.CrossRepo.DotRecoverFullExactInvariant.success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullExactInvariant.invariant_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## MixedActual
'LogicUnity.CrossRepo.DotRecoverFullMixedActual.code_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullMixedActual.tail_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullMixedActual.tail_observes_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullMixedActual.proper_image_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
