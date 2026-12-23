# RECOVER: finite signed observations reduce to a unary scalar program
Claim 2026-12-22-1457-dot-recover-full-observations.

Grade: Lean-checked abstract reduction, all modules below checked via absolute inbox paths. Actual ordinal-cap specialization is being developed; no full RECOVER claim.

## Exact elimination

A finite signed graph/order observation becomes a finite network of monotone unary lower bounds on an ordinal interval capped by a top/failure point. Each order inequality is a lower bound, each graph equation is two weak lower bounds, and each negative graph edge is oriented to one strict inequality using its source witness. Weak and strict inverse thresholds are total on this capped order. A distinguished sink dominates every coordinate, so a sink below top means all values are admissible.

For eliminating variable p, let L be the maximum of its constant and incoming lower bounds, F its unary self-loop, and cl_F(L) the least prefixed point of F above L. This is the minimum possible p for the retained coordinates. Because all outgoing functions are monotone, substitution of this minimum is exact. Unary monotone maps distribute over finite maxima, so all new constraints still have unary edge form. Recursively eliminate until the sink alone remains. Its minimal value is a finite syntactic expression in primitives, composition, maximum, and unary least-prefixed-point closure. This is not a finite-iteration approximation: closure may require transfinite iteration. The inequality of the scalar value against top is exactly satisfiability of the original signed graph/order pattern.

The theorem FiniteAgeScalar.age_transfer constructs a single compiled constraint list from an arbitrary finite source tuple and arbitrary finite list of code actions, preserving every strict order and positive/negative graph observation. A shared scalar success predicate for the capped actions consequently gives full finite age equality. This reduces the multivariable problem to a genuinely narrower scalar question; it does not assume that the scalar predicate is already common.

## Relation to existing mathematics

Thomas Jech, *Large ordinals*, [arXiv math/9411207](https://arxiv.org/abs/math/9411207), §§1, 3, 4, studies the closure of critical names under weak inverse thresholds and the related supremum-of-image ordinals. His exact descriptions are conditional on the Threshold Hypothesis; uniqueness has an additional hypothesis. The present reduction does not use those conjectures. It identifies which extra structure beyond weak threshold closure is needed: strict thresholds and least prefixed points of scalar compositions/maxima. In particular, simply proving a description of Jech's Ω does not by itself prove full RECOVER. The next target is a structural analysis of scalar closure and its rank-invariance, possibly normalizing compositions using the braid law and elementary transport of thresholds.

## Earlier root reduction

The braid law also gives an equivalence relation on points by common future image. Each connected component has a least ordinal representative. Their components are countable for a countable code set, so least orbit roots are cofinal below every large initial prelimit cut. On a root the exact range/equalizer test reduces to fixedness. The complete forward-order profile of a finite family of least roots suffices to recover all arbitrary points and negative graph observations by localization. Under successor preservation/reflection, finite successor colors give distinct root components with exact lexicographic forward comparisons. These theorems refine the same full-age problem, without asserting arbitrary root profiles are already known.

## Checked deliverables

UnaryClosure, ConstraintElimination, ScalarProgram, CappedAction, FiniteGraphTest, FiniteAgeScalar. Also OrbitRoots, OrbitRootSupply, RootColors, OreClosure. Actual first composition-power transfer checked separately in DotRecoverFullPowers.lean.

```text
'LogicUnity.CrossRepo.DotRecoverFullUnaryClosure.close_prefixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullUnaryClosure.close_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullUnaryClosure.mono_max_sup_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullConstraintElimination.Network.eliminate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullConstraintElimination.rootValue_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullConstraintElimination.rootValue_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullScalarProgram.eval_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullScalarProgram.ExprNetwork.scalar_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullScalarProgram.ExprNetwork.scalar_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullScalarProgram.ExprNetwork.universal_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullCappedAction.weak_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullCappedAction.strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullCappedAction.constraint_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullFiniteGraphTest.combine_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullFiniteGraphTest.network_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullFiniteGraphTest.graph_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullFiniteGraphTest.graph_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullFiniteAgeScalar.age_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullOrbitRoots.connected_trans' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRecoverFullOrbitRoots.root_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitRoots.root_eq_range_at_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitRoots.root_equalizer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitRoots.full_transfer_of_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullOrbitRootSupply.connected_countable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitRootSupply.root_cofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullRootColors.Successors.next_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullRootColors.Successors.root_color' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullRootColors.Successors.color_compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullRootColors.Successors.color_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullOreClosure.forward' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRecoverFullOreClosure.inverse' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRecoverFullOreClosure.common_denominator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOreClosure.common_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOreClosure.localized_range_family' depends on axioms: [propext, Classical.choice]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullPowers.system' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullPowers.act_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullPowers.power_observes_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
