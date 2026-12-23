# RECOVER: localization by arbitrary compiler-code preimages
Claim 2026-12-22-1457-dot-recover-full-observations.
Grade: Lean-checked abstract localization theorem and universal finite radix-tree comparison/action calculus, absolute inbox paths. Actual rank specializations are scratch pending the slow host's import/build.

The key new mechanism does not require codes to preserve the generator's critical sequence. Suppose two ordered actions have a shared subaction M, agree on its comparisons, and satisfy both the Laver braid identity (a·b)∘a=a∘b and the exact range law x∈rng(a) iff a(x)=(a·a)(x). The latter has an actual rank-object proof in JointPinsWellorderPieceObject.same_read_iff and an ordinal-level reflection proof in the current RECOVER work. The abstract theorem proves:

- A common numerator m belongs to the range of a code a in one realization iff it does in the other.
- Any two defined fractions (a,m),(b,n) compare exactly by comparing (a·b)(m) with a(n) in M; their preimages have a common left denominator through the braid identity.
- Forward action of any code w sends a fraction (a,m) to (w·a,w(m)).
- The enlarged actions have exactly the same full signed observations, simultaneously for all compiler codes and arbitrary tuple size, on every tuple whose individual points map into M by some code. This is not just a graph embedding in one direction or a finite bound.

This gives a structural path to partial inverse closure of the entire common arithmetic subaction, not just generator power images. With composition, finite tuples in the localization can in fact be brought into M by one common code. The closure theorem is under a separate check.

The independent finite radix-tree theorem constructs a universal ordered arithmetic subaction candidate: natural literals and finite trees headed by a named critical base, with every child below the base. A length header separates different-length radix words. Exact order and equality hold across any two strictly increasing sequences of large ordinal cuts closed under finite sums and products, and arbitrary strictly increasing index actions preserve validity and have the same signed observations. The actual arithmetic interpretation uses all named critical points, not just the original kappa sequence, and arbitrary mixed codes act by their canonical table index maps.

**Limit:** this localization is not yet shown to meet every finite full observation type. In particular the actual ordinal domain can be much larger than the countable family of finite arithmetic trees and their code preimages. The desired missing theorem is finite-age universality, not pointwise surjectivity. No claim of full RECOVER is made.

Verified deliverables: DotRecoverFullUniversalTerms.lean, DotRecoverFullUniversalTermAction.lean, DotRecoverFullOreAge.lean.

```text
'LogicUnity.CrossRepo.DotRecoverFullUniversalTerms.value_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullUniversalTerms.node_short' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullUniversalTerms.compare_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullUniversalTermAction.rename_valid' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullUniversalTermAction.signed_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullUniversalTermAction.map_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullOreAge.Shared.range_iff' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRecoverFullOreAge.Shared.frac_order' depends on axioms: [propext, Classical.choice]
'LogicUnity.CrossRepo.DotRecoverFullOreAge.Shared.frac_graph' depends on axioms: [propext, Classical.choice]
'LogicUnity.CrossRepo.DotRecoverFullOreAge.Shared.localization_transfer' depends on axioms: [propext, Classical.choice]
```
