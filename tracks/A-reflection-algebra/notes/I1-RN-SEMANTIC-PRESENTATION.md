# I1-RN-SEMANTIC-PRESENTATION — the pure-R1 semantic bridge

2026-12-14. Candidate A / R_n correspondence.
Completed task: identify the pure-R1 calculator's semantic relation with
the first row of the repository's pure order-one presentation.

## Result and grade

**Lean, checked:** `lean/LogicUnity/CrossRepo/RnSemanticPresentation.lean`.

For every ordinal row system R satisfying

    OriginalProblems.Patterns.presents (· ≤ 1) false R,

the first row agrees globally with the calculator's recursively constructed
pure-R1 relation:

    R 1 a b ↔ R1Calculator.PureR1.R1 a b.

The public theorem is `first_iff_pureR1`. The stronger function equality is
`first_eq_pureR1`. The named canonical presentation from N27 satisfies the
same equation by `canonical_first_iff`.

No ordinal calibration, least-pair bound, finite-chain supplier, or
literature assertion is an argument to this bridge. The only hypothesis is
the existing semantic presentation equation.

## Why an explicit bridge was needed

Two implementations already existed:

| Implementation | Variables | Quantifier convention | Matrix language |
|---|---|---|---|
| `OriginalProblems.Patterns` | Natural indices with an explicit scope predicate | A witness block is prepended to the parameters; one block evaluates an existential quantifier followed by a negated matrix | Equality, order, permitted rows, optional addition, negation, conjunction |
| `R1Calculator.PureR1` | Finite indices in a typed matrix | Parameters precede the existential witnesses | False, equality, order, the first relation, negation, conjunction, disjunction |

Both define full Boolean Sigma-one elementarity. The different encodings
prevented directly applying the calculator's proved ordinal theorems to
the multi-row presentation. There was no existing equivalence found in
the inspected modules.

## Proof

The new module defines translations in both directions and proves their
truth preservation.

`toTyped` translates a scoped natural-index matrix, allowing an arbitrary
variable permutation. Row 0 becomes ordinary order, row 1 becomes the
calculator's relation symbol, and unavailable rows and the disabled
addition graph become false. This uses the presenting equation for row 0.

`toRaw` translates the typed Boolean matrix back to natural indices.
Disjunction is expressed using conjunction and negation. The false
formula is represented by the negation of a self-equality.

The slot maps `rawSlot` and `typedSlot` implement the two orders of
parameters and witnesses. `sigma_toRaw` and `sigma_toTyped` then identify
truth of the corresponding one-block formulas.

The typed language has false formulas even when there are no variables.
The natural-index language has no nullary atom, so its self-equality
encoding of false requires a nonempty scope. The proof handles every
zero-witness typed formula directly, without introducing a dummy element.
This preserves empty structures and empty tuples.

`oneElementary_iff` establishes equivalence of the complete elementarity
conditions. The existing `PureR1.R1_unique` theorem identifies any relation
satisfying that recursive Sigma-one equation with the constructed
`PureR1.R1`. Applying it to row 1 yields the global result.

## API

All declarations below are in
`LogicUnity.CrossRepo.RnSemanticPresentation`.

| Declaration | Statement |
|---|---|
| `oneElementary_iff` | With row 0 interpreted as order, the two full Sigma-one elementarity predicates are equivalent. |
| `first_eq_pureR1` | A pure order-one presenting system has first row equal to the calculator's R1 as a function. |
| `first_iff_pureR1` | The pointwise equivalence used by downstream proofs. |
| `canonical_first_iff` | The canonical N27 pure order-one presentation agrees with the calculator globally. |

## Consequence for the extent gap

The previously explicit low-realization supplier can now use actual
calculator theorems through this proved bridge. In combination with the
separate initial-language-reduct theorem, a pure-R2 first row below a
stated first-pair threshold can be identified with this same calculator
relation. The finite low-chain construction can then be transferred to
the R2 presentation.

This module supplies only the semantic interface. The reduct theorem,
low-chain construction, and final elimination of the low-realization
hypothesis are separate modules. It does not prove the numerical
pure-R2 least-pair bound or construct a Candidate A correspondence.

## Validation and sources

The module compiled with the repository's pinned Lean 4.32.0-rc1 compiler
against the existing dependency artifacts. The compile log contains no
errors or warnings. The four displayed axiom audits report only
`propext`, `Classical.choice`, and `Quot.sound`.

The source definitions and uniqueness theorem are:

- `OriginalProblems/Patterns.lean`: `Matrix`, `sigma`, and `presents`.
- `Proofs/N27/Presents.lean`: the canonical presenting relation and its
  proved presentation property.
- `R1Calculator/Semantics.lean`: typed Boolean matrices, Sigma-one
  elementarity, the recursively constructed R1, and `R1_unique`.

No upstream file was modified. The continuation's verification receipt
records the focused compiler invocation and the transitive axiom gate.
