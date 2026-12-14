# R_n initial reduct below the first strict second-row target

Date: 2026-12-14  
Status: **Lean checked**; the separate [semantic/calculator bridge](I1-RN-SEMANTIC-PRESENTATION.md) is also complete.  
Implementation: [RnInitialReduct.lean](../../../lean/LogicUnity/CrossRepo/RnInitialReduct.lean)  
Programme: [I1-PROGRAMME.md](../../../I1-PROGRAMME.md)

## Completed task

The pure-R₂ signature contains a second-row relation in addition to order and
the first row. Before the first possible target of a proper second-row pair,
that additional relation is exactly equality. This is enough to prove a
conservative initial reduct theorem directly in the existing
`OriginalProblems.Patterns.presents` semantics.

Let `R` present the nonadditive language with rows 0, 1, and 2. Let `S`
present the nonadditive language with rows 0 and 1. Suppose

```
∀ p q, p < q → R 2 p q → T ≤ q.
```

Then, for every `b ≤ T` and every ordinal `a`,

```
R 1 a b ↔ S 1 a b.
```

The source `a` is unrestricted. If `b < a`, both sides are false by the
order clause in their presentations. The theorem covers the whole initial
segment through `T`, rather than only selected calculator ordinals.
The endpoint is included: every relation atom used to evaluate a formula
at bound `T` has both coordinates strictly below `T`.

The main declaration is `first_agreement_of_pairTargets`. The declaration
`first_agreement_canon` specializes it to the existing, verified canonical
pure-R₁ presentation from `Proofs.N27.Presents`.

## Why the signature reduction is valid

A presenting second row respects order and is reflexive. If `x ≤ y < T`
and `R 2 x y`, a strict inequality `x < y` would contradict the target
threshold. Hence

```
x < T → y < T → (R 2 x y ↔ x = y).
```

This is `second_diagonal_of_pairTargets`.

Two explicit formula translations are required.

| Direction | Translation of a row-2 atom | Reason |
| --- | --- | --- |
| Expanded language to pure-R₁ | equality of its arguments | Row 2 is diagonal below the threshold. |
| Pure-R₁ language to expanded language | a contradiction | A row-2 atom is disallowed, hence false, in pure-R₁. |

The second direction cannot be proved by interpreting the same formula
unchanged: a disallowed row-2 atom is false in one signature but may hold
reflexively in the other. `maskSecond` records this distinction explicitly.
Rows above 2 remain disallowed in both signatures. The addition atom is
false in both signatures because both presentations are nonadditive.

Both translations preserve variable scope. Their bounded matrix
equivalences lift through every finite alternating quantifier prefix by
`sigma_translate`; the number and size of quantifier blocks are unchanged.
This reusable lifting lemma does not depend on either particular signature.

Finally, well-founded induction on the target ordinal `b` supplies the
agreement of all lower first-row atoms needed to compare the presentation
clauses at `b`. The proof uses both translations to obtain both directions
of elementarity, and then both directions of the first-row equivalence.

## Scope and remaining interfaces

This task removes the need to assume initial agreement separately **between
two presenting row systems**. It does not silently identify the finite
reflection relation `PureR1.R1` used by the calculator with a presenting
row system. That identification is proved in the separate completed
[semantic-presentation task](I1-RN-SEMANTIC-PRESENTATION.md).

Combined with that identification, the unconditional finite semantic
R₁ chains of [I1-RN-LOW-CHAINS.md](I1-RN-LOW-CHAINS.md) transfer into
pure R₂ below any threshold at least ε₀. The completed [gap reduction](I1-RN-GAP-REDUCTION.md) therefore depends
on a single semantic supplier, the first strict second-row target bound.

This theorem does not supply the numerical value of that first target.
It does not construct the A-R1006 unit-forest encoder, prove signed
isominimality, or provide a higher-row recursive calculus.

## Verification

The module was compiled with the project's pinned Lean 4.32.0-rc1 compiler
against the existing verified dependency caches. It imports the general
extent laws and the upstream presentation uniqueness/existence development.
The completed continuation checkpoint records the combined transitive
axiom audit and exact source hashes.

No upstream files were edited. All statements are general theorems;
no bounded search or numerical experiment enters the proof.
