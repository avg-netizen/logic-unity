# I-1 shared-root effective comparison and complete value quotient

Date: 2026-12-14  
Status: compiled continuation; finite-key comparison and exact represented-image quotient proved.

## Mathematical result

The repaired shared-root assignment has three disjoint finite normal-form families.
Every pair has a total executable comparator whose result agrees with the actual
original unmarked order-two code values. The entire value image of these normal
forms has exact order type

`omega^2 * 2 + omega`.

This is the order type of the represented image. It does not numerically identify
the values themselves with these position ordinals, and it does not evaluate
`RnLimitIterationCode.iterationSup`.

The common hypothesis in the semantic comparison and value-image theorems is
`hR : presents (fun i => i ≤ 2) false rows`. There is no extra numerical premise,
no atom-domination assumption, and no oracle for comparing ordinal values.

## Exact normal forms and positions

The input type is the existing `RnSharedRootBoundary.Key`.

| Input | Actual original code | Position in the value quotient |
|---|---|---|
| `serial k n` | `RnCompositionalCode.serialCode (k+1) n` | `omega*k+n` |
| `rooted k n` | `RnSharedRootCode.sharedCode (k+2) n` | `omega^2+omega*k+n` |
| `iteration j` | `RnLimitRowCode.siblingCode (j+1)` | `omega^2*2+j` |

All parameters are arbitrary natural numbers. The one-unit rooted boundary and
zero iteration are already represented by the old serial family and are absent
from these disjoint normal forms, exactly as specified in Boundary.

The first two families compare lexicographically in their two natural parameters.
Every serial key precedes every rooted key, and every rooted key precedes every
iteration key. Iteration keys compare by their single natural parameter.

## Executable comparator

`RnSharedRootEffective.keyLt` is a finite case distinction on the constructors
followed by natural-number comparison. Its explicit decidability instance uses
only the same finite decisions.

The executable operations are:

- `ltB p q`: strict comparison.
- `leB p q`: non-strict comparison.
- `eqB p q`: equality comparison.
- `compare p q`: one of `Ordering.lt`, `Ordering.eq`, or `Ordering.gt`.

Theorems `ltB_spec`, `leB_spec`, `eqB_spec`, `compare_lt_spec`,
`compare_eq_spec`, and `compare_gt_spec` state correctness directly with
`canonicalValue 2 (RnSharedRootBoundary.code p)`. Thus the correctness theorem
uses the original finite-code value interface.

`source_lt_spec` also compares the actual source values through the already
proved Boundary correspondence. `value_injective` and `code_injective` prove
that distinct retained keys have distinct original values and distinct numeric
codes.

The comparator does not call `canonicalValue`, `rangeKey`, or an ordinal
comparison procedure during execution. `rangeKey` is used only in the
noncomputable proof of the image order isomorphism.

## Complete quotient proof

`position_lt_iff` identifies the order of quotient positions with the finite
relation. `value_position_lt_iff` transfers that order to actual code values.

`position_surjective` proves that every ordinal strictly below
`omega^2*2+omega` occurs. The proof splits at `omega^2` and `omega^2*2`.
The existing serial position surjectivity theorem covers both square blocks;
the characterization of ordinals below omega supplies the final iteration
coordinate. This proves the entire image, rather than merely a cofinal subset.

`valueOrderIso` is an order isomorphism from `Set.range Boundary.value` to
the indicated ordinal initial segment.

`CodeImage := Set.range Boundary.code` gives a set-theoretic domain in the
original natural-code interface. Every member is an original valid pattern,
by `codeImage_pattern`. `image_value_range` identifies the canonical-value
image of this exact code domain with the key-value range. The final theorem is:

```lean
noncomputable def imageValueOrderIso
    (hR : presents (· ≤ 2) false rows) :
    (canonicalValue 2 '' {c | pattern 2 c ∧ c ∈ CodeImage}) ≃o
      Set.Iio (((ω : Ord) * ω) * 2 + ω)
```

No unproved coverage claim about other valid order-two codes enters this theorem.

## Exact scope and remaining input

This file supplies an executable comparator when the finite normal-form keys
are available. It does not supply a decoder from arbitrary natural-number
codes to these keys, a decidable `CodeImage` admission test, or a primitive
recursive comparison theorem on arbitrary numeric inputs. Such a claim requires
an exact decoder or a bounded image-recognition proof for the new shared-root
and iteration families.

The finite source/code assignment remains a restricted grammar. It does not
cover general interacting units, arbitrary row-one edge arrangements, or
arbitrary limit-row placements. Its quotient endpoint does not provide a
finite-code realization of the forced E-limit. The gain-two atom-domination
and full hereditary recursive-transport obligations are unchanged by this
comparator theorem.

## Files and verification

- `lean/LogicUnity/CrossRepo/RnSharedRootEffective.lean` contains the comparator,
  semantic correctness, complete position range, and actual-image order isomorphism.
- `lean/LogicUnity/CrossRepo/RnSharedRootEffectiveAudit.lean` is the enforced
  acceptance gate.
- `lean/verification/results/shared-root-effective-20261214.json` records the
  compiler, commands, source hashes, exact audit counts, and outputs.

The implementation and gate are compiled with Lean 4.32.0-rc1 in the isolated
I-1 overlay. The gate traverses the entire implementation namespace, including
private and generated declarations after `privateToUserName` normalization,
rejects declared axioms, and rejects every transitive axiom outside
`propext`, `Classical.choice`, and `Quot.sound`.

The final gate passes: 97 definitions/theorems, including 77 theorem declarations
and 12 private generated declarations, with 32 required interfaces and 20 typed
examples. Four executable evaluations, each enforced by an expected-output message guard, exercise
the serial/rooted boundary, the rooted/iteration boundary, the reversed serial/iteration
boundary, and equality. The guards and refreshed receipt are included in the checkpoint
follow-up to the proof bundle; the mathematical implementation is unchanged. Exact counts
and output are included in the receipt.
