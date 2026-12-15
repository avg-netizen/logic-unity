# I-1 / R_n — Joint minima for original serial-unit codes

Date: 2026-12-14. Status: completed and kernel-checked.
Component: Candidate A / pure-R₂ compositional correspondence and isominimality.

## Theorem and precise domain

`RnCompositionalCode.serialCode k n` has `3*k+n` points. The first `k`
consecutive three-point blocks carry the complete forward row-one relation
within each block and one proper row-two edge from its second point to its
third. The last `n` points have only diagonal requirements. No proper positive
row edge joins different blocks or involves the free tail. The convention is
**positive covering**: an omitted requirement is not a required negative fact.

For every `rows` with `presents (· ≤ 2) false rows`, every `k>0`, and every
natural `n`, the pre-existing original-code coordinate-minimum vector is a
pointwise least original cover:

```lean
IsLeast {f | covers rows 2 (serialCode k n) f}
  (codeMinimum rows (serialCode k n))
```

Thus every independent coordinate infimum is attained by one and the same
cover. This cover is unique as a pointwise least labeling, and its greatest
coordinate is the original unmarked `canonicalValue 2 (serialCode k n)`.
There is no independent coverability, first-pair, ancestor, or minimum supplier.

When `k≥2`, the diagram has several distinct proper row-two targets. The
result therefore crosses the earlier common-top boundary while retaining the
actual original finite-code semantics.

## Actual serial construction and exact cover equivalence

The module constructs a genuine `RnSerialMinima.Serial` tree:

- `unitBlock`: the saturated three-point common-top block;
- `singletonBlock`: one diagonal point;
- `unitStack m`: the serial sum of `m+1` unit blocks;
- `tailStack P n`: append `n` singleton blocks;
- `diagram m n`: `tailStack (unitStack m) n`.

The offset parameter `m` keeps these serial trees nonempty; they encode the
flat code with `k=m+1`.

`FlatShape P k n` records the exact carrier size and the flat first/second
relation formulas. `FlatShape.sum_unit` and `FlatShape.sum_singleton` prove
that the two serial constructors produce precisely the corresponding flat
block and tail operations. All casts retain the numerical carrier index.

`original_covers_iff_serial_cov` proves

```lean
covers rows 2 (serialCode (m + 1) n) f ↔
  Cov rows (diagram m n) (f ∘ diagramToCode m n)
```

assuming only the presented row-zero convention. The inverse equivalence is
also proved. This is equality of the full positive covering conditions, not
an argument based merely on equal scalar values.

## Constructor laws for the whole vector

`serialCode_minimum_transport` identifies the original minimum vector with
the serial minimum vector through the same carrier cast:

```lean
codeMinimum rows (serialCode (m + 1) n) =
  minimumMap rows (diagram m n) ∘ codeToDiagram m n
```

The vector constructor laws are direct specializations of
`RnSerialMinima.serial_minimumMap_sum`. If `d` is the greatest coordinate of
the old unit stack, then

```lean
minimumMap rows (unitStack (m + 1)) =
  joinMap (minimumMap rows (unitStack m))
    (minimumAbove rows unitBlock (minimumMap rows (unitStack m) d))
```

Appending a free point has the same formula with `singletonBlock` in place
of `unitBlock`. The old minimum coordinates remain unchanged; the new block
is minimized simultaneously above the old minimum top. The anchor is strict.

These are exact semantic constructor formulas. `minimumMap` and
`minimumAbove` remain noncomputable ordinal definitions. The scalar
comparison algorithms in the companion modules do not evaluate these vectors.

## Proof and dependency boundary

The finite relation calculation establishes `FlatShape` by induction over
serial sums. It involves only the fixed block width three, the finite carrier
order, and quotient/remainder arithmetic. It is a proof for all block and
tail lengths, not enumeration of cases.

Original validity and `serialCode_coverable` supply a cover of the complete
serial diagram. `serial_minimumMap_isLeast` then gives its pointwise least
cover. The exact cover equivalence transports it to the original code.
Finally, `codeMinimum_eq_of_isLeast` proves that any pointwise least original
cover must equal the independently defined coordinate infima. This last lemma
is general and does not depend on the serial shape.

Only two modules are imported: `RnSerialMinima` and
`RnCompositionalComparison`. All upstream Lineages and calculator repositories
remain unchanged.

## Public interfaces

Source: `lean/LogicUnity/CrossRepo/RnCompositionalMinima.lean`.
Namespace: `LogicUnity.CrossRepo.RnCompositionalMinima`.

| Interface | Contract |
|---|---|
| `diagram_serial` / `diagram_flat` | The actual serial tree has the exact flattened relation formulas. |
| `FlatShape.sum_unit` / `FlatShape.sum_singleton` | Structural constructor correspondence for units and free points. |
| `FlatShape.cov_iff` | Exact equivalence with the encoder's explicit-carrier `Realizes`. |
| `original_covers_iff_serial_cov` | Original finite-code covers equal covers of the serial tree. |
| `serial_cov_iff_original_covers` | The inverse covering equivalence. |
| `diagram_coverable` | Original validity supplies whole-diagram coverability. |
| `diagram_minimum_isLeast` | Simultaneous pointwise minimum on the serial tree. |
| `original_minimum_isLeast` | That vector transported to the original code. |
| `codeMinimum_eq_of_isLeast` | Any pointwise least original cover equals the coordinate minima. |
| `serialCode_minimum_transport` | Exact equality of both minimum vectors under the carrier cast. |
| `serialCode_minimum_isLeast` | Joint attainment for all `k>0`, `n≥0`. |
| `serialCode_minimum_unique` | Pointwise uniqueness. |
| `serialCode_minimum_attains_value` | The minimum vector attains the original unmarked canonical value. |
| `unitStack_minimum_succ` | Append-unit law for every coordinate. |
| `diagram_minimum_tail_succ` | Append-singleton law for every coordinate. |

## Verification

The module compiles with the isolated Lean toolchain and build overlay. A
focused audit checks all **62 theorem declarations** in this namespace, all
**28 required named interfaces**, and **8 typed examples** covering original cover
equivalence, joint minima, uniqueness, value attainment, transport, and both
constructors. Transitive dependencies use only `propext`, `Classical.choice`,
and `Quot.sound`. No new axioms, proof holes, or `native_decide` are used.
This is a focused rebuild, not a full-project build.

The final published gate is `lean/verification/i1/RnCompositionalAudit.lean`.
It incorporates all 28 interfaces and all eight examples above and audits
all six compositional namespaces. The fresh combined rebuild checks 266
theorem and definition declarations (213 theorem declarations), 99 required
interfaces, 20 typed examples, and six bounded executable checks, without
errors or warnings. The frozen receipt is
`lean/verification/results/rn-compositional-correspondence-20261214.json`.
Independent read-only review confirmed exact transport of every original
positive cover and the absence of an external coverability supplier.

## Remaining boundary

The theorem concerns the stated saturated serial-unit source class and its
free finite tails. It does not allow arbitrary proper edges crossing block
boundaries, unit overlap, or a general Candidate A limit-row constructor.
It does not compute the individual ordinal coordinates or identify the
proposed first pair. It proves positive-cover isominimality on this class;
an exact signed realization theorem would require separate negative-relation
arguments. Full target-core coverage and the general I-1 correspondence
remain open.
