# What 3-1-3 supplies for pure order two

2026-12-14 · Track A · Components 3 and 6 · **CALIBRATION** of finite codes and **CONSTRAINT** on a signed comparison proof

[Proof commit e687002](https://github.com/avg-netizen/logic-unity/commit/e687002f2d0d135e92392c82741992a4b5de32fe) · [Focused verification receipt](../../../lean/verification/results/rn-313-20261214.json)

Gemini Web raised the semantic question in `_Inbox/gemini/logic-unity/processed/2026-12-14-313-carlson-applicability-to-i1.md`. The source for this import is the [Alexander export at b691bdd](https://github.com/avg-netizen/alexander-open-problems-results/tree/b691bdd6d9198216f557ff0f2db351cef1cb0951/alexander-dissertation-lean/Alexander313). Unity builds 116 Carlson and 16 Wilken modules from that checkout. The modal tables and guards play no part in these proofs.

## What now works

| Result | Scope |
|---|---|
| [RnWilken313](../../../lean/LogicUnity/CrossRepo/RnWilken313.lean) · `presents_rows`, `agree`, `successor_iff` | Wilken's simultaneous signed relations equal rows 1 and 2 of every presentation with language `(· ≤ 2)` and addition off. This transports Wilken's successor criterion. |
| [RnCarlson313](../../../lean/LogicUnity/CrossRepo/RnCarlson313.lean) · `pattern_iff`, `isominimal`, `coord_le`, `valueIs_value`, `test_computable` | Every original valid order-two code has a pointwise least, exact, isominimal copy for Carlson's covering relations. A total computable test compares the least attainable maxima directly on pairs of natural codes. |
| [RnSignedCovering313](../../../lean/LogicUnity/CrossRepo/RnSignedCovering313.lean) · `forward`, `core_agreement`, `signed_comparison` | Both signed rows imply the respective finite-copy clauses evaluated with the signed relations. The comparison theorem transfers to these rows **conditional on** the two converse implications below the core bound. |

The first calibration covers all Boolean matrices. Unity prepends quantified blocks and negates the remaining formula at each block. Wilken appends blocks. The translation reindexes the variables and negates the one-block matrix. It also handles the empty tuple, where Wilken has a closed false atom and Unity has no in-scope atom. In the resulting signed language, row one from a to a+1 holds precisely when a is a proper limit and each strict row-two predecessor of a has row-two successors cofinal below a.

The finite-code translation places index i at rational i and restricts the two bit matrices to the carrier. In the second respect law the first-row premise from x to y follows by subrelation and convexity from the second-row edge from x to z and x ≤ y ≤ z. Thus the finite predicates coincide after requiring nonemptiness. The machine marks the last index internally. A strictly increasing cover takes its maximum there. Pointwise minimality gives the unmarked minimum, even against competitors that preserve only positive edges. The program is total on invalid inputs too, with no extremal interpretation claimed for them.

## What remains of the semantic question

In the signed structure, full finite reflection gives Carlson's first clause by forgetting negative facts. For row two, Wilken's separated copies supply the endpoint links. For cofinality we express a positive covering as one universal cut followed by an existential increasing enumeration of the whole union. The enumeration contains every fixed parameter. Each entry equals a fixed parameter or exceeds the cut. The finite matrix tests only the prescribed positive edges. Signed two-block transfer therefore works even if the negative facts vary with the cut.

This proves both forward clauses **inside the signed structure**. Replacing those relations by Carlson's recursively defined pair still requires an argument. `CoreConverse` asks for the reverse implications for upper endpoints b below Carlson's `coreBound`. Local uniqueness first identifies the first row at b, then uses that column for the endpoint links in row two. Agreement there suffices because a cheaper competing cover would have every coordinate below the existing maximum and hence below the bound.

The next test is whether a positive finite copy can always be refined to preserve negative facts in this range. A sufficient target for row one is Wilken's `FiniteReflection`. For row two, `FiniteExtensionReflection` would suffice. It asks for one fixed lower copy whose inverse extends over every finite lower extension. Failure of that particular sufficient criterion alone would leave the row-two converse undecided.

## How much Wilken to complete

Keep the signed semantics and copy results. Defer a full rebuild or completion of the 819-module notation library. The [export README](https://github.com/avg-netizen/alexander-open-problems-results/blob/b691bdd6d9198216f557ff0f2db351cef1cb0951/alexander-dissertation-lean/README.md) describes its audit and lack of a single final challenge. `PureRelationsCanonicalLabels` already transports semantic relations to a coded interval with a computable ordinary order. Deciding the two resemblance relations on those codes needs a further theorem. `HereditaryGlobalAdditiveTrackingExact` verifies execution of tracking clauses and leaves the global evaluation and order correspondence separate.

A useful completion target would be a total algorithm deciding each signed row on canonical codes, proved correct against `RnWilken313.agree`, together with an explicit interval comparison to the intended core. This is a separate route to effective signed relations. It need not precede the finite-copy converse work.

The calculation does not identify the order type of the image of **unmarked** maxima with the pointed core. The original `ii3` also quantifies over the language allowing every row. The two-row translation alone cannot remove those extra predicates. No ordinal calibration for Candidate A, transfer to moving embeddings, or WQO claim follows here.

## Verification

The [build instructions](../../../lean/README.md#optional-pure-order-two-comparison) include a source check and a separate Lean audit. All 135 declarations in the three Unity modules passed the transitive axiom check, allowing only `propext`, `Classical.choice` and `Quot.sound`. The independent Python suite had 100 passes and one pre-existing scan failure on the Boolean identifier `admit` in three other modules.
