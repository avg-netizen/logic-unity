# What 3-1-3 supplies for pure order two

2026-12-15 · Track A · Components 3 and 6 · **CALIBRATION** of finite codes and **PROOF** of signed pure order-two comparison

[Converse proofs 805fa51](https://github.com/avg-netizen/logic-unity/commit/805fa511444f94b9767ebdcdf814ead20071eb37) · [Combined verification receipt](../../../lean/verification/results/rn-signed-core-313-20261215.json)

[Initial import e687002](https://github.com/avg-netizen/logic-unity/commit/e687002f2d0d135e92392c82741992a4b5de32fe) · [Focused verification receipt](../../../lean/verification/results/rn-313-20261214.json)

Gemini Web raised the semantic question in `_Inbox/gemini/logic-unity/processed/2026-12-14-313-carlson-applicability-to-i1.md`. The source for this import is the [Alexander export at b691bdd](https://github.com/avg-netizen/alexander-open-problems-results/tree/b691bdd6d9198216f557ff0f2db351cef1cb0951/alexander-dissertation-lean/Alexander313). Unity builds 116 Carlson and 16 Wilken modules from that checkout. The modal tables and guards play no part in these proofs.

## What now works

| Result | Scope |
|---|---|
| [RnWilken313](../../../lean/LogicUnity/CrossRepo/RnWilken313.lean) · `presents_rows`, `agree`, `successor_iff` | Wilken's simultaneous signed relations equal rows 1 and 2 of every presentation with language `(· ≤ 2)` and addition off. This transports Wilken's successor criterion. |
| [RnCarlson313](../../../lean/LogicUnity/CrossRepo/RnCarlson313.lean) · `pattern_iff`, `isominimal`, `coord_le`, `valueIs_value`, `test_computable` | Every original valid order-two code has a pointwise least, exact, isominimal copy for Carlson's covering relations. A total computable test compares the least attainable maxima directly on pairs of natural codes. |
| [RnSignedCovering313](../../../lean/LogicUnity/CrossRepo/RnSignedCovering313.lean) · `forward`, `core_agreement`, `signed_comparison` | Both signed rows imply the respective finite-copy clauses evaluated with the signed relations. This reduces signed comparison to two converse implications below the core bound. |
| [RnSignedCore313](../../../lean/LogicUnity/CrossRepo/RnSignedCore313.lean) · `agreement`, `coreConverse`, `clauses`, `signed_comparison`, `wilken_comparison` | Both converses hold. For every upper endpoint below `coreBound`, the two signed rows agree with Carlson's pair and satisfy the copy clauses in both directions. A single total computable test compares unmarked least maxima for all valid pure order-two codes. |

The first calibration covers all Boolean matrices. Unity prepends quantified blocks and negates the remaining formula at each block. Wilken appends blocks. The translation reindexes the variables and negates the one-block matrix. It also handles the empty tuple, where Wilken has a closed false atom and Unity has no in-scope atom. In the resulting signed language, row one from a to a+1 holds precisely when a is a proper limit and each strict row-two predecessor of a has row-two successors cofinal below a.

The finite-code translation places index i at rational i and restricts the two bit matrices to the carrier. In the second respect law the first-row premise from x to y follows by subrelation and convexity from the second-row edge from x to z and x ≤ y ≤ z. Thus the finite predicates coincide after requiring nonemptiness. The machine marks the last index internally. A strictly increasing cover takes its maximum there. Pointwise minimality gives the unmarked minimum, even against competitors that preserve only positive edges. The program is total on invalid inputs too, with no extremal interpretation claimed for them.

## How the signed comparison follows

In the signed structure, full finite reflection gives Carlson's first clause by forgetting negative facts. For row two, Wilken's separated copies supply the endpoint links. For cofinality we express a positive covering as one universal cut followed by an existential increasing enumeration of the whole union. The enumeration contains every fixed parameter. Each entry equals a fixed parameter or exceeds the cut. The finite matrix tests only the prescribed positive edges. Signed two-block transfer therefore works even if the negative facts vary with the cut.

The hard direction is to recover negative facts from positive copies. In the second row, choosing a new lower copy for each extension would get the quantifiers wrong. The proof constructs one lower copy first and then extends its inverse over **every** finite lower extension.

1. [RnCoreConverse313](../../../lean/LogicUnity/CrossRepo/RnCoreConverse313.lean) enlarges the finite input and endpoints a, b to an isominimal carrier. Take the least realization of a downward extension copying the whole part in [a,b). Isominimality fixes the old carrier. Exactness on the lower block gives first-row reflection, including negative facts. The proof retains the links to a needed for the second row.
2. [RnShift313](../../../lean/LogicUnity/CrossRepo/RnShift313.lean) keeps an ordinary covering alongside a map moving the reflected interval back to the original points. Separate the fixed prefix, the moving interval, the tail accessible from a in row one, and the rest. A new point inherits the region of its least old upper bound. The rigidity lemma prevents a new point immediately below an old point from being its row-two predecessor.
3. [RnShiftLift313](../../../lean/LogicUnity/CrossRepo/RnShiftLift313.lean) and [RnShiftRules313](../../../lean/LogicUnity/CrossRepo/RnShiftRules313.lean) propagate the two maps through generating derivations. Intersecting a lifting with the required positive constraints still gives a lifting, so minimality forces those constraints. For the upward rule, reflect the accessible part cofinally below a and use row two to move those copies cofinally below b.
4. [RnFiniteReturn313](../../../lean/LogicUnity/CrossRepo/RnFiniteReturn313.lean) applies this construction to an arbitrary finite extension below a. [RnSplice313](../../../lean/LogicUnity/CrossRepo/RnSplice313.lean) adjoins the old tail at and above b, requiring crossing edges to factor through copied old points. The positive return map bounds the least realization from above and isominimality fixes the old points. Restriction gives an exact return map. This proves Wilken's finite extension criterion on Carlson's relations.
5. [RnSignedCore313](../../../lean/LogicUnity/CrossRepo/RnSignedCore313.lean) inducts on b below `coreBound`. Earlier columns transport the finite diagrams. At b, settle row one first so the endpoint links for row two agree. This proves `RnSignedCovering313.CoreConverse` for any presentation of the pure two-row language. The bound suffices for comparison because every coordinate of a cheaper cover would be below the known core maximum.

## How much Wilken to complete

Keep the signed semantics and copy results. Defer a full rebuild or completion of the 819-module notation library. The [export README](https://github.com/avg-netizen/alexander-open-problems-results/blob/b691bdd6d9198216f557ff0f2db351cef1cb0951/alexander-dissertation-lean/README.md) describes its audit and lack of a single final challenge. `PureRelationsCanonicalLabels` already transports semantic relations to a coded interval with a computable ordinary order. Deciding the two resemblance relations on those codes needs a further theorem. `HereditaryGlobalAdditiveTrackingExact` verifies execution of tracking clauses and leaves the global evaluation and order correspondence separate.

A useful completion target would be a total algorithm deciding each signed row on canonical codes, proved correct against `RnWilken313.agree`, together with an explicit interval comparison to the intended core. This is a separate route to effective signed relations. The comparison of unmarked maxima above uses only the selected Wilken imports.

The calculation does not identify the order type of the image of **unmarked** maxima with the pointed core. The original `ii3` also quantifies over the language allowing every row. The two-row translation alone cannot remove those extra predicates. No ordinal calibration for Candidate A, transfer to moving embeddings, or WQO claim follows here.

## Verification

The [build instructions](../../../lean/README.md#optional-pure-order-two-comparison) include the source check and both Lean audits. All ten Unity modules recompiled into a fresh output directory over the existing dependencies. All 301 declarations passed the transitive axiom check, including 166 in the seven converse modules. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The independent Python suite had 100 passes and one pre-existing scan failure on the Boolean identifier `admit` in three other modules.
