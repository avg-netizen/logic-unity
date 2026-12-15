# I-1: interacting unit chains and ordinary-rooted source forests

Date: 2026-12-14.

## Result and mathematical scope

The original finite-code correspondence now has a concrete family with genuine required first-row edges crossing unit boundaries. The code `chainCode k n` has `3*k+n` points. Its active prefix contains `k` consecutive three-point units, with each unit requiring its proper row-two edge from the second to the third point. Row one relates every ordered pair in the entire active prefix. The final `n` points retain diagonal positive rows only.

For positive unit counts, the original unmarked values
`C(k,n) = canonicalValue 2 (chainCode k n)`
have the complete comparison laws

- `C(k,n) < C(l,m)` exactly when `k<l`, or `k=l` and `n<m`;
- `C(k,n) = C(l,m)` exactly when `k=l` and `n=m`;
- `C(k,n) ≤ C(l,m)` exactly when `k<l`, or `k=l` and `n≤m`;
- `C(k,n) = C(k,0) + n`.

Every coordinate minimum is attained in one original positive cover, for every positive `k` and every finite `n`. The explicit least vector is the least active-prefix vector followed by successive ordinals.

The stronger crossing theorem applies before minimization. If `k≥2`, every positive cover `f` of the chain satisfies

`V(l,m) < f(0)`

for every positive old serial unit count `l` and every finite tail `m`, where `V` is the previously published `RnCompositionalCode.value`. Consequently every old serial value lies below the new root minimum and below `C(k,n)`. Thus the added crossings change the minimum and the value; they are not semantically redundant.

These inequalities compare each old value with the new root. They do not identify that root with a supremum or give a numerical formula for `C(k,0)` when `k≥2`.

## Original-code semantics

`RnCrossBlockCode.lean` constructs the original numerical bit matrix using `encodeMatrix 2`. Its size, first-row bits, second-row bits, original `pattern 2` validity, coverability in every pure-R2 presentation, and original `valueIs` property are proved.

Validity uses the adjacency of the proper row-two pairs. A full first-row prefix does not force any additional proper row-two pair under the original convexity axiom, because no third carrier point lies strictly between an adjacent source and target.

The explicit `Realizes` interface in `RnCrossBlockComparison.lean` is equivalent to original positive covering after the carrier casts. It preserves all numerical indices. The scalar value remains the maximum of the entire carrier, including every tail point.

The selected computational domain is the exact numerical encoder image. No claim is made here that every structurally isomorphic bit code or numerical alias is admitted by an exact-image recognizer. Required edges are positive constraints: absent required edges are not declarations that an actual ordinal relation is false.

At one unit, the new and old codes are equal as natural numbers:

`chainCode 1 n = serialCode 1 n`.

## Why the jump is strict

Let `r=f(0)` and let `t` be the last active coordinate of a chain with at least two units. The full first row gives `r R1 t`. The first three coordinates form a saturated unit block, every coordinate is at least `r`, and the whole block is strictly below `t`.

For every anchor `a<r`, anchored finite-diagram reflection transports that unit block into the interval `(a,r)`. Repeating this construction supplies every finite old serial unit stack below `r`.

The strict first-row edge also makes `r` a successor-limit ordinal. Hence every finite successor tail of each reflected serial stack remains below `r`. The old original-value leastness theorem then gives `V(l,m)<r`.

The endpoint condition is essential. The proof reflects the first block, whose top is strictly below the active top already for `k=2,n=0`. It does not reflect a block containing the crossing target.

The reusable lemmas are:

- `unit_cofinal_of_crossing`: an entire interior unit block supplies cofinally many units below the crossing source;
- `unitStack_below_of_cofinal`: such a supplier realizes every nonempty finite serial stack;
- `old_value_lt_of_cofinal`: limitness adds every finite tail;
- `old_value_lt_root`: the concrete chain family meets those hypotheses;
- `old_value_lt_value`: minimum attainment gives complete cross-family scalar separation.

## Simultaneous minima and constructor law

`RnCrossBlockMinima.lean` uses the general theorem from `RnTargetReachCodes`. In the active prefix, every proper row-two target either is the top or reaches it in row one. Original validity supplies coverability; no external witness or minimum supplier is assumed.

The prefix has a pointwise least vector. Appending consecutive successors gives a least vector for the whole code. For an arbitrary comparison cover, its prefix bounds the least prefix coordinatewise, and strict increase pays at least one ordinal successor per remaining carrier step.

The resulting original-carrier theorem is

`codeMinimum rows (chainCode k n) = leastCodeLabels rows k n hk`.

It yields original covering, pointwise leastness, attainment of the original unmarked maximum, and `old_value_lt_root_minimum`. The statement covers every original positive cover of the selected code, not only covers produced by the explicit construction.

## Candidate A source class

The source extension encloses a nonempty old unit forest in one new ordinary root, then appends a finite leaf tail:

`rootedSource ms n := U.rep n (.child .nil (units ms)) .nil`.

Each element of `ms` records an arbitrary ordinary wrapper multiplicity on an existing unit root. Those multiplicities remain in syntax and disappear from the finite comparison key. The source has `NoEmptyUnit`, and the existing Candidate A rank theorem gives

`t(rootedSource ms n) = ω^(ε₀ * ms.length) + n = ε₀^(ms.length) + n`.

The executable normalization is `encode ms n = chainCode ms.length n`. Rank comparisons and equality agree with actual original-code values for every nonempty pair of source lists. Cross-family strict comparison and equality are also proved against the old serial source encoder, including the shared one-unit boundary.

The selected constructor equations include:

- `rootedSource [m] n = source [m+1] n`;
- appending one terminal leaf is the actual `U.child` constructor with empty children;
- adding one wrapped unit inside the enclosing root increments the encoded unit count;
- a terminal encoded leaf raises the original value by exactly one.

This is one enclosing ordinary root around the old serial unit class. It does not assert closure under arbitrarily many enclosing roots of the new class. It is an explicit normalization preserving ranks and comparisons, rather than a node-by-node embedding. General compatibility for the unit constructor, arbitrary mixed forests, limit rows, and gain2 remains outside these modules.

The source ranks are not asserted to equal the target ordinal values numerically. The correspondence preserves their complete comparison order.

## Complete mixed image and executable comparison

The final effective package consists of `RnCrossBlockAlgorithm.lean`, `RnCrossBlockRange.lean`, and `RnCrossBlockMixed.lean`.

`RnCrossBlockAlgorithm` proves primitive recursiveness of the chain encoder, an exact numerical image admission test, and the single-family comparator. Its correctness concerns the original natural-number codes and their unmarked canonical values.

`RnCrossBlockMixed.admit` is the disjunction of the earlier serial admission test and the chain admission test. At one unit the encoders are literally equal, so mixed comparison gives the serial branch precedence and does not duplicate that boundary. Old-versus-new comparisons are resolved by the strict crossing jump. Within each branch, the existing finite-key comparator applies. The resulting LE, EQ and LT tests are primitive recursive and are proved correct on every pair of admitted codes.

The quotient parameterization is exact:

| Family | Positive unit count | Position in the combined quotient |
|---|---:|---|
| Old serial codes | k≥1 | ω·(k−1)+n |
| New chain codes not already old | k≥2 | ω²+ω·(k−2)+n |

Every value in the first layer precedes every value in the second. The module proves comparison equivalence and surjectivity onto every ordinal below ω²+ω². The theorem `mixedImageValueOrderIso` identifies the entire admitted original-value image with `Iio (ω²*2)`. This is complete image coverage, not merely a cofinal family.

`mixed_original_contract` bundles valid original patterns, original unmarked `valueIs` in an actual all-row presentation, computable comparison, and the complete quotient. It discharges the restricted II-3 contract on this exact encoder image. Neither numerical aliases outside that image nor arbitrary valid original codes are silently admitted.

The two compatible source families are the old serial forests and their single ordinary-root extension. Limit-row sibling sources are not part of this mixed domain. The [limit-row placement memo](I1-RN-LIMIT-ROW-PLACEMENT.md) proves that the independently proposed sibling assignment reverses order against the two-unit chain assignment; combining those two fixed assignments would be invalid.

## Numerical calibration status

The crossing and source proofs use no numerical first-pair calibration. Concurrent A-R1032 supplies the unconditional pure-R2 first-pair witness and equality. The former witness gap is therefore closed. Integration of those upstream modules and the resulting explicit one-unit baseline belongs to the parent calibration module; this lane retains its independent semantic proof dependencies.

## File set, acceptance gates, and verification

Eight implementation modules make up this interacting-chain package:

1. `RnCrossBlockCode.lean`;
2. `RnCrossBlockComparison.lean`;
3. `RnCrossBlockJump.lean`;
4. `RnCrossBlockSource.lean`;
5. `RnCrossBlockMinima.lean`;
6. `RnCrossBlockAlgorithm.lean`;
7. `RnCrossBlockRange.lean`;
8. `RnCrossBlockMixed.lean`.

All were freshly rebuilt with pinned Lean 4.32.0-rc1 in a separate boundary overlay.

`RnCrossBlockAudit.lean` enforces exhaustive transitive axiom checks across the first five implementation namespaces, normalizing private names and including generated declarations. It checks **163 definitions and theorems, including 143 theorem declarations and one private declaration**, requires all **81 named public interfaces**, and contains **12 typed examples and six guarded executable checks**. The required Boolean results are `true, false, true, false, false, true`.

`lean/verification/i1/RnCrossBlockEffectiveAudit.lean` checks all three effective namespaces with private-name normalization. It checks **90 definitions and theorems, including 74 theorem declarations and one private declaration**, requires **35 named interfaces**, and contains **16 typed examples and six guarded executable checks**. The Boolean results are `true, true, false, true, false, true`.

The counts describe environment declarations, including generated equations. They are deliberately distinct from counts of explicit theorem keywords in source.

The [persistent verification receipt](../../../lean/verification/results/rn-cross-block-correspondence-20261214.json) records source hashes, final compiler exits and outputs, source-unchanged checks, both gates, and reproduction commands. All implementation modules and gates passed without warnings or errors. The allowed transitive axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`; the gates reject any other axiom and reject new axiom declarations in their implementation namespaces.
