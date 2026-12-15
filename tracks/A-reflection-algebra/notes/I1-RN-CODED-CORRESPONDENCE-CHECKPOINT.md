# I1-RN-CODED-CORRESPONDENCE-CHECKPOINT — original codes, minima and numerical bounds

2026-12-14. Candidate A / R_n correspondence.

**Later completed continuation:** the [effective serial checkpoint](I1-RN-SERIAL-CORRESPONDENCE-CHECKPOINT.md) records serial pointwise minima and the sharp target bound at `a2f1bb4`, followed by the explicit Candidate A unit-forest encoder, primitive-recursive original-code comparison, complete admitted quotients ω and ω², and original-code minimum-vector transport at `356172a`. The results and open-boundary statements below describe this earlier checkpoint. The new comparison domains remain restricted, and the proposed numerical first-pair witness remains open.

Structural milestone: [c00da7e](https://github.com/avg-netizen/logic-unity/commit/c00da7e50fc4701c8145be871160aae89106ca03).
Numerical milestone: [c02fd26](https://github.com/avg-netizen/logic-unity/commit/c02fd26c2f8c69fe3af3293354f59448d3e7d392).
Continues the [first-pair checkpoint](I1-RN-FIRST-PAIR-CHECKPOINT.md).

## 1. What is completed

Three structural Lean modules extend pointwise minima beyond ordinary
wrappers and connect them to the original finite-code problem in Lineages.
A fourth module proves the source bound ε₀·ω, the target bound ε₀·ω+ω,
and the corresponding stronger unconditional gap.

| Task | Result | Completed memo |
|---|---|---|
| General positive minima | Every coverable positive diagram with arbitrary row-one constraints and all proper row-two edges ending at its greatest point has a unique pointwise least positive cover | [Top-target minima](I1-RN-TOP-TARGET-MINIMA.md) |
| Constructor closure | Every finite isolated greatest-point tail preserves and reflects pointwise least-cover existence; old coordinates stay fixed and the maximum increases by n | [Successor minima](I1-RN-SUCCESSOR-MINIMA.md) |
| Original finite-code interface | An exact positive-cover adapter, a primitive-recursive structural filter, and pointwise minima attaining the original unmarked canonical value | [Coded minima](I1-RN-CODED-MINIMA.md) |
| Semantic numerical bounds | Finite-signature tail locality, no cofinal pure-R₁ predecessors below ε₀·ω, and unconditional pure-R₂ bounds and gap | [Source bound](I1-RN-SHARP-SOURCE-BOUND.md) |

The [full-correspondence assessment](I1-RN-FULL-CORRESPONDENCE-ASSESSMENT.md)
also records the actual Lineages contracts, source provenance and acceptance
criteria. It distinguishes the original unmarked II-3 problem from a
marked-coordinate or selected-family comparison theorem.

## 2. A general coordinate cap

In a presentation admitting rows 1 and 2, for any coverable finite positive
diagram P, let μ_P(i) be the least attainable value of coordinate i. Coordinate minima preserve every required
row-one edge, with no restriction on the other positive requirements.

When d is greatest, no coordinate minimum can reach beyond the least
maximum by any positive admitted row:

```
rows k (μ_P(i)) b  →  b ≤ μ_P(d),  for admitted k > 0.
```

If b were larger, choose a cover minimizing the greatest point. It lies
wholly below b. Finite-diagram reflection would move that complete cover
wholly below μ_P(i), contradicting the defining minimum at i.

This uses actual finite tuples and their finite signed atomic description,
so the theorem does not assume that the arbitrary Pat2 relation predicate
is supplied by a decision procedure.

## 3. Common-top row-two diagrams

Suppose every required proper row-two edge ends at d, the greatest index.
A cover minimizing a source of such an edge reaches its own top by row one.
The coordinate cap forces that top to equal μ_P(d). Thus the required
second-row edge holds between its two coordinate minima.

Together with row-one preservation, μ_P is a positive cover. Its pointwise
leastness is immediate from the coordinate lower bounds, and its uniqueness
follows from antisymmetry.

The hypotheses are presents, admission of rows 1 and 2, coverability and
the stated edge-shape condition. No first-pair arithmetic or independent
ancestor supplier is required. The first-row-only corollary needs admission
of row 1 alone and applies directly to pure R₁.

These theorems do not assert that unspecified edges are absent. Exact signed
realizations remain a stronger requirement.

## 4. Finite isolated tails

Appending a point with no new positive resemblance requirements preserves
the full minimum map: each old minimum remains unchanged and the new
minimum is the old greatest minimum plus one.

Joint attainment is preserved in both directions. The forward construction
extends a minimum cover; the converse restricts a minimum cover to the old
coordinates. Iteration gives every finite free tail:

```
appendTail P n has a pointwise least positive cover
  ↔ P has a pointwise least positive cover;

least maximum of appendTail P n = least maximum of P + n.
```

The coordinate equations retain coverability. The existence equivalence
already includes it. In particular, canonical wrappers followed by n free
points have pointwise least positive covers and least maximum
firstTarget rows + n.

## 5. Actual Lineages codes and unmarked values

RnCodedMinima uses the original size and row-bit matrix without changing
the positive-cover relation:

```
Cov rows (codePat c) f ↔ covers rows 2 c f.
```

The Boolean topTargetTest recognizes whether all proper row-two targets
are the last index. Its correctness and primitive recursiveness are proved.
Validity as an order-two pattern remains a separate predicate.

For every valid pure-R₂ code passing that test, codeMinimum is the unique
pointwise least positive cover. There is no independent coverability
hypothesis: the upstream canonical-value theorem supplies a cover, and
uniqueness of presents transfers it to the chosen presentation.

For every valid order-two code, without the test:

```
valueIs rows 2 c (codeValue rows c);
codeValue rows c = canonicalValue 2 c.
```

These scalar statements reuse upstream existence and value results through
the exact cover adapter. On filtered codes, the whole pointwise minimum
itself has canonicalValue 2 c as its greatest image.

The Boolean shape test is effective. The ordinal maps codeMinimum and
codeValue remain noncomputable definitions; no value-comparison algorithm
or complete II-3 quotient type follows from this adapter alone.

## 6. What remains for full correspondence

The assessment gives the complete distinction between the targets.

- II-3 requires original unmarked values for every valid code, a verified
  computable comparator, and the exact order type of the whole value range.
  Existing N61 consumer theorems already transfer complete restricted
  pure-R₂/R₃ results to the original all-row formulation.
- II-6 and II-7 also require all actual row instances, the intended intrinsic
  core, its ordinal positions and gaps, and their proof-theoretic calibration.
- II-4 needs a justified covering relation, a natural admitted class,
  WQO transport and the appropriate reverse calibration.
- I-2 needs upper/lower reductions for named reflection theories.
  Full I-1 additionally needs moving-embedding semantics, iteration and
  comparison, ambient invariance and large-cardinal calibration.

The next compositional issue is the interaction of units and general limit
rows. The positive minima proved here do not yet supply a complete encoder,
exact signed constructor laws or the effective comparison procedure.

## 7. The numerical continuation is complete

Reached-tail locality now holds for every finite initial pure signature
(·≤n), n≥1, provided all higher admitted rows are diagonal on the specified
tail. The statement retains the closed right endpoint and positive offsets.
It is not an additive or unbounded-signature theorem.

A positive c below ε₀·ω lies in a preceding finite epsilon block:
there is p<c with c≤p+ε₀. Cofinal incoming predecessors would supply
p<L<c reaching c. Translation to offsets gives cofinal incoming semantic
pure-R₁ predecessors at c−L, where 0<c−L≤ε₀, contradicting the earlier
obstruction. Thus no such c has cofinal incoming pure-R₁ predecessors.

Source induction, using the closed initial reduct, now proves for every
proper pure-R₂ pair a<_2 b:

```
ε₀·ω ≤ a;
ε₀·ω+ω ≤ b.
```

The second inequality also uses higher-row target limitness. No first-pair
existence or numerical supplier is assumed in these universal bounds.
Consequently every coverable finite positive diagram with greatest
coordinate has least maximum below ε₀ or at least ε₀·ω+ω. The new gap is

```
[ε₀, ε₀·ω+ω).
```

Every ε₀·ω+m with m natural is excluded as a least maximum, including the
former ε₀·ω probe. Internal coordinates are not excluded by this result.
The exact first source equality, target ε₀·(ω+1), and existence of the
proposed pair remain open.

## 8. Verification and publication

All four task modules and both gates were freshly compiled with Lean
4.32.0-rc1. The structural gate checks 16 typed examples, 46 required
interfaces and 65 theorem declarations. The numerical gate checks 10 typed
examples, 17 required interfaces and 19 theorem declarations. Counts include
generated declarations within the task namespaces. The totals are 26 typed
examples, 63 required interfaces and 84 audited theorem declarations.
No errors or warnings were reported. Transitive axiom dependencies are
limited to propext, Classical.choice and Quot.sound.

- [Structural gate](../../../lean/verification/i1/RnCodedCorrespondenceAudit.lean) and [receipt](../../../lean/verification/results/rn-coded-correspondence-20261214.json).
- [Numerical gate](../../../lean/verification/i1/RnSharpSourceAudit.lean) and [receipt](../../../lean/verification/results/rn-sharp-source-20261214.json).

These are focused rebuilds using existing dependency caches. The nine
structural files and four numerical files were matched against their GitHub
blob hashes. Publication preserves the concurrent changes through A-R1023
and uses expected-parent checks without force updates.
