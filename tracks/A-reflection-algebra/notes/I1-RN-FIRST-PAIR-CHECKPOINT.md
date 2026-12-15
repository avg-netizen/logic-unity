# I1-RN-FIRST-PAIR-CHECKPOINT — canonical wrappers and an unconditional gap

2026-12-14. Candidate A / Carlson–Wilken R_n correspondence.
Proof milestone: [`723af34`](https://github.com/avg-netizen/logic-unity/commit/723af34b428022623edcf6da55928c1272703a69).
Continues the [semantic-reduct checkpoint](I1-RN-REDUCT-CHECKPOINT.md) at
`0f581e1`/`ceeffa0` and the [first extent-law checkpoint](I1-RN-CORRESPONDENCE-CHECKPOINT.md)
at `d951d70`.

**Completed continuation:** [original-code minima and stronger numerical bounds](I1-RN-CODED-CORRESPONDENCE-CHECKPOINT.md)
at `c00da7e` / `c02fd26` extends positive minima to the common-top class and
finite free tails, connects original pattern codes, and proves source ≥ ε₀·ω
and target ≥ ε₀·ω+ω. The ε₀·ω extent probe is now excluded unconditionally.
The sections below record the earlier milestone.

## 1. Results

Every finite ordinary wrapper around the first strict second-row pair now
has a **unique pointwise least positive cover**, and the same map is the
**pointwise least exact realization** of its order/row-1/row-2 signature.
This minimizes every ancestor coordinate, the pair source, and the top
simultaneously. The hypotheses are a presenting structure admitting rows 1
and 2 and the existence of some proper second-row pair.

The earlier independent ancestor supplier has been discharged. The least
source and least target of a strict pair are also proved to occur together,
so the structural wrapper result needs no numerical first-pair assumption.

Separately, pure-R₂ semantics alone gives the new numerical bounds

```
ε₀ < source;
ε₀ + ω ≤ source;
ε₀ + ω + 1 ≤ target
```

for every proper second-row pair. These imply an **unconditional weaker
least-maximum gap**

```
[ε₀, ε₀ + ω + 1)
```

for coverable finite positive diagrams designated at their greatest point.
The presentation, coverability, and greatest-point hypotheses remain;
there is no additional numerical or low-realization supplier.

The sharper interval [ε₀, ε₀·(ω+1)) remains conditional on the stronger
first-target theorem. In particular, this continuation does not turn the
ε₀·ω extent probe into an unconditional exclusion.

## 2. Completed tasks

| Task | Checked result | Memo |
| --- | --- | --- |
| Discharge ancestor supply | Every proper admitted relation of level j≥2 supplies all finite first-row ancestor stacks | [Ancestor supply](I1-RN-ANCESTOR-SUPPLY.md) |
| Join the first pair's coordinate minima | Minimum source and minimum target are jointly attained; the resulting pair is pointwise least and unique | [First-pair minima](I1-RN-FIRST-PAIR-MINIMA.md) |
| Prove numerical bounds from semantics | Final-exponent descent excludes proper pure-R₂ sources at or below ε₀; the weaker numerical gap follows | [Epsilon lower bound](I1-RN-EPSILON-LOWER-BOUND.md) |
| Establish bounded isominimality | The coordinate-minimum vector is an exact wrapper realization and pointwise least in both positive and exact classes | [Wrapping minima](I1-RN-WRAPPING-MINIMA.md) |

Each task memo was written when its substantive proof completed. The
numerical memo records its semantic obstruction first and the completed
integration after compilation.

## 3. Ancestors come from reflection itself

The upstream theorem `Proofs.N61.strict_higher_incoming_rowOne` proves
that a proper higher pair c<_j b, j≥2, has cofinally many x<c with x≤₁c.
Its proof reflects a two-block formula and uses first-row continuity at
the limit source.

Downward passage gives c≤₁b, and transitivity gives x≤₁b. A strictly
increasing selection supplies lists of every finite length:

```
AncestorSupply rows c b.
```

This argument works with either arithmetic flag and any admitted signature
containing row 1 and the higher level. It assumes no epsilon periodicity,
first-source bound, or first-target bound.

The selected ancestors are semantic predecessors. They are not identified
with the particular positive finite ε₀-multiples. That explicit numerical
description is no longer required to construct the finite wrappers.

## 4. The first pair is jointly minimal

Define c to be the least source coordinate of a strict second-row pair and
T its least target coordinate. Coordinate attainment initially gives these
minima in possibly different covers.

A witness a<₂T implies c≤a<T. A witness c<₂b has T≤b. If T<b, then c≤₁b
and the completed pair a<₂T lies inside the prefix b. The pair cap forces
another strict pair below c, hence T<c, a contradiction. Therefore b=T.

The canonical pair (c,T) is consequently pointwise least among all strict
second-row pairs. Its uniqueness follows by comparing both coordinates.
Any source p≤T that has a proper second-row target has target exactly T;
existence of an edge from every such p is not asserted.

In pure R₂, the preceding `first_iff_cutoff` theorem therefore describes
each source a≤T exactly: its first-row reach is its pure-R₁ reach restricted
to targets at most T. An earlier pure-R₁ endpoint remains earlier.

Proper-pair existence is retained as a hypothesis. No pair at a specified
numerical source and target has been constructed in this step.

## 5. From least maxima to pointwise least realizations

For a finite positive diagram P, define

```
μ(i) = leastVal rows P i.
```

The vector μ is strictly increasing whenever P has a cover. To compare i<j,
choose a cover attaining μ(j); then μ(i)≤f(i)<f(j)=μ(j). This does not by
itself show that μ preserves the diagram's relations.

For `pairWithRoots n`, the first pair and semantic ancestor supply give
a cover with source c and top T. Thus μ(source)=c and μ(top)=T.
For each ancestor i, a cover attaining μ(i) reaches a top at least T.
Right convexity restricts that first-row reach to T. These relations
therefore hold simultaneously in μ, which is a positive cover.

Strict increase places every ancestor minimum below c. Source minimality
rules out additional proper second-row edges from those ancestors.
The complete two-relation signature is therefore exact:

| Relation | Exactly the realized pairs |
| --- | --- |
| Row 1 | All forward pairs, including the diagonal |
| Row 2 | The diagonal and the designated source-to-top pair |

Every positive cover lies pointwise above μ by definition. Every exact
realization is such a positive cover. Consequently μ is least in both
function orders, and antisymmetry gives uniqueness.

This is a pointwise isominimality result for the stated finite-wrapper
family. It does not establish joint coordinate attainment for arbitrary
finite diagrams or constrain extra admitted relation labels and addition.
The canonical maps are defined by ordinal minima; no recursive algorithm
for their coordinates is supplied.

## 6. Why the weaker numerical gap is unconditional

For semantic pure-R₁ edges between normal notes, a proper edge strictly
decreases the final Cantor-normal-form exponent. The checked endpoint
formula and principal rounding prove this inequality.

Cofinal incoming predecessors below any positive c<ε₀ would therefore
force an infinite strict descent in this ordinal rank. At c=ε₀, every
smaller source has its entire pure-R₁ interval bounded below ε₀. Thus no positive c≤ε₀
has cofinal incoming pure-R₁ predecessors.

Now induct on a hypothetical proper pure-R₂ source a≤ε₀. Smaller proper
sources have already been excluded, so every proper second-row target is
at least a. The closed-endpoint initial reduct identifies row 1 through
a with pure R₁. The cofinal predecessor theorem contradicts the preceding
pure-R₁ obstruction. Hence ε₀<a.

Source limitness gives ε₀+ω≤a, and a<b gives ε₀+ω+1≤b. Substitution into
the earlier general gap theorem now discharges its numerical premise.

For every coverable positive diagram with greatest designated point:

```
least extent < ε₀
  ↔ every positive second-row constraint is diagonal;

ε₀ + ω + 1 ≤ least extent
  ↔ some positive second-row constraint is strict.
```

Both ε₀ and ε₀+1 are excluded as least maxima. The actual PhiW forest
extents have supremum ε₀, so the unchanged ε₀ extent-cofinal limit
requirement is also excluded without the sharp first-pair theorem.

These are statements about maxima of positive diagrams. They do not
exclude ε₀ as an internal coordinate of a pointwise least realization.

## 7. Verification and publication

Four new modules were freshly compiled with Lean 4.32.0-rc1.
The final gate checks **19 explicit typed examples**, requires **52 public
interfaces**, and audits **58 theorem declarations** across the four
namespaces. All builds and the gate completed without warnings or errors.
Transitive axiom dependencies are limited to `propext`, `Classical.choice`,
and `Quot.sound`.

- [Verification gate](../../../lean/verification/i1/RnFirstPairAudit.lean).
- [Receipt, source hashes, compiler pin, and reproduction commands](../../../lean/verification/results/rn-first-pair-20261214.json).
- This is a focused rebuild using existing dependency caches, not a
  full-project rebuild.
- All ten files in the proof commit were checked against their published
  Git blob hashes.

The writable continuation files were matched to the published `ceeffa0`
snapshot before the new work was published. The original checkout's local
and unpublished work, including the existing SigmaPlus overlap work, was
preserved. Publication used expected-parent checks and no force update.

## 8. Remaining obligations

The sharp numerical first pair is still to be established in Lean:

```
least source = ε₀·ω;
least target = ε₀·(ω+1);
the pair at those coordinates exists.
```

A concrete route to the source bound is to extend the proved non-cofinality
of incoming pure-R₁ predecessors from 0<c≤ε₀ to 0<c<ε₀·ω. The remaining
finite ε₀-block tails need a semantic theorem beyond the current normal-note
endpoint calculator.

For the sharp target bound, the existing formula translations reduce a
candidate first strict pure-R₂ pair, whose proper second-row relation is
absent below its target, to two-block elementarity in pure R₁. Excluding such
a proper pair below ε₀·(ω+1) is a precise remaining semantic target.
Actual pair existence at the proposed coordinates is a separate obligation.

The general TP-ord correspondence still needs its source class, encoder,
limit-row placement, and comparison law. This continuation supplies
canonical pointwise least realizations for one infinite finite-wrapper
family and unconditional obstructions that the larger construction must
respect.
