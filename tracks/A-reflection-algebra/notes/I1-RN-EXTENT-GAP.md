# I1-RN-EXTENT-GAP — the first gap in pure R₂ least extents

**Continuation (2026-12-14, `0f581e1`):** The [proved gap reduction](I1-RN-GAP-REDUCTION.md)
discharges the separate low-realization supplier through a semantic pure-R₁
bridge, finite low chains, and initial reduct agreement. The numerical
first-target bound remains explicit. The interfaces below record the original
first milestone.

2026-12-14. Candidate A / Rₙ correspondence. Completed task: determine whether
the top-point probes `p_ep·N(0)` and `p_ep·N(3)` can have exact
rank-equals-extent images, and isolate the general obstruction. This follows
A-R1004 and its draft, and incorporates the concurrent A-R1006 top-point
calibration (`bfb2882`).

**Result.** No coverable finite positive pure-R₂ diagram has least maximum in
`[ε₀, ε₀·(ω+1))`. Consequently neither probe can have least maximum equal
to its Qi rank: the ranks are `ε₀+1` and `ε₀·ω`, respectively. Even
`p_ep` itself, of rank `ε₀`, cannot have this exact extent calibration.
The statement concerns the *maximum* of the cover; it does not exclude
`ε₀` as a distinguished internal coordinate.

**Grades.** The general gap theorem and its conditional pure-R₂
specialization are kernel-checked in
`lean/LogicUnity/CrossRepo/RnExtentGap.lean`, using the pinned
Lean 4.32.0-rc1 compiler. Every printed theorem uses only
`propext`, `Classical.choice`, and `Quot.sound`.
The pure-R₂ semantic inputs are literature plus the paper deduction below;
their instantiation is not formalized here. This distinction is part of
the theorem's statement, not an omitted proof obligation.

## 1. Exact semantic interface

Use `Pat2`, `Cov`, and `leastVal` from `RnCorrespondenceCap.lean`.
A cover of a finite diagram is an increasing injection of its points into
the ordinals that preserves the positive relations 1 and 2. Missing
relations impose no negative constraints.

Let `d` be the greatest point of a nonempty diagram `P`. Then

```text
leastVal rows P d = inf { f(d) : f covers P in rows }
```

is the least attainable maximum. Coverability is an explicit hypothesis.
The fact that `d` is greatest is also explicit: the same assertion is
false for an arbitrary marked coordinate.

For ordinals `C,T`, the two substantive semantic inputs are:

1. `PairTargetsAbove rows T`: every strict row-2 pair has target at least
   `T`.
2. `LowWithoutSecond rows C`: every coverable finite diagram whose row-2
   constraints are all diagonal has a cover with every point below `C`.

The additional order condition says row 2 implies the ambient ordinal
order. All resemblance presentations satisfy it. No assumptions on
Qi patterns, a proposed translation, or preservation of E enter this law.

The theorem is

```text
leastVal rows P d < C  or  T ≤ leastVal rows P d.
```

In particular, no least maximum belongs to `[C,T)`.

## 2. Proof of the general law

If the diagram contains a proper row-2 edge `i<j`, every cover `f`
contains the strict semantic pair `f(i)<₂f(j)`. The target lower bound
gives `T≤f(j)≤f(d)`. Since the set of covers is nonempty, its infimum is
also at least `T`.

If there is no proper forward row-2 edge, there is no backward row-2 edge
either: any existing cover would contradict order preservation. Thus all
row-2 constraints are diagonal. The low-realization hypothesis supplies a
cover below `C`; its maximum bounds the least maximum strictly below
`C`.

The second input has a small sufficient supplier. `LowFirstChains rows C`
asks for an increasing row-1 chain of every finite length below `C`.
Together with order-respecting rows and reflexive row 2, these chains
realize every positive diagram without proper row-2 edges: a full chain
preserves every forward row-1 constraint, while reflexivity preserves
every remaining row-2 constraint. This is
`lowWithoutSecond_of_chains`. A general recognition or isominimality
algorithm is not needed.

## 3. Pure-R₂ inputs and a concrete low-chain construction

Set `C=ε₀` and `T=ε₀·(ω+1)`.

Carlson and Wilken, *Tracking chains of Σ₂-elementarity* (2012), example
following Proposition 7.4, identify the pointwise least strict pair as

```text
ε₀·ω <₂ ε₀·(ω+1).
```

Wilken, *Pure Σ₂-elementarity beyond the core* (2021), introduction,
Proposition 1.1 and the following paragraph, repeats this pair and the
agreement of the row-1 structure with pure R₁ below the breakpoint.
The same proposition gives the row-1 reach recursion below ε₀. These are
the only source-specific ingredients of the gap argument.

The low chains can be constructed rather than supplied by an unspecified
finite-pattern theorem. Put `θ₀=1` and `θₖ₊₁=ω^θₖ`. For fixed `n`,
consider

```text
θₙ,
θₙ + θₙ₋₁,
…,
θₙ + θₙ₋₁ + … + θ₀.
```

All entries lie below ε₀. The reach recursion gives each entry the same
row-1 endpoint, namely the final sum. Hence the displayed sequence is a
row-1 chain of length `n+1`. Pure R₂ has the same relations on these
ordinals. The empty chain handles length zero. This proves the required
low-chain input on paper for every finite length, with no enumeration.

Source files read:

- `projects/inverse/logic-lineages/gunnar-wilken/text/2012-tracking-chains-of-varsigma2-elementarity.txt`,
  §7, Proposition 7.4 and the following example.
- `projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`,
  introduction, Proposition 1.1 and the paragraph following it.

Primary online source, checked against the local text:
[G. Wilken, 2021 preprint, arXiv:1710.01870v5, pp. 1–2](https://arxiv.org/pdf/1710.01870).
Journal version: [APAL 172 (2021), 103001](https://doi.org/10.1016/j.apal.2021.103001).

## 4. The two existing extent probes

A-R09 §4 gives the Candidate A valuations:

| Candidate A configuration | Qi rank | Exact R₂ least-maximum image |
|---|---:|---|
| `p_ep` | ε₀ | Excluded by the gap |
| `p_ep·N(0)` | ε₀+1 | Excluded by the gap |
| `p_ep·N(3)` | ε₀·ω | Excluded by the gap |

The rank equations are transparent in the unit-forest valuation
`U.t` of `UnitForest.lean`. A new bare root adds `1`, giving
`ε₀+1`. A new bare child under the existing first root changes its
exponent from `ε₀` to `ε₀+1`, giving
`ω^(ε₀+1)=ε₀·ω`. `theorem_J` proves the unit-forest rank equals
this valuation; `rank_pEp` gives the base equation. A-R09 records
the literal-row interpretations. This memo does not introduce a new
unverified map from raw rows to unit forests.

Both ordinals satisfy

```text
ε₀ ≤ rank < ε₀·(ω+1).
```

The ordinal inequalities and the resulting pair of exclusions are also
kernel-checked in `epsilon_probe_extents_excluded`, with the same explicit
pure-R₂ semantic inputs as the general specialization.

Therefore a literal equality between Qi rank and least R₂ extent is
impossible for these probes, regardless of which finite positive diagrams
one proposes as their images.

A-R1004 did not define the two finite images. The concurrent A-R1006 now
does: `K` for `p_ep`, `K0` for the added bare root, and `A1` for the added
child. Its conditional Lean calculations give tops `T`, `T+1`, and
`ε₀·(ω²+ω+1)+1`, respectively. These values all respect the gap. The
present result strengthens the obstruction from those particular diagrams
to *every* finite positive diagram, but only for identity calibration.
It does not refute A-R1006's surviving order reading `extent=h(rank)`.

A-R1006's equational reading TP-D is also different from identity
calibration: it recursively adds a tree's root value to its children's
extent. Its failure on `A1` is a separate result. The new gap theorem
must not be described as another proof of that specific recursion failure.

## 5. Why the usual ε₀ landmark survives

The familiar three-point configuration

```text
r <₁ a <₂ b
```

has the pointwise least realization

```text
r=ε₀,   a=ε₀·ω,   b=ε₀·(ω+1).
```

The root is ε₀, while the least maximum is `T`. The gap result is
consistent with this landmark. The core formed from all coordinates of
isominimal images must not be identified with the set of least maxima.

The gap therefore sharpens the negative diagnosis without claiming that
pure R₂ cannot describe the ordinal ε₀. It also does not refute
rank-preserving maps to distinguished coordinates, maps with a
nonidentity calibration, or factorization through an ordinal notation
system. Each of those needs its own mathematical statement.

## 6. Consequence for a continuous extent bridge

Suppose an existing first-wave normalization supplies a sequence of
image extents `v_m` with supremum ε₀. No finite positive R₂ diagram can
have that supremum as its least maximum. Thus an extension sending
`p_ep` to a finite diagram cannot simultaneously retain those extents
and require them to be cofinal in the new image's least extent.

The general conditional statement is `no_extent_at_gap_sup`: if
`sup_m v_m=C<T`, no image least maximum equals that supremum.
This result uses a specified cofinality hypothesis; it does not infer
commutation with E from finite landmark agreement.

For a transformed calibration, the first new extent must jump across
the gap or some earlier normalization must change. A bridge through
distinguished coordinates avoids this particular obstruction but remains
subject to A-R1004's other hypotheses and to its own preservation laws.

## 7. Scope and next exact obligation

This task establishes a general obstruction for positive coverings,
which are the semantics used by `Cov`. Signed diagrams, fixed
parameters, and additional arithmetic symbols are separate interfaces:
the universal-chain supplier need not preserve their extra constraints.

The remaining formal obligation specific to pure R₂ is to instantiate
`LowFirstChains rows ε₀` from the existing pure-R₁ calculator plus a
proved agreement theorem, and to instantiate the least-pair bound.
The gap law itself is independent of those implementations.

For a constructive correspondence, the next object must specify all
three items together: a source class in Candidate A (for example, a
normal-form grammar), a finite R₂ diagram assigned to each object, and
whether the value is its least maximum or a marked coordinate. A transformed value map must state its
successor and limit laws. Naming ordinal landmarks alone does not define
that object.
