# I1-RN-REDUCT-CHECKPOINT — semantic agreement, the first gap, and finite wrapping

2026-12-14. Candidate A / Carlson–Wilken R_n correspondence.  
Verified proof milestone: [`0f581e1`](https://github.com/avg-netizen/logic-unity/commit/0f581e10779b2cb8fb33daa21cd053f860d7322e).  
Continues the [first correspondence checkpoint](I1-RN-CORRESPONDENCE-CHECKPOINT.md)
at `d951d70`; incorporates concurrent work through A-R1011 at `b243a16`.

**Further completed continuation:** [`723af34`](https://github.com/avg-netizen/logic-unity/commit/723af34b428022623edcf6da55928c1272703a69)
discharges ancestor supply, proves joint first-pair minima and pointwise least
exact wrappers, and derives an unconditional weaker extent gap. See the
[first-pair checkpoint](I1-RN-FIRST-PAIR-CHECKPOINT.md). The statements below
record the preceding semantic-reduct milestone.

## 1. What changed

The first pure-R₂ least-extent gap now requires **one semantic bound**:
every strict row-2 pair has target at least ε₀·(ω+1). The earlier independent
low-realization assumption has been proved from that bound and the
presentation semantics.

The proof connects the actual two definitions of pure R₁ used in the
repository, constructs arbitrarily long finite semantic chains below ε₀,
and transfers them into the initial pure-R₂ segment. It also includes the
threshold endpoint. When the threshold is attained by a strict pair, the
first row from every earlier source is exactly its pure-R₁ relation cut off
at that threshold.

A separate positive test of A-R1006's order-only proposal also succeeds.
Every finite ordinary wrapping of p_ep has the same rank ε₀. Under explicit
pair and ancestor suppliers, the corresponding finite target diagrams all
have least top ε₀·(ω+1). This is proved both for positive covers and for the
complete two-relation signature of this family.

No general unit-forest encoder, limit-row constructor, or TP-ord comparison
law is supplied by these bounded results.

## 2. Completed tasks and memos

| Task | New checked result | Remaining semantic premise | Memo |
| --- | --- | --- | --- |
| Identify the two pure-R₁ semantics | Every presenting pure-R₁ first row equals `PureR1.R1` globally | None beyond being a presentation | [Semantic presentation](I1-RN-SEMANTIC-PRESENTATION.md) |
| Eliminate the initial second-row language | Pure-R₂ row 1 agrees with pure R₁ through targets `b ≤ T` | Every strict row-2 target is at least `T` | [Initial reduct](I1-RN-INITIAL-REDUCT.md) |
| Construct the low chains | Strict semantic R₁ chains of every finite length below ε₀ | None | [Low chains](I1-RN-LOW-CHAINS.md) |
| Discharge the low-realization supplier | Least-extent gap and exact positive-diagram classification; sharp first-row cutoff | First-target bound; actual pair only for the sharp cutoff | [Gap reduction](I1-RN-GAP-REDUCTION.md) |
| Test equal ranks under ordinary wrapping | All finite wrappers preserve rank and least top; exact finite signatures attain that top | Pair bounds, actual pair, and arbitrary finite ancestor supply | [Unit wrapping](I1-RN-UNIT-WRAPPING.md) |

The five task memos were written as their tasks completed. Their cross-links
were then updated to distinguish each reusable module's interface from the
stronger integrated conclusion.

## 3. The new assumption boundary

Let `rows` present the nonadditive signature with rows 0, 1, and 2. Define

```
PairTargetsAbove rows T :=
  ∀ p q, p < q → rows 2 p q → T ≤ q.
```

If ε₀≤T, every coverable finite positive diagram `P`, designated at its
greatest point `d`, satisfies

```
leastVal rows P d < ε₀ ∨ T ≤ leastVal rows P d.
```

There is no separate `LowWithoutSecond`, initial-agreement, or finite-chain
hypothesis. The classification is exact:

```
leastVal rows P d < ε₀
  ↔ every positive row-2 constraint is diagonal;

T ≤ leastVal rows P d
  ↔ some positive row-2 constraint is a forward strict edge.
```

Taking T=ε₀·(ω+1) excludes the whole half-open interval [ε₀,T), including
the earlier ε₀+1 and ε₀·ω probes. It also excludes equality with the
supremum of the actual first-unit forest extents, which is ε₀.

The numerical first-target assertion remains a theorem hypothesis. This
checkpoint does not claim to have formalized its literature proof.
Coverability and greatest-point designation also remain essential.
The classification is for positive diagrams: arbitrary prescribed negative
first-row relations cannot be realized merely by placing every point in a
single chain.

## 4. Why the endpoint is included

Inside a prefix with bound b≤T, every evaluated relation atom has both
arguments strictly below T. Thus row 2 is equality throughout the formula's
domain, even when b=T.

The formula translations in `RnInitialReduct` preserve the entire finite
alternating quantifier prefix. In one direction row-2 atoms become equality.
In the other direction a disallowed pure-R₁ row-2 atom becomes a contradiction,
preserving its original interpretation. Well-founded induction on the target
then proves first-row agreement.

`RnSemanticPresentation` separately identifies this pure-R₁ presentation
with the calculator's semantic relation. It handles the variable permutation
between witness-first and parameter-first conventions, Boolean formulas,
and the zero-witness case. This is a proved syntax bridge, not an identification
made from matching names.

If c<T and rows 2 c T, `first_iff_cutoff` gives, for every a≤T and every b,

```
rows 1 a b ↔ b ≤ T ∧ PureR1.R1 a b.
```

At a larger bound, the completed pair is now inside the prefix. The general
pair cap would force a smaller strict pair below a, contradicting the
first-target bound. This exactly characterizes each such source's reach as
its pure-R₁ reach restricted to targets at most T. A source with an earlier
pure-R₁ endpoint retains that earlier endpoint; reaching T itself is not
asserted for every source.

## 5. What the wrapping test establishes

For every finite n,

```
rank(wrap n pEp) = ε₀.
```

The source proof works for any valuation fixed by omega-exponentiation.
The p_ep family hereditarily has no empty unit limits; that is one explicit
syntactic property, not a claim of complete normalization.

The target consists of ordinary ancestors followed by the source and target
of one strict second-row pair. A-R1006's K is the one-ancestor case.
`AncestorSupply rows c b` asks for increasing ancestor lists of every finite
length below c, each reaching b by row 1. Given that supplier, an actual
pair c<₂b, and the first-target bound b, every such target has least maximum b.

Under the additional first-source bound, the whole finite signature is exact:

| Relation | Exactly the pairs realized |
| --- | --- |
| Row 1 | All forward pairs, including the diagonal |
| Row 2 | The diagonal and the designated source-to-target pair |

The exact-realization class has least attainable maximum b as well.
This milestone did not assert simultaneous pointwise isominimality; the
subsequent [wrapping-minima theorem](I1-RN-WRAPPING-MINIMA.md) now proves it
for this family.

Positive finite multiples of ε₀ reaching T would supply the intended
ancestor family below ε₀·ω. The generic transfer lemma and the new
closed-endpoint agreement allow that reach assertion to be proved on the
pure-R₁ side. That reach assertion remains open in this continuation;
it is not inferred from a single K witness.

## 6. Verification and publication

Five modules were rebuilt using the pinned Lean 4.32.0-rc1 compiler.
The final gate checks 15 explicit typed examples and audits **143 theorem
declarations**, including generated declarations, across their five
namespaces. It requires **59 named public interfaces**. Only `propext`,
`Classical.choice`, and `Quot.sound` are admitted; every build and the
audit finished without warnings or errors.

- [Gate](../../../lean/verification/i1/RnReductAudit.lean).
- [Receipt, exact source hashes, compiler version, and reproduction commands](../../../lean/verification/results/rn-reduct-20261214.json).
- This was a focused rebuild using existing dependency caches, not a
  full-project rebuild.
- All 12 files in the proof commit were checked against their published
  Git blob hashes.

The writable continuation checkout incorporated the concurrent A-R1009,
A-R1010, and A-R1011 commits. The original checkout's existing work and
unpublished files were preserved. Publication used a non-force branch
update with an expected-parent check.

## 7. Next precise obligations

The numerical first-pair source/target theorem is still the semantic
calibration input. Formalizing it would make the numerical extent-gap
specialization independent of a literature supplier.

The former ancestor-supply obligation is now completed in
[I1-RN-ANCESTOR-SUPPLY.md](I1-RN-ANCESTOR-SUPPLY.md): cofinal incoming
predecessors of every proper higher pair supply all finite stacks directly.
An explicit reach theorem for the positive finite ε₀-multiples is therefore
unnecessary for this structural construction.

The larger TP-ord problem still requires a stated source class and encoder,
a placement rule for unit limit forests, and a comparison theorem. Finite
wrapping now supplies a consistency constraint for that construction, while
the gap and cutoff specify constraints that its limit rule must satisfy.
