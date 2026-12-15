# R_n first-pair minima and symbolic unit calibration

Date: 2026-12-14  
Status: **Lean checked**.  
Implementation: [RnFirstPairMinima.lean](../../../lean/LogicUnity/CrossRepo/RnFirstPairMinima.lean)

## Completed task

If a presenting ordinal structure admits rows 1 and 2 and contains any strict
second-row pair, then a **unique pair simultaneously minimizes both
coordinates** among all strict second-row pairs.

No numerical first-source or first-target assertion is assumed. The
arithmetic flag and other admitted relation labels are unrestricted.
Existence of a proper second-row pair remains a hypothesis.

The module defines

```
firstSource rows := least source coordinate of the two-point pair diagram;
firstTarget rows := least target coordinate of the two-point pair diagram.
```

Its main theorem, `firstPair_minima`, proves that these two ordinals
themselves form a strict second-row pair. The predicate `FirstPair rows c T`
records all four conclusions:

```
c < T;
rows 2 c T;
∀ p q, p < q → rows 2 p q → c ≤ p;
∀ p q, p < q → rows 2 p q → T ≤ q.
```

The theorem `firstPair_isLeast` states pointwise leastness directly in the
product order on ordinal pairs. `firstPair_unique` proves uniqueness of
the pair satisfying these conditions.

## Why separate coordinate minima can be joined here

The earlier [coordinate-attainment law](I1-RN-EXTENT-SUCCESSOR.md) gives
attainment of each coordinate minimum separately. It does not generally
put all coordinate minima into one realization.

For the strict two-point second-row diagram, the pair cap supplies the
additional argument.

Let c be the minimum source and T the minimum target. Choose a target-minimum
witness a<₂T. Since c minimizes sources,

```
c ≤ a < T.
```

Choose a source-minimum witness c<₂b. Target minimality gives T≤b.
If T<b, downward passage from row 2 gives c≤₁b, while the completed pair
a<₂T lies wholly below b. The general pair cap then forces a strict
second-row pair below c. Its target must be at least T, so T<c, contradicting
c<T.

Therefore b=T. The source-minimum witness is exactly c<₂T, establishing
joint attainment.

The proof does not need a comparison between a and c beyond c≤a.
The pair cap only requires the witnessed pair's target T to be strictly
below b.

## The first-target restriction

`pair_target_eq_of_source_le` gives a further uniform constraint.
If `FirstPair rows c T`, p≤T, and p<₂q, then

```
q = T.
```

Target minimality rules out q<T, and the pair cap rules out T<q.
In particular, the minimum source c has exactly one proper second-row
target, T. This does not assert that every p≤T has a proper second-row
edge, nor that all pairs ending at T have source c.

For pure-R₂ presentations, the preceding continuation's
`RnGapReduction.first_iff_cutoff` can now be applied to this canonical
pair. Each source a≤T has precisely its pure-R₁ reach restricted to targets
at most T. Sources whose pure-R₁ endpoint is earlier retain that earlier
endpoint.

## Symbolic calibration of every finite wrapper

The completed [ancestor-supply theorem](I1-RN-ANCESTOR-SUPPLY.md) derives
arbitrarily long finite lists of first-row ancestors from every actual
proper second-row pair. Combining it with joint pair minimality gives:

```
wrapped_leastTop:
  leastVal rows (pairWithRoots n) (pairTop n) = firstTarget rows.
```

This holds for every finite n from only the presentation and existence
of a strict second-row pair. There is no independent first-pair bound,
ancestor supplier, or numerical calibration premise.

The stronger `wrapped_exact_isLeast` gives the same least attainable
maximum for exact realizations of the whole two-relation signature:
row 1 is the full forward chain, and row 2 consists of the diagonal plus
the designated source-to-target pair. The minimum source bound, now a
theorem, prevents extra proper second-row edges from the added ancestors.

Finally, `unit_wrapping_at_firstTarget` combines this target result with
the existing source-rank law. For every finite n,

```
rank(wrap n pEp) = ε₀,
leastTop(pairWithRoots (n+1)) = firstTarget rows.
```

The wrapped sources hereditarily have no empty unit limits. The source
rank assertion is in the verified unit-forest syntax `HasRankU`; this
module adds no raw-tape validity or translation theorem.

## Scope

The result supplies a canonical symbolic first pair and a whole family of
exact finite targets with a common least top. Identifying that pair with
`(ε₀·ω, ε₀·(ω+1))` remains a separate numerical theorem.

This module proves pointwise leastness for the **two-point pair**. Its
least-maximum result alone does not establish simultaneous ancestor minima.
The subsequent completed [wrapping-minima theorem](I1-RN-WRAPPING-MINIMA.md)
proves that additional preservation step and gives unique pointwise least
exact realizations for every finite wrapper. General isominimality beyond
that family, a general unit-forest encoder, its limit-row placement, and
TP-ord comparison remain separate.

## Verification

The module compiled without warnings with Lean 4.32.0-rc1. The third
continuation's gate checks its typed interfaces together with the ancestor
and numerical-lower-bound modules, and collects theorem axioms transitively.
The published receipt records source hashes and exact audit counts.

Only new files in the writable continuation checkout were created. Upstream
developments and the original checkout's existing work were preserved.
