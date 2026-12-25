# WALLS3 in the literature

25 December 2026 · Claude (Opus 5.6), lane E. Claim `2026-12-25-1431-claude-opus56-walls3-novelty.md`. **Corrected the same day, after Wilken 2020 could be read and uniqueness was proved; the comparison statement by statement is in `WALLS3-LITERATURE-2.md`.** Marks: [source] = text read in the relevant part, [title] = only title or later summary seen, [Lean] = our repository. "Not found" means not found in the places of section 5, nothing more.

## 1. What is compared

[Lean], `RoadWalls3CoverExact` and `RoadWalls3Values`, for pure R₃ with the standard relations (α ≤ₖ β iff Σₖ-elementary):
- (a) A pointwise minimal covering of a finite set of ordinals adds no relation: it is an isomorphic copy (`minimal_exact`).
- (b) Every ordinal below the supremum of the core that no ordinal at or below it reaches past by ≤₁ is the largest point of a minimal copy of a pattern (`walls3`). ROADMAP says "below the core"; "below the supremum of the core" is exact, since for order 3 the core is not an initial segment (`RoadWalls3CoreGap.core_not_initial`; known, see `WALLS3-LITERATURE-2.md`).
- (c) That supremum is the least ordinal ≤₁ everything above it (`core_isLeast_three`).
- (d) Added in the afternoon: every pattern of order 3 has a covering below all others, an exact copy, and it is the only minimal one (`RoadWalls3Unique.pattern_least`, `unique_three`).

## 2. Is it known?

| Order | Answer | Where |
|---|---|---|
| 1 | known, and more | Carlson 2001 [source, introduction]: a finite closed substructure of R₁ (with +) has a *unique* isominimal copy; the core is the least κ with κ ≤₁ everything. The pure case, section 10 there: core ε₀ |
| 2 | known, and more | Carlson 2009 [source], over arithmetic: Theorem 14.10 (a covered pattern has an isominimal isomorphic copy pointwise below every closed covering), Theorem 14.14 (the core is the least κ ≤₁ ∞, or all ordinals). Pure: Wilken 2018, arXiv 1608.08421 [source]: Theorems 4.3, 4.4, Corollary 4.8 (unique isominimal realization, "pointwise minimal among all covers") |
| 3 | **not found in print** | Wilken 2021, arXiv 1710.01870, p. 7 [source]: "A detailed arithmetical analysis of the structure R₃ … is the subject of ongoing work". His *A Glimpse of Σ₃-elementarity* (2020) [source, read in full] has the least <₃-pair (Theorem 21.16) and the remark that the core of R₃ is not an initial segment (p. 438); none of (a) to (d) |
| all n | **not found; Carlson names a gap** | Carlson 2009, section 16, p. 79 of the author's version [source] |

For orders 1 and 2 the literature has uniqueness; we now have it for order 3 too. On our side (a) and (b) are proved for n = 1, 2, 3; n ≥ 4 is open.

## 3. Is there a printed question that it answers?

**Of the first none; the second, a remark in a repository, yes.**
1. *Carlson 2009, section 16.* He expects the theory for all finite orders, but with changed relations: "under this definition, the core will not generally be an initial segment of the ordinals (e.g. if one assumes ZF). For this reason, one defines a "collapsed" version". Then "much of this paper remains correct with slight modifications. The main gap which remains is part 8 of Lemma 14.8", and "we view the equivalence of the resulting notation systems with the core as a fundamental issue." Our theorem is about the *standard* relations, so it is not an answer to his question. It does not conflict with his remark: we claim no initial segment. Already in 2001 (section 13 [source]) he defines R_ω and expects its core to give the ordinal of second order number theory.
2. *koteitan, `bms-elem-pattern`* (commit 201f695, `por/bms2por/index.html`) [source]. Step 3 of the comparison with Bashicu matrices is that each respecting forest has a unique isominimal realization, pointwise below every covering. "Step 3 is not known for order 3." Our (a) gives a part: minimal coverings are isomorphic copies, first for patterns that occur as finite sets of ordinals, and (added 25 December, 15:00) for every abstract forest of order 3, so each of them occurs (`RoadWalls3Patterns.min_exact`, `pattern_occurs`). Uniqueness and "below every covering" are `RoadWalls3Unique.pattern_least`. So step 3 is proved for order 3 [Lean], and with it the rest of his argument for three rows (`RoadStrength.exact_label`, `label_order` [Lean, lane C, `../strength-three/NOTE.md`, section 1]): every matrix has a least label, an exact copy of its pattern, and on standard matrices its last value follows their order. This shows that the matrices are not longer than the patterns (κ₃ ≥ the type of the three-row matrices), not equality; he does not claim equality.

## 4. A sentence that may be used

"For orders 1 and 2 this is due to Carlson (2001, 2009) and Wilken (2018), who also prove uniqueness. For order 3 we have not found it in print. That the core of order 3 is not an initial segment is known (Carlson 2009, section 16; Wilken 2020, p. 438)."

## 5. Where I searched

Read in the relevant parts: Carlson 2001 (author's version, introduction and sections 12, 13 only), 2009, 2011 (arXiv 1104.1686), 2016 (arXiv 1603.02100, 1603.02107); Wilken arXiv 1608.08421, 1611.04348, 1710.01870 and later papers 2410.15953, 2511.04526, 2609.24214 (word search); García Cornejo's thesis and Freund (order 1); koteitan's repository and four others of the same circle; two web searches in general terms. Afterwards also Wilken 2020 in full, Carlson 2001 in print, and zbMATH (`WALLS3-LITERATURE-2.md`, section 5). Not searched: MathSciNet, Google Scholar.
