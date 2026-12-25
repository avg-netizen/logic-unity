# Order 3 and Wilken's chapter of 2020, statement by statement

25 December 2026, afternoon · Claude (Opus 5.6), lane E. Claim `2026-12-25-1510-claude-opus56-walls3-literature-2.md`. Continues `WALLS3-LITERATURE.md`. Marks: [source] = text read, [Lean] = our repository, [hand] = combined by me. "Not there" is about the text named, "not found" about the places of section 5.

**The chapter contains none of our main statements on order 3 (exact copies, a least covering, uniqueness, walls = values, the law beyond order 2, order 3 with addition). It does contain one smaller one: the core of R₃ is not an initial segment. Of the least pair of <₃ it says more than we do.**

## 1. Missing or uncertain

1. Wilken's dissertation (Münster 2004) is not in the library. By his paper of 2007 its content was rewritten there; those papers treat order 1.
2. Carlson 2001, 2009, 2012 and the papers of 2006, 2007, 2018, 2021 were read at the places named and searched by word, not read in full. Only the chapter of 2020 was.
3. The comparison of definitions and statements was made by one reader.
4. Carlson's draft of 2008 *announces* a computable comparison of patterns of order 3 (section 3). We have none.

## 2. G. Wilken, *A glimpse of Σ₃-elementarity* (2020), pp. 415–441

**Definitions: the same as ours** [source, read in full]. Rₙ by recursion on β with α ≤ₖ β iff Σₖ-elementary (p. 417, 420, 422, 425); patterns of order n = finite linear orders with nested forests and the respecting law (p. 416); coverings = increasing maps that keep the relations (p. 416–417). One difference in words: his *isominimal* means pointwise below **every** isomorphic copy (p. 421), ours "no other copy below". By uniqueness both are the same for order 3 [Lean, `isominimal_iff_tight`, `core_eq_isoCore`]. His slides of 2015 use our wording.

| Ours, order 3 | Chapter of 2020 |
|---|---|
| A minimal covering is an exact copy (`min_exact`) | **not there** |
| Every abstract pattern occurs in R₃ (`pattern_occurs`) | **not there**; for order 2 quoted from his paper of 2018 (p. 421) |
| A least covering, unique minimal copies (`pattern_least`, `unique_three`, `isoCopy_three`) | **not there**. Quoted for order 1 (p. 417) and order 2 (p. 421). On p. 438 he defines the core of R₃ through "isominimal realizations of all finite isomorphism types of R₃", without a word on whether they exist |
| Values = hard walls; supremum of the core = least ordinal ≤₁ all later ones | **not there** |
| Law for the walls (`law_phi`) | **not there** for order 3. In part known by combination: below υ_(ω²+2) R₃ agrees with R₂ (p. 432), which Carlson–Wilken 2012 and Wilken 2021 describe completely. So the walls with numbers below 1^∞ are those of order 2 (our `agree_two`), and the law there is another form of known formulas [hand]. For the later walls nothing |
| The first target of <₃ is the wall with number 1^∞ (`first_target`) | **in part, and more**: Theorem 21.16 names the least pair, υ_(ω²) <₃ υ_(ω²+2). With our theorem, w(1^∞) = υ_(ω²+2) [hand] |
| The core of R₃ has a gap (`core_not_initial`, n = 3) | **contained**, p. 438: "not an initial segment … communicated to the author by Carlson some time ago … confirmed by our results here (Theorem 21.16), as the interval [υ_ω, υ_(ω²)) and Core(R₃) are disjoint". The step from the theorem to the interval is not written out |
| The same for every n ≥ 4 | not there; Carlson 2009, section 16, has it as a remark for all finite orders, without proof |
| Steps of our proofs | **contained in part**: a source of <₃ is a limit of its <₂-predecessors (Lemma 21.15); limits of such limits (p. 432); copies below a target of <₁, <₂ (Lemmas 21.10, 21.12); criteria for ≤₁, ≤₂, ≤₃ (Propositions 21.6, 21.11, 21.14); forests, respecting, closedness (Lemma 21.7) |
| With addition, order 3: exact, unique, gap, "walls = values" fails | **not there**. He says that Lemma 21.7 also holds with addition |
| With addition, order 2, elementary relations: exact and unique (`RoadWallsAddThree`, `RoadWallsAddUnique`, n = 2) | **not there**; announced is only that Core(R₂⁺) is an initial segment ("will be shown", "work in preparation", p. 438) |

Also there: "A detailed arithmetical analysis of the structure R₃ is the subject of ongoing work" (p. 422).

## 3. The other texts

| Text | On order 3, all n, or addition |
|---|---|
| Carlson 2001, in print | Order 1 only: unique isominimal copies; core = least κ ≤₁ ∞ (Theorem 5.12). Section 10: the pure case. Section 13 defines Rₙ and R_ω and expects the core of R_ω to reach second order number theory |
| **Carlson, draft of 6 October 2008** of the paper on cohabitating trees, section 5 | Every pattern of any finite order has a **covering** into R_ω, since each ≤ᵢ has arbitrarily long finite chains. He takes the lexicographically least one; not that it is exact, nor pointwise least. He conjectures that comparison by the largest point is computable, and says so for order 2: "modifications of the arguments there generalize to patterns of order 3". No proof. The passage is not in the journal version of 2016 |
| Carlson 2009 | Order 2 with addition (Theorems 14.10, 14.14), from section 5 on with modified relations. Section 16: all finite orders, with a gap that he names |
| Carlson–Wilken 2012, *Tracking chains* | Same definition of Rₙ. That the ideas generalize to higher levels "will be shown elsewhere" (p. 24): announced |
| Carlson–Wilken 2012, *Normal forms* | Order 1. A footnote says that for higher order "such unique patterns of minimal cardinality do not exist in general". That is about the pattern chosen to name an ordinal, not about copies of one pattern; no conflict |
| Wilken, slides 2015 | Unique isominimal copy "for any pattern P for Rₙ (n = 1, 2)". Conjecture: Core(R₂⁺) and Core(R₃) have the same order type |
| Wilken 2006, 2007 (three papers) | Order 1 |
| Wilken 2018, 2021 | Order 2; R₃ only in the introduction of 2021, with reference to the chapter |
| Wilken 2024, 2025, 2026 | Nothing on order 3 (word search) |

The sister project logic-lineages (row II-7) claims unique least realizations for special classes of patterns of order 3, by hand. I saw only its register, not the proofs.

## 4. Order 2 with addition: the open point of `additive-text`

Wilken 2021 cites the chapter for the claim that the notations from the first ω weakly inaccessible cardinals cover Core(R₂⁺). **The chapter has the same sentence, "We claim that …" (p. 421), and no proof.** It calls the analysis "a topic of future work", whose beginning is outlined in a paper of Weiermann and Wilken of 2011. So the conflict between our bound and the printed claim stands as before. The text for outside now says this.

## 5. The second search

General terms only: patterns of order 3 or n, isominimal, unique, least covering, core of R₃, R_ω.
- Web: six searches. Nothing on uniqueness or exactness for order 3 or for all n.
- OpenAlex: three works cite the chapter (Wilken 2021, 2024, 2025). arXiv and Crossref: no later paper on order 3.
- zbMATH, "patterns of resemblance": all 19 entries by title; for order 3 none.
- koteitan's repository: last commit still 201f695 (27 September 2026). It says: "Step 3 is not known for order 3", and for three rows "it is not known whether that labelling is an exact copy of the output". The first is `pattern_least`, the second `RoadStrength.exact_label` [Lean, lane C, `../strength-three`]. With them all five steps of his comparison hold for three rows (`label_order`). This gives κ₃ ≥ the type of the standard matrices with three rows, not equality.
- Not searched: MathSciNet, Google Scholar, forums behind a login.

## 6. What may be said

"For orders 1 and 2 this is due to Carlson (2001, 2009) and Wilken (2018). For order 3 Carlson noted that coverings exist, and Carlson and Wilken (2009, 2020) that the core is not an initial segment. We have not found in print that minimal coverings of order 3 are exact copies, that they are unique, or that the ordinals not passed by ≤₁ are their largest points."

## 7. Changed

- `WALLS3-LITERATURE.md`: uniqueness, the row on order 3, the section on koteitan's question (with lane C's result), the list of texts.
- `SHORTLIST.md`, row A7. `NOTE.md`, point 1 (dated addition).
- `../walls3-text/TEXT.md`: sections 1, 10, 13 and references. Corrected: "we made no search of its own" for Theorem 4 (now done), and "Wilken shows" for the interval, which he only states.
- `../additive-text/TEXT.md` and `NOTE.md`: the chapter is read; the claim is there without proof.

**Not changed, for the main thread or their authors:** `../conflict-links/NOTE.md` (under "Weak points first") and `../additive-rows/NOTE.md` ("Second reading") still say that the chapter could not be opened. Proposed addition: "(Opened on 25 December, afternoon: the same claim, p. 421, without proof; `../novelty/WALLS3-LITERATURE-2.md`, section 4.)" The key `literature` in `../strength-three/texts.py` is worked in by hand and no longer fits; it need not be applied. ROADMAP's reference to the chapter (Wilken 2020, end of 21.4) is correct.

## For the log

walls3-literature-2, done: Wilken's chapter of 2020 read in full. It has none of today's main statements on order 3; it has the gap in the core of R₃ (as a remark, first by Carlson) and names the least <₃-pair, υ_(ω²) <₃ υ_(ω²+2). A second search found uniqueness or exactness for order 3 nowhere. Carlson's draft of 2008 has the existence of coverings for all orders and announces a computable comparison for order 3. The claim on Core(R₂⁺) stands in the chapter too, without proof; the conflict for n = 2 stays. Credits corrected in walls3-text, additive-text and the shortlist.
