# Are the main results of the two texts already known?

25 December 2026 · Claude (Opus 5.6), subagent, lane C · claim `2026-12-25-0117-claude-opus56-novelty-search` · reading only; `patterns-text/TEXT.md` and `ladder-use/TEXT.md` are not changed.

**Result.**
1. **The main idea of the patterns text is not new.** koteitan proved in Lean in September 2026, for every number of rows, that expansion ends, with labels in Carlson's R_N. For two rows the strict fall of the least covering is there too, for three rows in a weaker form. Our text says that nothing beyond Hunter's remark was found. That sentence is wrong and must go before the text is shown to anyone.
2. **The four maximal order types for (K₁), (K₂), (K₃), (K₄) are known**: they are values of one formula of Diana Schmidt (1979).
3. Not found: κ_N as a bound for the matrices and the sizes by citation, the counterexample for N = 2, 3, the finite proof for two rows by coverings, the rows (C₁) and (C₂), the chain of separations.

## Missing, and weak points

* **zbMATH was not searched**: its search pages refuse programs (403). It has a separate interface for programs; I did not use it, because the order was not to go around a refusal. Whoever wants this gap closed can search there by hand: "patterns of resemblance", "maximal order type", "Bashicu".
* **Google Scholar did not open** (it only shows a check of the session). MathSciNet was not tried.
* **The Googology wiki (Fandom), English and Japanese, refuses (402).** So the wiki pages and blogs there are known only through search results and through other people's copies. The most important one not read: C7X, "BM4 and Pure Patterns of Resemblance". apeirology.com could not be reached.
* Schmidt's own text (1979, printed 2020) was not opened: Springer answered 503, ResearchGate 403. Her theorem is quoted from Van der Meeren's thesis. Rathjen and Weiermann 1993 was not opened either.
* koteitan's proof: I read the descriptions, two of the proof notes and the end file `Main.lean`. I did not build it and did not check its axioms.
* The general search engine gives summaries by a program. Where only such a summary was seen, this note says "search result only".
* **Two of my search queries went further than the order allows.** One contained the ordinal φ(1,1,Γ₀+1,0), which is a result of ours; one joined "order 3", "Π¹₂-comprehension", "lower bound" and "Bashicu", which is close to our statement for N = 3. Neither named the user, the project or a file. They cannot be taken back.

## 1. The patterns text

| Claim | Finding |
|---|---|
| Expansion ends for every matrix, by coverings in R_N (section 2, part 2) | **known** for standard matrices, all N, in Lean: koteitan [K1], `terminates`, `StdR_wf`, 17 September 2026. For all matrices, standard or not: koteitan [K2], `terminates`, 27 September 2026, but with other relations (each level only Σ₁). Both opened |
| Finite reflection for ≤₁, …, ≤_N (section 3) | **known**: [K1], `reflect_gen`, with formulas Φₘ that say "y ≤ₘ the top" from inside, as ours do. The formulas differ in form. Opened |
| e(A[n]) < e(A) (part 1) | **special case known**: N = 1, 2, for standard matrices, on koteitan's page `por/bms2por` [K3], from [K1] and Wilken 2018 (Theorems 4.3, 4.4, Corollary 4.8). For N = 3 the page says that the least ordinal that can label the last column keeps the order. That is our e(A), up to the change from R₃ to R_ω. For N ≥ 4 not stated there; it follows from [K1] in the same way. Opened |
| The points are the columns, the relations are the ancestors (section 1) | **known**: [K3]. Opened |
| Type of the standard matrices with N rows ≤ κ_N (parts 3, 4) | **not found** as a statement. It is one step from [K3]. [K1] says of the size of its labels that "where they lie is unknown" |
| κ_N ≥ \|Π¹_{N−1}-CA₀\|, sup κ_N ≥ \|Z₂\| (section 5) | **not found**. The matrix side is known as cited in our text |
| Expectation that both have the same limit | **known as an expectation**: the Googology wiki on Miraheze, "Patterns of resemblance", reports that people found strong correspondences between pure patterns of higher order and the matrices, "and likely the same limit"; the page itself asks for a source. Its page on the matrices dates the discussion to 2021. C7X's blog (search result only) reports from YtoSK that pure patterns of order 2 correspond closely to two rows |
| κ₂ = 1^∞ | **known**, as our text says |
| Order type for two rows is that of Π¹₁-CA₀ | **known**: P進大好きbot 2018 (termination; opened in Naruyoko's shortened LaTeX copy, which leaves out the proofs), Naruyoko 2022 (the translation to Buchholz's terms is an order isomorphism onto the terms below D₀D_ω0). Both are formalized in koteitan/pss-proof. Description opened |
| Some pattern has a value that no standard matrix has, N = 2, 3 (section 4) | **not found**. [K3] has a remark of another kind: the least covering does not give the ordinal of the matrix |
| Upper bound κ_N ≤ σ_N by hand; each pattern has a covering in Π¹_{N+1}-CA₀ | **not found** |

**The proof for two rows (`cover-order-matrices/NOTE.md`).**

* *Hunter's wish.* Section 3 of arXiv 2307.04606v3 asks for a "self-contained" proof of the well-order of the whole system, "using only concepts that are directly related to BMS, which excludes stability and ordinal collapsing functions". It is about all rows, not two. Ours does not fulfil it: two rows only, and Carlson's theorem is a hypothesis.
* *The 2018 proof.* It translates standard matrices into Buchholz's terms and shows that expansion lowers the term (main theorem in section 7.7 of the copy). It uses the well-order of those terms. It has no coverings.
* **Known: a proof for two rows without ordinals**: koteitan, yet-another-pss-proof (v1.3.7, 2026), in Lean and Isabelle. It uses a tree notation p_a(b)+c and Buchholz's iterated inductive sets (1987). So "without ordinals" alone is not a difference. Description opened.
* *Not found:* "a covered standard matrix is not larger" by finite combinatorics, and the well-order for two rows from Carlson's Theorem 4.1 over a weak theory. The statement itself, proved with ordinals, follows at once from [K3] for two rows: a covering of B gives one of A, and the least covering is strictly increasing.

**Dates.** The first note here with the theorem is of 24 December 2026 (`patterns-matrices`, commit 5490aff), three months after [K1]. `literature-problems/NOTE.md` names other projects of koteitan but not this one.

## 2. The text on Kruskal's theorem

**Schmidt's theorem**, as quoted in J. Van der Meeren, *Connecting the two worlds* (thesis, Ghent 2015), Theorem 1.79, page 39 [opened]. Let Tˢ(X₀, …, Xₙ) be the ordered trees in which a node with i successors has a label in Xᵢ. The labels of different Xᵢ are not comparable. For countable well-partial-orders Xᵢ

> o(Tˢ(X₀, …, Xₙ)) ≤ ϑ(Ωⁿ·o(Xₙ) + … + Ω·o(X₁) + (−1 + o(X₀))), with equality if the ordinal in the brackets is at least Ω³.

Closed terms over a signature with the embedding of our section 1 are these trees, Xᵢ being the set of symbols with i places. With finite antichains for the Xᵢ [hand]:

| Row | o(X₀), o(X₁), o(X₂), o(X₃) | Formula | Our value |
|---|---|---|---|
| (K₁) | 1, 1, 0, 1 | ϑ(Ω³+Ω) | the same |
| (K₂) | 1, 1, 1, 1 | ϑ(Ω³+Ω²+Ω) | the same |
| (K₃) | 1, 1, 2, 1 | ϑ(Ω³+Ω²·2+Ω) | the same |
| (K₄) | 4, 0, 0, 4 | ϑ(Ω³·4+3) | the same |

| Claim | Finding |
|---|---|
| Maximal order types of (K₁) to (K₄) (Theorem 3) | **known**: Schmidt 1979, by the table. Number in her own text not seen; printed as "Well-partial orderings and their maximal order types", in *Well-Quasi Orders in Computation, Logic, Language and Reasoning*, Springer 2020, 351–391 |
| "One more than our value" for Σ (section 4) | **explained in the literature**: the thesis, page 58, takes away a least element of X₀, which is the "−1 +" in the formula |
| (K₂) with the two arguments of h exchanged: same type | **special case known** for other orders: Theorem 2.7 of the thesis has this for trees without labels, n ≥ 3; for T(X₀, …, Xₙ) it is a belief there (after Theorem 2.7). Schmidt, Van der Meeren and Weiermann, in *The Legacy of Kurt Schütte*, 2020, 253–264, not opened, may have it |
| Type of (C₂) = (C₂′) | **upper bound: follows from Schmidt's formula** [hand, new in this note, no second reader]. Let Y be the terms over c, h, k. A term k(x, y) with y in Y is a node with one successor x and the label y. So the terms of (C₂′) are the trees of Tˢ({c}, {g} ∪ Y, {h}, {f}), and their embedding has at least the relations of these trees. With o(Y) = Γ₀ the formula gives ϑ(Ω³+Ω²+Ω·(Γ₀+1)), our value. o(Y) = Γ₀ is by hand in `kruskal-sizes/NOTE.md` (ntSent). The thesis reports Γ₀ for ordered binary trees with two labels, from an unpublished preprint of Friedman and Weiermann (pages 63, 64); it does not say there whether the two labels are comparable, so this is support and no proof. **The lower bound was not found** |
| Type of (C₁); coverings of tables; the bound for heights | **not found**. Carlson's papers on coverings of patterns give no maximal order type |
| Theorem 1: each row ⟺ its system has no descending sequence, over RCA₀ | **special case known**: for trees without labels RCA₀ proves KT(ω) ⟺ ∀n KT(n) ⟺ the well-order of ϑ(Ω^ω) (Rathjen and Weiermann 1993, quoted as Theorem 2.5 in Buriola and Weiermann, arXiv 2511.11297v3; opened). For a single finite signature: not found |
| Theorem 2: the chain of separations | **not found**. Nearest: Buriola and Weiermann, same paper, Theorem 3.3, Corollary 3.1 and Proposition 3.1: RCA₀ + ∀n KTℓ(n) has the ordinal ϑ(Ω^ω+ω) and RCA₀ + KTℓ(ω) has ϑ(Ω^{ω+1}), so the first does not give the second. The method, comparison of ordinals, is the usual one |
| Finite forms (section 5) | **the kind of statement is known** (Friedman; Simpson 1985). For these six rows, and the separations between them: not found |

*Caution about Schmidt's text.* Chopra and Pakhomov, arXiv 2602.09830, section 4, say that one of her proofs has "a fatal flaw". This is Theorem 3.6 on transfinite sequences, not the theorem on trees used here.

## 3. Where I searched

* **Opened:** arXiv through its own interface ("Bashicu": only Hunter's paper; "patterns of resemblance"; "maximal order type"; "Kruskal" in math.LO); MathOverflow through its own interface (the same words; new: 487352, on additive patterns of order 1, not relevant); the Googology wiki on Miraheze (two pages); GitHub: the lists of koteitan, hzyhhzy, Phyrion1343 and apgoucher, 19 descriptions; the papers named above. Among the 14 descriptions searched by program for the names "Carlson" and "resemblance", none had them; the other five, by koteitan, were read, three of them only in their first part.
* **General search engine:** 22 searches, four in Japanese.
* **Refused or not reachable:** zbMATH, Google Scholar, Fandom, Springer, ResearchGate, Royal Society, apeirology.com, Leeds.

## 4. Proposed changes (not applied)

Each old passage occurs exactly once in its file (`check.py`).

**`patterns-text/TEXT.md`**

A1. Old:
> The theorem carries this out, with Hunter's plan of proof.

New:
> koteitan carried this out in Lean in September 2026, for every number of rows, with labels in R_N (github.com/koteitan/bms-elem-pattern): expansion of standard matrices ends. For one and two rows a page of that project also gives part 1, with Wilken's theorem on least coverings, and for three rows a form of it. We found this only after our own proof. What we add is the statement on order types, parts 3 and 4, and part 1 for all N and all matrices.

A2. Old:
> **The result.** We found no lower bound for κ_N with N ≥ 3 and no comparison of patterns with these matrices beyond Hunter's remark. This does not show that there is none.

New:
> **The result.** The comparison of patterns with these matrices is not new: see koteitan's project in section 2, which has the same map from matrices to patterns and a proof of finite reflection for all N. A wiki page reports the expectation that both have the same limit, without a source. We found no statement on the order types κ_N for N ≥ 3 and no lower bound for them, and nothing on patterns that the matrices miss. This does not show that there is none.

A3. Old:
> Google Scholar, MathSciNet, zbMATH and Japanese sources were not used. Two wiki pages on patterns could not be opened.

New:
> A second search took in Japanese sources, MathOverflow and the projects on GitHub. Google Scholar, zbMATH and the Googology wiki on Fandom did not open for us; MathSciNet was not used.

A4. Old:
> 3. The search for earlier work was short (section 6).

New:
> 3. The main idea and a large part of the theorem were known before (sections 2 and 6). The search for earlier work has gaps.

A5. Old:
> the 2018 proof for two rows that Hunter cites.

New:
> the proofs in the 2018 text for two rows that Hunter cites (P進大好きbot; we saw a shortened copy with the statements).

**`ladder-use/TEXT.md`**

B1. Old:
> - For finite trees with labels and a fixed structure, D. Schmidt's Habilitationsschrift of 1979 is said to give the maximal order types completely [seen in search results only]. So the types for (K₁), (K₂), (K₃) and perhaps (K₄) may be there; we have not opened it.

New:
> - **The maximal order types of (K₁), (K₂), (K₃) and (K₄) are known.** For ordered trees in which a node with i successors has a label in Xᵢ, D. Schmidt (Habilitationsschrift 1979, printed 2020) has the type ϑ(Ωⁿ·o(Xₙ) + … + Ω·o(X₁) + (−1 + o(X₀))), if the ordinal in the brackets is at least Ω³ [source: J. Van der Meeren, thesis, Ghent 2015, Theorem 1.79; her own text not opened]. Our four ordinals are its values. For (C₂) the same formula gives our ordinal as an upper bound, by (C₂′) and the type Γ₀ of the terms over c, h, k [hand].

B2. Old:
> We have not found the two middle rows, or the chain of separations, in the literature.

New:
> We have not found the exact types of the two middle rows, the equivalences for single finite signatures, or the chain of separations in the literature. For trees without labels, Rathjen and Weiermann (1993) have the equivalence with the well-order of ϑ(Ω^ω) over RCA₀; G. Buriola and A. Weiermann (arXiv 2511.11297) separate two forms of the theorem with labels by their ordinals.

B3. Old:
> This is no contradiction.

New:
> This is no contradiction, and it agrees with Schmidt's formula (section 6), where "−1 +" stands before o(X₀).

B4. Old:
> 4. The search in the literature was short (section 6).

New:
> 4. Four of the six maximal order types were known since 1979 (section 6). The search in the literature has gaps: zbMATH and Google Scholar were not searched.

**`cover-order-matrices/NOTE.md`** (lane D's file). Old:
> * Whether the statement is in the literature was not checked.

New:
> * In the literature: not found in this form (`../novelty-search/NOTE.md`). A proof for two rows without ordinals exists by another way (koteitan, yet-another-pss-proof).

## 5. Sources by koteitan

[K1] github.com/koteitan/bms-elem-pattern, `proof/bms/README-en.md`, `lean/Pattern/General.lean`, `lean/Pattern/Main.lean`. The commit "lean: すべての行数の BMS の停止性を R_N で証明する" is of 17 September 2026.
[K2] github.com/koteitan/bms-wo-sigma-1, `README-en.md`.
[K3] the same project as [K1], `por/bms2por/index.html`, v0.1.3, section "Why the order is kept"; that section is in the version of 15 September 2026.
