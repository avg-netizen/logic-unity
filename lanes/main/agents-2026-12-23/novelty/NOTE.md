# novelty: are two of our results already known?

25 December 2026 · Claude (Opus 5.6), subagent, lane E. Claim `2026-12-25-1352-claude-opus56-novelty.md`. A search in the literature; no proofs, no Lean, nothing sent or posted.

"Not found" means: not found in the places of section 4. It is not a claim that something is new.

**Result 1** (`../zfc-lower`, `../zfc-lower-lean`, `../zfc-matrix-bridge`): lower bounds for the ranks of Qi's tapes by the Bashicu matrices; so Z₂ does not prove that every tape has a rank.
**Result 2** (`../additive-rows`, `../additive-general`, `../additive-lean`): for n ≥ 1 the standard matrices with n+1 rows have order type at most that of the core of the patterns of order n with addition, Core(R_n⁺).

## 1. What is missing or uncertain

1. **Not opened:** Carlson 2001 itself (publisher refuses; used here only through other texts and through `../additive-rows`), Wilken's *A Glimpse of Σ₃-elementarity* (2020; abstract only), Wilken's dissertation (Münster 2004), Wilken 2006, 2007a, 2007b and Carlson–Wilken 2012 (*Normal forms*) (titles and later summaries). If something on order 2 with addition stands anywhere in print, the chapter of 2020 is the likeliest place. *Added 25 December, afternoon:* all of these but the dissertation have now been opened in the project library (`WALLS3-LITERATURE-2.md`). The chapter of 2020 was read in full: on order 2 with addition it has only the claim known from 2021, and the announcement that the core is an initial segment; no lower bound by matrices.
2. **Refused or not searched:** the Fandom Googology wiki and apeirology.com (known to refuse), MathOverflow pages (read through the public interface instead), zbMATH, MathSciNet, Google Scholar, Discord, Zhihu, Bilibili. Much of the googology discussion is in the last three.
3. The outside texts were read as text. No outside Lean was built for this note. hzyhhzy's collection is large; the files on tapes and matrices were found by word search, not by reading everything.
4. The manuscript that comes nearest to our second encoding calls itself a "new proof draft"; I did not check it.
5. The citation lists are OpenAlex's and are not complete.

## 2. Result 1

| Part | Verdict | Where, or how |
|---|---|---|
| First encoding W(P); one step [1] of a matrix = deletions and one M | **known** | hzyhhzy, `iblp/proofs/output/iblp-laver-bms-20261013/balanced-ribbon-bridge.md` (13 Oct 2026) [H]. Credited in `zfc-lower` |
| On W(P) Qi's rank is 0, so it says nothing on ranks | **known** | same file, section "Do not confuse the BLP rank in the paper with the BLP rank mentioned here" |
| Second encoding W′(P): successor rows and limit rows added, so that E(m) gives a step of the matrix with an index that depends on m | **the idea is known in a related calculus; the encoding itself not found** | see 2.1. **New credit needed** |
| Matrices in parent form are BM4 (`form_expand`, `standard_iff`) | **known** | [H], `NumericExpansionFidelity.encode_expand`; ours is an own proof |
| Lemmas A–C (prefix, cover, σ) | **tools known** | covers, σ and the copying lemmas for step [1] are [H]; the use for ranks and for all indices 2^m−1 not found |
| Each `rankWitness K` has a rank; the supremum of the ranks is the order type of all standard matrices | **not found** | nearest: 2.2 |
| Theorem 1: Z₂ with all true Σ¹₁ sentences does not prove "every tape has a rank" | **not found**; **follows easily** from the row before with Goucher's theorem and Kreisel's | Qi, September 2026: "the relevant identification and independence statements have not been proved" [Q2] |
| Theorem 2: Z₂ with all true Π⁰₁ sentences does not prove f total | **not found; follows with moderate work from two texts of hzyhhzy** | W(P) with his control of a Z₂-proof by a matrix (`first-row-unprovability/proof.md`, section 3, `Z2Controlled.lean`). Our proof is this combination |
| Weak form of Theorem 1: Z₂ alone does not prove "every tape has a rank" | **not found; the same remark** | a rank for all tapes gives f total, so Theorem 2 is enough, and only the first encoding is used |

So what remains as our own part, as far as this search goes: the exact size of the ranks, the step from Π⁰₁ to Σ¹₁ sentences, the encoding W′ inside Qi's own rules, and the proof in Lean.

### 2.1 The nearest text to W′

[H] `iblp/proofs/scratch/iblp030-8h-20261015/lift-participating-bms-spare.en.md` (15 October 2026), with `lift-E-window-ribbon.en.md` and `lift-natural-relative-bms-oracle.en.md`. On the same ribbon of bands each column gets a successor row (0,1,2,b):2 and a "spare" limit row (0,1,2,b,e):3. One E(m) then leads to the matrix M[2^m], and an all-zero last column gives a 2^m-fold iteration. This is the idea of W′, ten weeks before ours: rows of type E on the ribbon let the index depend on the current parameter.

| | hzyhhzy, 15 Oct | ours, 25 Dec |
|---|---|---|
| limit row of a column | (0,1,2,b,e)/3, points to its **own** band; in every full band | (0,1,2,D_c,D_j+1,D_j+2)/3, points to the band of its **parent**; only used when the last column has one row |
| step of a higher last column | E(m), then 2^m rounds, then a selection of bands and new caps: M[2^m] | one M: P[1] |
| rules | an auxiliary calculus with "ghost" rows and chosen deletions. "No literal equality with the fixed weak-raw-BLS interpreter is asserted"; "not yet an original IBLP030 result" | Qi's own rules, no choice (`sim` [Lean]) |
| hypothesis and aim | embeddings (I3), lower bounds for Laver tables | none; ranks |
| statement on Qi's rank, on f, on Z₂ | none | the results |

`lift-E-window-ribbon.en.md`, section 6, says itself what was missing there: "It is NOT automatically a relative BMS-indexed FGH."

We found these files only in this search; W′ was made without them.

### 2.2 Other near results

- **Other systems, not Qi's ordinary tapes.** iBLP below 01 has the order type of the matrices ([H], `iblp-01-equality-20260923/`); |Z₂| = R(01) and |Z₃| = R(030) for iBLP in Lean ([Z], `lean/ZThree/Equality.lean`, `AllLevels.lean`; not built by us). BLMS below its second mark: |Z₂|, a paper of 17 December ([L], `BLMS-v04-Z2-Z3.pdf`). iBLP copies without end where Qi's rule copies once; no text was found that carries these sizes over to Qi's ranks.
- **Ranks of ordinary tapes.** Qi, arXiv 2501.06733v5, end of section 4: r(p_{ε₀}) = ε₀ and r(p_BO) = ψ(Ω_ω), "calculated", to appear elsewhere. In [Q2] he reports an analysis up to the matrix (0,0,0)(1,1,1)(2,2,0), without proof. A table of the Chinese wiki (*BLP分析Part1*, edited 25 December 2026) goes to about ψ(φ(ω, Ω+1)), without proof. All are below the size of three rows; the supremum over our tapes is the size of all rows.
- **Expected.** The strength was expected in the community: [H] README: "We conjecture that completion can make BLP grow far faster than BMS"; the acknowledgement of `first-row-unprovability` names "the googology community's recognition of BMS copying inside those patterns".
- **Laver tables themselves.** That the first-row periods are unbounded is not provable in Z₂, nor in Zermelo set theory, also with all true Π⁰₁ sentences ([H], Lean). This is about tables and says nothing on tapes; for ranks and f the bound stands at Z₂.

## 3. Result 2

| Part | Verdict | Where, or how |
|---|---|---|
| n = 1, the size: two-row matrices ≤ Core(R₁⁺) | **known** (equality) | Core(R₁⁺) = 1^∞ = \|Π¹₁-CA₀\|: Carlson 2001, Wilken 2007 [as quoted in Wilken 2021, and in García Cornejo's thesis, page with "O_ω = Core(R₁)"]; two rows = ψ₀(Ω_ω): stated as known in MathOverflow 518288 |
| n = 1, a translation of matrices to patterns with addition | **known as a program** | koteitan, `por/bms2apor` in [K] (Sept 2026): two rows, by way of Buchholz's terms. "Not a proof"; tested on 44,653 matrices; "3 rows and more: not supported yet" |
| **n = 2: three-row matrices ≤ Core(R₂⁺)** | **not found** | what is printed is an expectation (3.1) |
| **all n** | **not found** | |
| The map (y ⊲₁ y′ iff y′ = δ+v with s <₁ v; row 2 from the growth of the last term; rows ≥ 3 between last terms) | **not found** | for n = 1 [K] goes another way |
| Method: columns as points, bad root by reflection, termination | **known** | Hunter 2023; [K] for pure patterns, N rows with ≤₁, …, ≤_N (see `../novelty-search`) |
| Does it follow easily from the pure case? | **no** | the pure theorem gives n rows for order n. The step from n+1 rows in pure order n+1 to order n with addition is one half of Carlson's compensation conjecture; no proof for n ≥ 2 was found |

### 3.1 What the authors say about order 2 with addition

- Carlson 2009 treats R₂ with addition: unique isominimal copies, a computable order of the core, independence of the basis. No size is given; read in the author's version, introduction, and searched for "conjecture". His arXiv 1104.1686 (categoricity) and 1603.02100, 1603.02107 (pure R₂) give no size either.
- Wilken 2018 (arXiv 1608.08421, last section): "ongoing work is to verify our claim that the core of R₂⁺ matches the proof-theoretic strength of a limit of KPI-models". Wilken 2021 (arXiv 1710.01870, introduction): notations from the first ω weakly inaccessible cardinals cover Core(R₂⁺), "we claim"; "the analysis of R₂⁺ is a topic of future work"; and Carlson's conjecture that compensation "holds generally for all orders". Slides of 2015: conjecture only. His later papers (2024 to 2026: arXiv 2410.15953, 2511.04526, 2609.24214) are on fundamental sequences and Goodstein's theorem and do not come back to it.
- The claim of 2018 and 2021 is an **upper** bound of a size far below |Π¹₂-CA₀|, by reading. Our theorem with the outside theorem "three rows = |Π¹₂-CA₀|" is against it (`../additive-rows`, section 1). Nobody was found who has noticed this conflict. So before anything goes out, this is the point to put to an expert; it also means that the result cannot be a restatement of a known one, if the readings hold.
- A search result (page not opened) says of patterns with addition of order 2 that no characterization is currently known.
- D. Taranovsky, MathOverflow 518538 (8 December 2026), asks about chains of L_α ≺_Σₙ L_β, and says that he does not know whether ordinal addition matters for decidability there. No size with addition.

### 3.2 Theses and students

García Cornejo (Munich 2011/12, with Buchholz) and his arXiv papers: only <₁ (read: introduction, plan, word search for order 2). S. Alexander (Ohio State, with Carlson): arithmetic of order 1. J. Van der Meeren (Ghent 2015, with Weiermann): cites Carlson; not read for this question. Freund 2021: order 1, relativized to dilators. Weiermann with Wilken: order 1 and notation systems. A thesis of a student of Carlson on order 2 was not found.

## 4. Where searched

- Texts called "opened" were read in the introduction and at the places cited, and searched by word (addition, conjecture, order 2, strength); not read in full.
- **arXiv** (interface): "patterns of resemblance", "bashicu", "elementary patterns", "Laver tables", "basic Laver pattern", "elementarity" with "ordinal notation", "Π¹₂-comprehension", "ptykes", "googology", papers of Wilken, Carlson, Freund. Opened: Qi v5; Wilken 2017, 2018, 2021, 2024, 2025, 2026; Carlson 2011, 2016 (I, II); Freund 2021. Also Carlson 2009 (author's page), Wilken's slides of 2015 (NUS), García Cornejo's thesis (LMU).
- **Citations** (OpenAlex): all works listed there as citing Carlson 2001 (36 of 37 listed), Carlson 2009 (13), Carlson–Wilken 2012 (7 and 10), Wilken 2006, 2007, 2018, 2020, 2021, Carlson 2016 on trees, Hunter 2023 (1). Titles read; none is on Core(R₂⁺).
- **MathOverflow** (interface): 518288 with all answers and comments, 518538, and word searches.
- **Wikis:** wiki.googology.top (BLP, BLP分析, BLP分析Part1, iBLP, BMS, PoR), Miraheze (Patterns of resemblance, with the linked table: only order 1 and small values).
- **GitHub**, by the public interface and by reading: 21 repositories, the main ones below.
- **Web search**, general terms only, English and Chinese.

[H] hzyhhzy/laver-table-results `e293216` · [Z] zball-bz/IBLP-PTO-Lean `22a16f5` · [K] koteitan/bms-elem-pattern `201f695` · [L] luozixin2/basic-laver-matrix-system `4343821` · [Q2] QiRenrui/basic-laver-pattern `98868a6`, `laver-tables-background.md`. Copies: `~/.cache/logic-unity-scratch/novelty/`. Nothing copied from them into this repository but the short quotations above.

## 5. Changes to pages and notes

`texts.py` (check: no argument; `--show`; `--apply`, main thread only): the credit for W′ in `zfc-lower/NOTE.md` and OPEN-TARGETS; one sentence on the search in ROADMAP and ROADMAP-DETAILS; in `outside-z2/NOTE.md` the row on Z₃, for which there is now an outside Lean project.

`SHORTLIST.md`: draft list for publication.
