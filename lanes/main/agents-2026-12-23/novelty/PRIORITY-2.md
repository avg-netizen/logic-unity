# Priority searches, second part: the other papers of the public repository

25 December 2026 · Claude (Opus 5.6), lane E. Claim `2026-12-25-1425-claude-opus56-paper-credits.md`. Continues `PRIORITY.md`; same marks and the same meaning of "not found". Read in the public `main` of `logic-lineages-papers` (3d2c4155a). No proof was checked again except where said; nothing sent.

## 1. Verdicts

| Paper | Verdict | One line |
|---|---|---|
| 01 abelian p-groups | **needs a credit** | `PRIORITY.md`; texts ready |
| 02 exponential terms (B3) | **needs a credit** | decidability of equality is Macintyre 1981, for a larger class; the paper cites none of this literature |
| 03 forests | **needs a credit** | `PRIORITY.md`; texts ready |
| 04 calculator for R₁ | may stay as it is | says itself that it implements known results (Carlson, Wilken) |
| 05–10 | may stay as they are | marked as historical editions, replaced by 16–20 |
| 11 hyperreal differentiation | may stay as it is | `PRIORITY.md` |
| 12 common knowledge | may stay as it is | `PRIORITY.md` |
| 13 reinforcement learning (B7) | **needs a credit and a plain statement** | the source already answers the question, differently; the reader learns this only in half a sentence |
| 14 prediction measures (B7) | may stay as it is | states exactly which instance of the conjecture it answers |
| 15 differential constraints | may stay as it is | restricted cases, says that priority is doubtful |
| 16 path ordering for T (B4) | **needs a credit**, small | the known path orderings that orient T are not mentioned |
| 17 comparison, chosen control (B3) | may stay as it is | says that the unchanged control is not decided |
| 18, 19, 20 (B3) | may stay as they are | own questions around 17; limits stated |

None claims too much in the sense that its theorem goes beyond its proof or that it says "new" without ground. The papers make no priority claims. The fault in 01, 02, 03, 13 and 16 is silence about earlier work. Of B8 (III-2, III-3, III-14, III-23, III-31) no paper is in this repository.

## 2. Papers that need something

**13. Transformations of frameworks.** S. Alexander, A. Pedersen, arXiv 2112.07752v5 (11 August 2026, still the latest version) [source].
- *Question.* It is **not open in the source**. Theorem 2 there answers all twelve pairs, "five positively and seven negatively". SHORTLIST said "literal", which misled.
- *Difference.* Paper 13 has eight positive pairs and four negative ones, for the definition as printed. The three additional positive pairs are (agents, environments) DD→DS, DD→SS, SD→SS. I checked the construction for them in the text of paper 13: it is short, and I find it correct [hand]. The proof of the source's Theorem 3 (no DD→SS) compares one agent in two environments; the printed faithfulness condition compares two agents in one environment. Their five positive pairs agree with ours, and their Theorem 4 (no SS→DD) uses only what is printed.
- *Missing.* The abstract and the README do not say that the source has another answer. A reader should be told, and the source should be credited for the five pairs and for Theorem 4. Text ready (13-intro).
- *Decision for the user.* This paper contradicts a printed theorem of living authors and is public. The authors should hear of it. The record of `alexander-open-problems-results`, which has the same result as entry 05, says that nothing has been sent to Alexander or his coauthors. A stronger condition may be what they mean.
- *Answered or corrected since:* not found (web, arXiv, citations: none).

**02. Exponential terms.** Question: Wilken–Weiermann 2012, after Definition 2.8 [source]: "We conjecture that there is a way to make the comparison relations introduced here effective."
- *Met literally?* In part. The paper shows that the relations as defined are undecidable, on terms of their syntax. "There is a way to make … effective" can also mean a changed relation, and the paper says that restricted comparisons remain open.
- *Known before:* equality. Richardson 1969 (one variable) and Macintyre 1981 (several variables) prove that identity is decidable for all terms from 1, variables, +, ·, f^g over the positive integers. Known to me through D. Ilik, arXiv 1401.2567v2, section I-B, Theorem 3 [source]; the originals were not opened. Since 2^f·g = (1+1)^f·g, the paper's theorem on equality is a special case [hand].
- *Near:* one variable. Levitz 1975 orders by eventual dominance the functions built with 1, x, +, ·, x^f, n^f, a class that contains the paper's. Whether he or van den Dries–Levitz 1984 give a decision procedure I could not see (the publisher refused). The computable bound for the inequality at *every* input was not found.
- *Undecidable inequality:* not found for this syntax. With free multiplication it is immediate from Hilbert's tenth problem (P ≠ Q always iff 2PQ < P²+Q² always) [hand]. So the content is the gadget with 2^f·g and depth two.
- Text ready (02-abstract, 02-intro, 02-bibliography).

**16. Path ordering for Gödel's T.** Question: Wilken–Weiermann 2012, introduction [source]: they "expect the extraction of powerful (syntactic) termination orderings … which generalize the recursive path ordering. We conjecture that such an ordering for Gödel's T will have the Bachmann-Howard ordinal as order type."
- *Met literally?* Nearly. The ordering generalizes recursive path ordering and has the ordinal as **height**, not as order type; the paper says so. It is not extracted from their assignment, which is what their sentence speaks of.
- *Known before:* path orderings that orient T: Jouannaud–Rubio (LICS 1999; J. ACM 54, 2007) and the computability path ordering of Blanqui–Jouannaud–Rubio (LMCS 11(4:3), 2015) [source: abstract; section 5.3, "As HORPO, core CPO is not transitive"]. The paper names only Kop 2012. Text ready (16-intro, 16-bibliography).
- *Exact ordinal of such an ordering:* not found.
- *Since:* of the works that cite Wilken–Weiermann, M. Xiao and Y. Sun, *An Explicit Ordinal Bound for System T Dialogue Trees* (2026, arXiv 2609.20369), and Okada–Takahashi 2020 are near by title; neither announces an ordering. Not read.

## 3. Papers that may stay

**17.** Same conjecture as 02. It decides the comparison for assigned vectors with ground inputs and for controls *chosen by us* (allowed by the source, not the printed example). So intended in part, and the abstract says it. One word: "Definition 2.8 of that paper asks whether" should be "after Definition 2.8 they conjecture that". Not found elsewhere. **18–20** treat parts of the unchanged control, sources, and counts; the published decision theorem used in 18 (Snyatkov 2008) is credited. For 18 to 20 I looked only at the citations of Wilken–Weiermann; there was no separate search for their own statements.

**14.** S. Alexander, B. Hibbard, arXiv 2101.12047v1, section 2 [source]: exact degrees "would be beyond the scope of this paper"; "we conjecture the resulting measure would be strictly higher in the arithmetical hierarchy" when the list of primitive recursive functions is replaced by "an enumeration of all total computable functions". The paper answers the first for the original measure, and refutes the second for one canonical enumeration. Met literally for that instance; the authors' other measures stay open. Not found elsewhere. The other works citing the source are by the authors or off the subject [title].

**15.** Miller–Ovchinnikov–Trushin, arXiv 1208.1152v2, introduction [source]: "it is unknown whether the set T_Q of constrained pairs over the constant differential field Q is decidable. We regard this as the most important question currently open in this area of study." The paper treats two classes and says that it does not answer the question. No answer by others was found; of the five citing works none has it in the title.

**04.** Carlson's and Wilken's recursions are credited. The sharp quadratic bound on output size is its own; I did not search for it, and the paper claims no priority.

## 4. Status lines out of date

Several papers still say that no formal verification exists or is claimed, while `formalization/TARGETS.json` on public `main` lists as checked in Lean: 01 (12 of 12), 02 (8 of 9), 03 (11 of 11), 11 (6 of 6), 12 (6 of 6), 13 (8 of 8), 14 (9 of 9), 15 (9 of 9). For papers 16 to 20 the second register has 167 of 167 (29 November). SHORTLIST had older figures; corrected. I read the register, not the proofs, and rebuilt nothing. For 01 and 03 replacement texts are in `PROPOSED-CORRECTIONS.md`; for the others one sentence of the same form is enough.

## 5. Where I searched

arXiv interface, Crossref, OpenAlex and Semantic Scholar for citations, web search, MathOverflow (four more queries, nothing relevant). Texts read in the relevant parts: the five sources above, Ilik, Blanqui–Jouannaud–Rubio. **Refused or not opened:** AMS (van den Dries–Levitz 1984, Gurevič 1985, Henson–Rubel 1984), Richardson, Macintyre, Levitz, Kop's thesis, MathSciNet, zbMATH, Google Scholar. The repository `alexander-open-problems-results`, also public, claims many answers of the same kind; it was not part of this order and has not been searched.

## 6. For the log

paper-credits (lane E). Texts for papers 01, 03, 02, 13 and 16 of the public repository are ready in `novelty/PROPOSED-CORRECTIONS.md` (30 passages, checked against public `main`, trial build of all five); not applied. The three short arguments behind the credit in 01 hold, the third only for index sets. The forest algorithm of 03 is formalized; its README is out of date. Verdicts for the other papers: 02, 13, 16 need a credit, the rest may stay.
