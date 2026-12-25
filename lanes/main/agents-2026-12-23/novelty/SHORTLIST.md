# Draft: which results could be published, and what each lacks

25 December 2026 · Claude (Opus 5.6), lane E. **A draft for the user. Nothing has been published or sent.** From the notes of logic-unity, and, read only, the registers of logic-lineages (`notes/original-problem-status.json`, 10 December) and of `logic-lineages-papers` (README files). The proofs were not read again for this list. The order inside each table is my judgement.

**True of every line:** the proofs were written by language models; no person outside has read them. "Question" says whether the result answers a question that an author has printed (*literal*), one that the author probably meant (*intended*), or one of our own (*own*). "Priority": *searched* = a search is on file and names its gaps; *open* = I know of no search, or the paper itself says that none was made.

## A. logic-unity

| | Result | Proof | Question | Priority | What is missing |
|---|---|---|---|---|---|
| A1 | Matrices with n+1 rows ≤ Core(R_n⁺), n ≥ 1; with the pure case (N rows, order N) | [Lean] for the bounds; sizes by theories only by citation | *intended*, in part: strength of R_n with and without addition (Carlson, Wilken); one half of what compensation predicts, not compensation itself | searched (`NOTE.md`, section 3; `../novelty-search`). Pure case: idea and termination are koteitan's | An expert's word on the conflict with Wilken's claim for n = 2. Carlson 2001 and Wilken 2020 to be opened. A text: only the pure case has one (`../patterns-text/TEXT.md`); the part with addition is one paragraph there |
| A2 | Ranks of Qi's tapes: the supremum over an explicit family is the order type of the Bashicu matrices; Z₂ with true Σ¹₁ sentences does not prove that all tapes have ranks | sizes [Lean]; Z₂ from outside Lean (Goucher, built by us) and Kreisel's theorem; last steps [hand] | *own*. Near to it: Qi asks for the rank of p_init, which stays open | searched (`NOTE.md`, section 2) | Credit to hzyhhzy for both encodings (`texts.py`). A text for outsiders. The subject moves fast: one of the outside files used here is two days old |
| A3 | "PA proves lim τⁿ(1) = ∞" (Aguilera–Iannella, Conjecture 1) fails as printed | [hand], on Qi's bound | *literal*: yes, as printed; *intended*: probably not (lim sup is likely meant) | the paper is of October 2026; search in `../literature-problems` | It is a question to the authors rather than a paper. Text ready: `../laver-periods/TEXT.md` |
| A4 | Two small cases of Kruskal's theorem equivalent over RCA₀ to well-orders; finite form not provable in ACA₀ with full induction | [Lean] | *own*; the kind of theorem is known (Friedman; Rathjen–Weiermann) | searched (`../novelty-search`): four of six types known; the equivalences for one finite signature not found | A shorter text. `../kruskal-text/TEXT.md` is long and says itself that the unprovability is not new in kind. Schmidt's text to be opened |
| A5 | Finite forms for coverings of tapes, equivalent over RCA₀ to finite forms for descents (`../finite-tapes-exact`, `../finite-codes-exact`) | [Lean] | *own* | open | Reason why an outsider should care; belongs to A4 or stays inside |
| A6 | Upper bounds for patterns of order N | [hand]; the good bound only under a hypothesis that is open for N ≥ 3 | *intended*, in part | open | Not ready |
| A7 | WALLS3: in pure R₃ minimal coverings of finite sets are isomorphic copies, and every hard wall below the supremum of the core is a value | [Lean] | *intended*, in part: the step that koteitan marks "not known for order 3" | searched (`WALLS3-LITERATURE.md`): orders 1 and 2 known with uniqueness (Carlson, Wilken); order 3 not found | Uniqueness of minimal coverings; order n ≥ 4 |

## B. logic-lineages

Grades and answers as the registers give them.

| | Result | Proof | Question | Priority | What is missing |
|---|---|---|---|---|---|
| B1 | Scott complexity of countable abelian p-groups (paper 01) | hand; Lean checks the complete spectrum (register, III-41) | *literal*: Alvir–Csima–MacLean, Questions 5.1, 5.2; Gonzalez–Rossegger–Turetsky, Question 1 | searched (`PRIORITY.md`): **the case table for lengths below ω², a counterexample to 5.1 and the first explicit example are in Calvert–Harizanov–Knight–Miller 2006** | This credit in the paper; the journal version of Alvir–Csima–MacLean must be read |
| B2 | Joint embedding for finite forests is decidable (paper 03) | hand; Lean decision procedure (register, III-34) | *literal*: Gonzalez–Rossegger–Turetsky, Question 2, as a decision problem; an explicit description only for width ≤ 3 | searched (`PRIORITY.md`): **the decidability follows from Carter 2024, Corollary 1.5** (its printed proof has a gap as we read it) | This credit in the paper |
| B3 | Comparison of exponential terms and of the Wilken–Weiermann ordinal assignments (papers 02, 17, 18) | hand; for the current set (papers 16 to 20) all 167 statements checked in Lean by the register of public `main` (29 November) | 02 and 17: near to the conjecture after Definition 2.8, but with changed controls or without the claim that the hard terms occur; so *intended* only in part. The full problem with the standard control and several inputs is open | searched (`PRIORITY-2.md`): decidability of equality (02) is Macintyre 1981; the rest not found | Say plainly which conjecture is not settled |
| B4 | Decidable termination ordering for Gödel's T with Bachmann–Howard height (paper 16) | hand; all 38 statements checked in Lean by the register of public `main` (29 November) | *literal* (register, II-5), as height, not order type | searched (`PRIORITY-2.md`): not found; the known path orderings for T must be cited | An earlier version had a real gap (transitivity). An outside reader before anything else |
| B5 | KT does not prove common knowledge of all its theorems (paper 12) | hand | *literal*: Gorbow's question (register, II-13) | searched (`PRIORITY.md`): not found | Burtoft 2026 and the printed version of Gorbow must be read first. Short. By the register of the papers repository all 6 statements are checked in Lean |
| B6 | The domain of hyperreal differentiation is always proper (paper 11) | hand; [Lean] by the register (`derivativeDomain_proper`) | *literal* (register, III-40) | searched (`PRIORITY.md`): not found | Short; the best first one to send |
| B7 | Transformations of reinforcement-learning frameworks (13); two prediction measures (14) | hand | 13: the source **answers the question itself, differently** (its Theorem 2); 14: the original measure and one variant | searched (`PRIORITY-2.md`): not found; 13 must say plainly how it differs from the source | Interest is narrow |
| B8 | Malitz–Reinhardt amalgamation (III-2); Carlson's circle problems 5.1, 5.5 (III-3); automorphisms of ℰ, Conjecture 2.10 (III-14); Ramsey canonization (III-23); multiplicative Goodstein walks (III-31) | mixed; Lean for III-14 and for the termination in III-31, a part of III-3 | *literal*, by the register; for III-14 only the printed direction | open | No paper in the collection |

## What I would do first

1. **A1**: one question to Carlson or Wilken: does the bound for n = 2 conflict with the claim of 2021, or do we misread it? One page is enough, and everything else on A1 waits for the answer.
2. **A3**: the short question to the two authors.
3. **B6**, then **B5**. The priority searches for B1, B2, B5, B6 are done (`PRIORITY.md`); B1 and B2 first need credits to earlier work.

All three send something out or lead to it, so they need the user's decision.
