# Priority searches, third part: `alexander-open-problems-results`

25 December 2026 · Claude (Opus 5.6), lane E. Claim `2026-12-25-1431-claude-opus56-walls3-novelty.md`. Same three questions, marks and meaning of "not found" as in `PRIORITY.md`. Read in the public `main` (5e52f4771, 27 October 2026). Nothing sent, nothing changed there. No proof was checked again except where said.

## 1. Verdicts, strongest claims first

| Entry | Verdict | One line |
|---|---|---|
| 17 Question 3-1-3 | **needs a credit** | met literally; Carlson, whose method and patterns it uses, is not cited |
| 18 Open Problem 3.2.1 | **needs a credit** | met literally; two later printed theorems of Alexander and Reinhardt's case of a loop are missing |
| 14 Question 3-1-1 | may stay, status line old | met literally; "not machine-checked" is out of date |
| 15 Question 3-1-2 | may stay, status line old | met literally; "proposed", "not machine-checked" are out of date |
| 19 explicit witness for Theorem 79(1) | **needs a credit** | recursive orders of this kind are classical (Kleene 1955, Harrison 1968) |
| 16 Lemma 2.5.5 false | may stay | contradicts the source; the counterexample is right [hand] |
| 01, with 13: Proposition 20, Question 26 | may stay | contradicts the source for r ≤ 0, rightly [hand]; Question 26 only under a stated convention |
| 05 transformations of frameworks | may stay | contradicts printed Theorems 3 and 2, for the definition as printed; says so |
| 03 temporal knower | **needs a credit**, small | met literally for n ≥ 3 days; says "new" without a priority check |
| 02 Questions 23–25 | may stay | negative for one chosen universal machine; says so |
| 07 minimal bundle | may stay | met literally for the one example the source names |
| 04 formulas of 2006 | may stay | met literally for Definition 2 |
| 06, with 10 and 11: species | may stay | meets the letter of an informal question |
| 12 pseudo-visibility | may stay | restricted models; says so |
| 08 internodons | may stay | partial; says so |
| 09 further results | may stay | exploratory cards, no claim of openness |

None claims too much. The README makes "no claim to established priority". No answer by others, before or since, was found for any entry, apart from the classical orders behind 19. Texts: `PROPOSED-CORRECTIONS-ALEXANDER.md`, 11 passages.

## 2. Where our answer and the source differ

| Entry | Source says | We say | Difference in the definition? |
|---|---|---|---|
| 05 (= paper 13) | Theorem 3: no transformation from the deterministic to the stochastic framework; Theorem 2: classification | there is one; the classification fails | **Yes.** Printed Definition 2 compares two agents in one environment; their proof uses one agent in two environments. A stronger definition may be what they mean |
| 16 | dissertation, Lemma 2.5.5: truth is preserved | false | **No.** A mistake in the printed lemma: K_jK_iτ stays true while K_iτ becomes false, and condition 3 was called immediate. It leaves a gap in the proof of Theorem 2.5.11 (answer to (3-1-2)′). The theorem is not refuted; the stronger answers to 3-1-2 and 3-1-3 are in Lean |
| 01 | *Intelligence via ultrafilters*, Proposition 20, for every real r | true for r > 0, false for r ≤ 0 | **No.** A case overlooked: a reward given before the first action can already reach r+1 |
| 18 | *Self-referential theories*, Theorem 79: some ill-founded orders carry such families | no infinite chain of successors | **No conflict.** Open Problem 3.2.1 numbers the machines 0, 1, 2, … by a computable list; the paths in Theorem 79 need not be computable. Section 8.2 of the entry says so |

I found no other place. 05, 16 and 01 state the difference plainly, so they need no text. **For the user:** these are printed statements of living authors (Alexander; 05 with Pedersen), publicly contradicted, and the repository's own record says "Nothing has been sent to Samuel Allen Alexander or his coauthors."

## 3. Entries that need something

**17.** Question: dissertation, Definition 1.1.1, "remain open" [source].
- *Met literally?* Yes: every r.e. well-founded relation, all modal formulas. In Lean as `thesis313`. The entry's own comparison says that not every assertion of the paper is covered.
- *Known before, or since:* not found. The dissertation has three citing works in OpenAlex, all by Alexander.
- *Missing:* the reference list has the dissertation and three papers of Wilken. Ordinal stratification of knowledge is Carlson 2000, taken to several machines by Alexander (dissertation, chapter 2); patterns and their order 2 are Carlson 2001 and 2009 [source].

**18.** Question: dissertation, p. 89 [source].
- *Met literally?* Yes: the ordinal hypothesis is dropped, the semantics is the source's. The non-descent theorem used (Pakhomov–Walsh 2021, Theorem 3.4 in arXiv 1805.02095v2) is credited and reads as quoted [source].
- *Known before:* not found without an ordinal predicate. With one, Alexander printed more than the dissertation: *Measuring the intelligence…* (arXiv 1912.09571), Theorem 1 and Corollary 2, "There is no infinite sequence of agents of M each one of which totally endorses the next"; *AGI and the Knight–Darwin Law* (arXiv 2005.08801), Theorem 9 [source]. Both keep the assumption on ordinals, so the problem stays open there.
- *Missing:* these two papers, and Reinhardt 1985 for Corollary S3 in the case of a loop (so credited by Alexander 2019, after Definition 12; Reinhardt not opened).

**19.** Own question; the source proves existence only.
- *Known before:* recursive ill-founded orders without a hyperarithmetic descending sequence: Kleene 1955, Harrison 1968, as credited in arXiv 1601.07924, Proposition 3.2 [source]; the originals were not opened. Arithmetic truth is hyperarithmetic, so by the entry's own Soundness criterion each such order is a witness [hand]. What is left as its own: that criterion, and one order written out completely.
- *Since:* not found.

**03.** Question: Aldini–Alexander–Graziani 2023, concluding conjecture [source].
- *Met literally?* Yes for n ≥ 3 days, in the source's semantics.
- *Near:* Alexander–Pedersen, TARK 2023 (arXiv 2307.05053) [source]: the knower axiom without time. Not an answer. Text: "What is new here is" becomes "This note adds to it"; the neighbour is named.

**14, 15.** Same place in the source as 17; both met literally. 15 credits Carlson. 14 says "What is new is their combination", with the limits of its search stated; that may stay. Lean has both answers since 13 October. The README table repeats the old status in the rows 14 and 15.

## 4. Entries that may stay, in short

- **16, 01, 05:** section 2. In 01, Question 26 speaks of "bounded rewards"; the entry reads this as totals between 0 and 1 (Legg–Hutter), treats the signed case apart, and says both.
- **02:** the source itself explains why finite averaging fails (after Proposition 13); the entry's quantifier ("an explicit universal machine") is stated.
- **07:** the source asks generally whether the building blocks are minimal, and names Lemma 19 as example. Only the example is answered, and the entry says so. The proof of its Theorem 1 agrees with Definitions 12 and 14 [hand, quick].
- **04:** the source looks for "a precise classification of functions which have formulas as in Definition 2". The method is standard, and no originality is claimed. The source has no citing works.
- **06, 10, 11:** the source wants "qualitatively different sets of constraints", preferably without a common ancestor. Several founders generalize one founder; whether that is qualitatively different is for the reader to judge. The adapted proof (Theorem 9(4)) is credited.
- **12:** the source calls its conjecture informal and knows no formal version.
- **08, 09:** no more is claimed than is shown.

## 5. Where I searched

OpenAlex for the works citing each source; Crossref; the arXiv interface; four web searches in general terms (knowing machines, temporal knower, classes of formulas, recursive trees without simple paths). The sources were read in the parts concerned. Of the ten works citing *Intelligence via ultrafilters* I saw only the titles. **Not opened:** Kleene 1955, Harrison 1968, Reinhardt 1985. Not searched: MathSciNet, zbMATH, Google Scholar.

The 11 passages occur exactly once each in the public version; applied to a copy, entry 19 builds. The PDFs of the Markdown entries were not built.

## 6. For the log

walls3-novelty (lane E). (1) WALLS3: known with uniqueness for orders 1 and 2 (Carlson 2001, 2009; Wilken 2018); not found in print for order 3 or for all n. It answers no printed question completely; it gives a part of the step that koteitan marks "not known for order 3". Carlson's gap (2009, section 16) is about changed relations. Exact wording: "below the supremum of the core". (2) `alexander-open-problems-results`: no entry claims too much; 17, 18, 19 and 03 need a credit, 14 and 15 a new status line; 11 passages ready in `novelty/PROPOSED-CORRECTIONS-ALEXANDER.md`, not applied. Our answers contradict the source in 05 (definition), 16 and 01 (mistakes in the source).
