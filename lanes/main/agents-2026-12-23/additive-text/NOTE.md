# additive-text: the joints around "n+1 rows ≤ core of R_n with addition" (lane E, 25 December 2026)

The Lean theorem itself (`PatMat.Add.type_std_le_core`) was not looked at again. Looked at were the places where it is joined to printed words. The text for outside is `TEXT.md`; it has been sent to nobody.

## Result

**No joint gives way.** The chain stands: |Π¹₂-CA₀| ≤ type of the standard three-row matrices ≤ Core(R₂⁺).

One joint was weaker than our notes say, and is now closed in Lean. Our core takes minimal copies only among finite sets *closed under summands*. Carlson's introduction (p. 2) and Wilken's definition (2021, p. 6) take them among *all* finite sets. That both give the same core is one sentence of Carlson's without proof ("the core remains unchanged in all the cases we are interested in", p. 7). The new module `RoadPatMatAddChain` makes the bound independent of this choice (section 1).

What is left outside Lean, in the order of my doubt:

1. The proof of the outside theorem on matrices and Π¹₂-CA₀ (hzyhhzy) has been read by nobody here. We built it and read its definitions.
2. That the notations from the first ω weakly inaccessible cardinals have the strength of "a limit of models of KPi" is taken from Wilken's own words. "The notation system" is not defined in his paper.
3. That the matrices there are ours: compared by reading, and by program up to 7 columns (`../conflict-links`).
4. Wilken's text of 2020, which he cites for the claim, could not be opened. **Settled 25 December, afternoon** (`../novelty/WALLS3-LITERATURE-2.md`, section 4): read in full. It has the same sentence, "We claim that …" (p. 421), without proof, and calls the analysis future work. The conflict stands as before.

`../conflict-links/NOTE.md` (lane D) had judged three links before, with the same result. I found it after I had read the definitions, not before. New here are the Lean module, section 2 on the supremum, and a second, shorter proof in section 4.

## 1. Joint (a): relations and core

| Point | Printed | In Lean | Judgement |
|---|---|---|---|
| Relations | α ≤ₙ β iff (α, 0, +, ≤, ≤₁, ≤₂) is a Σₙ-elementary substructure of (β, …), n = 1, 2 [Carlson 2009, p. 1–2; Wilken 2021, p. 6, for R₂⁺ in the same form] | `presents (· ≤ 2) true` | same [reading, lanes D and E] |
| Addition | "the graph of ordinal addition rather than the function" | atom `add i j l`: v i + v j = v l, all three below the bound | same |
| Zero | a constant | no atom; but x = 0 iff x + x = x, and 0 can be a parameter as soon as α > 0 | same formulas, up to a parameter |
| α = 0 | the segment is empty and has no 0; not discussed | 0 ≤₁ β fails for β > 0 | without effect: a chain may drop its first point |
| Which ordinals | all | `Ordinal.{0}` | whether α ≤ₖ β holds depends only on the segment β; the points used are countable or can be taken so |
| Closed | a decomposable α ∈ P is a sum of two smaller members of P [p. 2] | `AddClosed` | same |
| Isominimal | no other copy pointwise below; among closed sets [Def. 2.6], among all sets [introduction; Wilken] | `SignedMinimal`: among closed sets | **differs from the second reading**; see below |
| Least or minimal | Wilken: Q ≤ every copy; Carlson: no other copy below | minimal | the same if a least copy exists (stated by Carlson for closed sets); see below |

**The new theorem** [Lean, `lean/LogicUnity/CrossRepo/RoadPatMatAddChain.lean`; axioms propext, Classical.choice, Quot.sound; no hypotheses beyond those shown].

A *chain* of order n is g₀ < … < g_L with gᵢ ≤ₖ gⱼ for all i < j and 1 ≤ k ≤ n.

* `rz_of_chain`: the points of a chain before the last realize **every** matrix with n+1 rows and L columns. (They are indecomposable, so each is its own last term, and then all rows hold.)
* `addVal_le_chain`: so the value of each such matrix is at most g_{L−1}.
* `type_std_le_of_chains`: let C be any set of ordinals that contains a chain of each finite length, and let all members of C be below Λ. Then the standard matrices with n+1 rows have order type at most Λ (n ≥ 1).
* `type_std_le_of_copies`: it is enough that C contains, for each finite set closed under summands, an increasing image that keeps the relations ≤₁, …, ≤ₙ. Sums need not be kept, and new relations may arise.
* `type_std_le_of_core_below`: C may be `sourceCore` (closed sets) or `openCore` (all finite sets).

So the bound holds for closed or arbitrary sets, minimal or least copies, isomorphic copies or coverings, as long as each finite closed type has a copy in the core at all. This also makes the argument easy to explain: the core contains arbitrarily long chains of ≤ₙ, and a chain is already large enough for all matrices.

*Limit.* For `openCore` the bound is on Λ, that is, on the supremum, not on the order type of the set. For Wilken's sentence the supremum is what counts (section 2).

**The variant of the relations.** From Definition 5.4 on, Carlson 2009 uses other relations, given by finite sets.

* n = 2: the cores of the two versions are isomorphic [source: Carlson, *Categoricity for Patterns of Order 2*, arXiv 1104.1686, Corollaries 0.8 and 0.9; opened]. In the paper of 2009 this is only announced ("will be established elsewhere"). Lane B's proof by hand (`../additive-rows`, section 3) uses only facts that hold for both.
* n ≥ 3: Carlson says that with the elementary definition the core "will not generally be an initial segment of the ordinals", and he prefers the variant [2009, section 16]. **Our theorem for n ≥ 3 is about the elementary relations only.** Wilken defines R_n for all n in this way, without addition [slides 2015]. We have nothing on the variant.

## 2. Joint (b): order type and supremum

Verified, in both directions that could matter.

* If a set C lies in a segment Λ, then type(C) ≤ Λ, with or without gaps. "The segment … covers (the domain of) Core(R₂⁺)" means C ⊆ Λ. So `type_std_le_core` already gives type(three rows) ≤ Λ. Initial segments are not needed.
* `type_std_le_of_core_below` now says this directly: from "every member of the core is below Λ" follows "type(three rows) ≤ Λ", for both cores.
* For the order type itself, Carlson's variant for n = 2 has an initial segment as core (Theorem 14.14), so there type and supremum agree. For the elementary version the type is the same by Corollary 0.9.
* What does not follow: a bound for the order type of `openCore`. We do not use one.

## 3. Joint (c): the size of the three-row matrices

**The theorem quoted.** `BMSBounds.pto_eq_rowLimit : pto n = rowLimit (n+1)`; for n = 2 also `pi12_eq_three_rows : pto 2 = rowLimit 3`.

* *By whom:* hzyhhzy, github.com/hzyhhzy/proof-theoretic-ordinal-results, commit `dc3aa06557e77eb90bf8f961693a00182fc169a3`, 12 December 2026, on top of A. P. Goucher's project z2_eq_bm4 (commit `fd800ecc`), whose own theorem is |Z₂| = all matrices.
* *Built by us:* yes, on 24/25 December, in a sandbox, by direct calls of Lean and not by the authors' build command; axioms propext, Classical.choice, Quot.sound; the kernel replay passed (`../outside-z2/NOTE.md`).
* *Read by us:* the definitions, by lane A, lane D and now by me in the clone (`Fragment.lean`, `RowLimit.lean`, `Forest.lean`). **Not the proof.**

**What it says.** `theory 2` is Π¹₂-CA₀: basic axioms, one induction axiom for sets, comprehension with parameters for prenex formulas with at most two blocks of set quantifiers, the first universal. `pto 2` is the supremum of the types of the arithmetically given orders of ℕ for which this theory proves the minimum principle; that they are decidable and linear must only be true.

**Only one direction is needed, and it is the easy one.** The usual ordinal q takes fewer orders into account, so q ≤ `pto 2`; the author says so too (`PROOF.md`: "We have qₙ ≤ pₙ since these are arithmetic presentations"). So q ≤ `rowLimit 3` without Kreisel's theorem. Kreisel's theorem is needed only for "=". Our table "Sizes, by citation" in ROADMAP-DETAILS and section 5 of `patterns-text/TEXT.md` ask for more than the bound needs.

**That `rowLimit 3` is our `type (StdLt 3)`:** [Lean] up to Hunter's set (`type_hun`), then two readings (`../std-hunter`, `../conflict-links`) and a program for 8,736 expansions.

**A check from another side.** For n = 1 the same theorem and ours give |Π¹₁-CA₀| ≤ Core(R₁⁺). By Wilken's theorem of 2007 the two are equal [source: slides 2015]. So the method does not prove too much where the answer is known.

## 4. Joint (d): the two comparisons marked [reading]

They said: (i) Σ¹₂-comprehension without parameters on top of Π¹₁-CA₀ is part of Π¹₂-CA₀; (ii) a stable model covers what notations from ω weakly inaccessible cardinals need. Lane D made a proof from them, by Arai's theorem. Here is a second one that uses neither Arai nor stability.

**Claim** [hand, on two theorems from Simpson's book as quoted in the source below]. Let B be ACA₀ with bar induction and "every set lies in a coded β-model of Δ¹₂-CA + BI". Then |B| < |Π¹₂-CA₀|.

*Quoted.* For k = 1, 2, Π¹ₖ-CA₀ is equivalent to strong Σ¹ₖ-DC₀; and strong Σ¹ₖ-DC₀ is equivalent to "for all X there is a coded βₖ-model M with X ∈ M" [source: arXiv 2209.04082, section 1.1, p. 3–4, there with reference to Simpson; opened. Simpson's book: not opened].

*Proof.* Work in Π¹₂-CA₀. Let M be a coded β₂-model.

1. *M satisfies Δ¹₂-CA and BI.* Let S ⊆ ℕ be Δ¹₂ with a parameter X ∈ M. "There are Z and witnesses Yₙ that show for each n, by the Σ¹₂ form of S or of its complement, on which side n lies, and Z = S" is Σ¹₂ in X and true. So it is true in M, and S ∈ M. The witnesses exist by Σ¹₂-choice, which strong Σ¹₂-DC₀ gives. Each order that is a well-order in M is one, and the truth definition of M is a set, so bar induction holds in M for all formulas.
2. *M satisfies B.* Let X ∈ M. "X lies in a coded β-model of Δ¹₂-CA + BI" is Σ¹₂ in X, since being a β-model is Π¹₁ and satisfaction in a coded model is Δ¹₁. It is true, by 1 for a β₂-model that contains X. So it is true in M.
3. So there is a coded β-model M of B. If B proves that an arithmetically given order is a well-order, M satisfies this, and M is right about it. This argument is uniform in the proofs of B. So Π¹₂-CA₀ proves that the ordered sum of all these orders is a well-order. Its type is at least |B|, and one point more can be added. ∎

**From B to the claim in print.** Δ¹₂-CA + BI has the strength of KPi [source: Wilken 2021, p. 6; Stanford Encyclopedia, Proof Theory, appendix D: "(Δ¹₂-CA)+BI proves the same L₂-formulae as KPi"]. So B is "a limit of models of KPi" in the language of second order arithmetic [reading]. Wilken names this strength himself for the core of R₂⁺ (2018: "the proof-theoretic strength of a limit of KPI-models"), and three years later the notations from the first ω weakly inaccessible cardinals. That these two descriptions mean the same ordinal is **the one reading that is left** in this joint.

The reading has room for error. By the same argument Π¹₂-CA₀ proves that there is a β-model of "every set lies in a β-model of B", and so on. A slightly longer notation system would not change the result. The Encyclopedia says that the strength of Π¹₂-CA "dwarfs" that of Δ¹₂-CA + BI [source; there with full induction].

## 5. What may be said

* May be said: with the outside theorem, Core(R₂⁺) has order type at least |Π¹₂-CA₀|; we do not see how this fits the sentence of 2021, and ask.
* Not to be said: that an argument of Wilken's is wrong. No argument is printed in the texts opened. The conjecture on his slides of 2015 ("Core(R₂⁺) reaches beyond |KPI|") agrees with ours.
* ~~Not known: any upper bound for Core(R₂⁺) by a theory.~~ Out of date since the afternoon of 25 December: Core(R₂⁺) ≤ |Π¹₂-CA₀| [hand, read twice], see section 6.

## Not done

No proof of others was read. Carlson 2009 and 2011 were read in the authors' files, at the places named, not as a whole. Nobody outside has seen this.

## 6. The upper bound for n = 2 in the text (claim `additive-text-2`, 25 December, afternoon)

**What changed in `TEXT.md`.** It now has two theorems: the bound from below for all n [Lean], and Core(R₂⁺) ≤ |Π¹₂-CA₀| [hand, read twice by the same model], with the proof in words (new section 5). Sources: `../chains-two/NOTE.md`, section 2 (lane B), with the repairs of `../read-chains-two/NOTE.md` (lane D), `../compensation/NOTE.md`, sections 2 and 3 (lane A), and `../carlson-variant/NOTE.md` (lane C). The question (section 7) now goes to Wilken and to Carlson, with both bounds on the table. It says that no argument for the sentence of 2021 was found, and does not speak of an error. Nothing has been sent.

**Three things I noticed while writing.**

1. *Two notions under one word.* In `../chains-two`, "realized" is used with and without a point p between N and the copy. Lemma 1 needs the point; certificates, (T1) and the certificate of xᵢ can only give copies without it (C(Q/N) puts Y directly above N). The proof is right, since the point is there each time Lemma 1 is used. The text separates the two ("contains Q above N", "with a gap"). A Lean version should, too.
2. *Which bound stands against the sentence of 2021.* Only the one from below, with the outside theorem on the matrices. The sentence is itself an upper bound, smaller than ours, so Theorem 2 is compatible with it. "It stands against Wilken's value" should not be said of the new proof. The text says this openly.
3. *Equality needs no theorem of Kreisel.* With q the usual |Π¹₂-CA₀|: q ≤ `pto 2` = three rows ≤ Core(R₂⁺) ≤ q. The last step is about the usual ordinal, so the wider definition of `pto` does no harm in either direction.

**Weak points of the proof, as the text names them.** By hand; both readers are the same model; I have gone through it a third time only as the one who writes it down, not as a check. The rule "Up" for a point of N (lane B's (U′)) is not Carlson's, was not in lane D's program, and carries Lemma 1 and the second half of case 2. Simpson's book was not opened. That Carlson's lemmas of 2009 use only laws and reflection is his own remark of 2011, which lane D checked proof by proof.

### Literature

*Question:* does a text say anything on the strength of order 2 **with** addition, on a bound by Π¹₂-CA₀, or on proofs that the generated structures are well-ordered? *Answer:* in the texts opened, no proof and no value other than Wilken's claim. Not found in these places; more is not said.

| Text | Read | What it says |
|---|---|---|
| Carlson, *Categoricity for patterns of order 2*, arXiv 1104.1686 (2011) | in full | No strength for order 2 and no bound by a theory. The tool is there: rules valid in every structure B with laws and reflection (Lemma 0.4), coverings extend to the generated structure, which is an ordinal if B is one (Lemma 0.6, 3*, 4*). Two remarks on theories: that every pattern is covered "increases the proof-theoretic strength of the metatheory to just beyond KPℓ₀" (p. 5; no order is named there), and long ≤₂-chains exist "well within ZF" (p. 8) |
| Carlson, *Patterns of resemblance of order 2* (2009) | sections 5, 7 to 10, 13 to 16 in part; word search | Every pattern is covered, "assuming ZF" (15.11). KPℓ₀ is named for order 1 only; a calculus for β-logic "is being developed". For all orders: "The main gap which remains is part 8 of Lemma 14.8" (section 16) |
| Carlson, *Elementary patterns of resemblance* (2001) | p. 3–4, 63 | "We expect the core of R_ω to yield a notation system for the ordinal of formal second order number theory" (p. 63). Nothing on single orders |
| Review of the 2001 paper, zbMATH (A. Setzer) | in full | Names "ultimately reaching the proof-theoretic ordinal of Π¹₂-CA" as the goal of the series; not tied to order 2 |
| Review of the 2009 paper, zbMATH (A. Setzer) | in full | Compares downward reflection with Rathjen's reflection for Π¹₂-CA; no value |
| Carlson, *Ranked β-calculi I* (draft, 2006) | introduction; word search | Framework for proofs in β-logic, meant for analyses by patterns; no result on patterns |
| Carlson, *Structural properties of R₂*, I and II (2016); *Analysis of a double Kruskal theorem* (2017) | word search | Order 2 **without** addition; the strength there is Π¹₁-CA₀ |
| Carlson and Wilken, *Tracking chains of Σ₂-elementarity* (2012) | last page; word search | On R₂⁺ and higher orders: "A considerable gain in strength beyond the proof-theoretical ordinal of KPI is claimed." No argument. This place was not in our list (`../conflict-links/NOTE.md`, 3a) |
| Wilken 2018, 2020, 2021 | as in `../conflict-links`, 3a, and `../novelty/WALLS3-LITERATURE-2.md` | the claims already known |
| Freund, *Patterns of resemblance and Bachmann–Howard fixed points* (2021) | word search, introduction | Order 1 with dilators; Π¹₁-comprehension |

*Searches* (25 December, general terms only): six web searches on order 2, addition, strength, β-models and well-ordering proofs, and on matrices with three rows and Π¹₂-CA; arXiv by the phrase "patterns of resemblance"; the 13 works that cite the 2009 paper according to OpenAlex. No further text on order 2 with addition.

*Not opened:* Montalbán, *Open questions in reverse mathematics* (2011), section 4.5 on patterns; an abstract of a talk by Carlson at Carnegie Mellon (server did not answer); Wilken's dissertation; Simpson's book. Of the 13 citing works, *Normal forms for elementary patterns*, *Arithmetical algorithms for elementary patterns*, *Generalizing Kruskal's theorem to pairs of cohabitating trees* and *The theory of several knowing machines* were judged by title.

### For the log

25 December 2026, additive-text-2 (lane E): the text on matrices and patterns with addition (`additive-text/TEXT.md`, not sent) now has the upper bound for n = 2, Core(R₂⁺) ≤ |Π¹₂-CA₀|, as a theorem by hand, read twice by the same model, with the proof in words; with the Lean bound from below and the outside theorem this is equality. The questions to Wilken and Carlson are changed to fit. In the literature we opened (Carlson 2011 in full) there is no value for order 2 with addition besides Wilken's claim, and no proof of a bound by a theory; the extension lemma that the proof uses is Carlson's. Only the bound from below stands against Wilken's sentence; the new upper bound would fit both values.

## 7. One text on the exact strength (claim `additive-text-3`, 25 December, evening)

`TEXT.md` was written anew. Main theorem: the core of R₂⁺ has order type |Π¹₂-CA₀|, the type of the standard matrices with three rows. It still has been sent to nobody.

**What each part rests on**

| Step | Rests on | Source here |
|---|---|---|
| A. three-row matrices ≤ core (and n+1 rows for every n) | Lean | `type_std_le_core`; plain statement `../strength-plain` |
| B1. the core is the union of the generated orders C_k^∞, its type the supremum of theirs | Lean | `../core-two-generated` |
| B2. C_k^∞ is well-ordered, with k uses of one reflection hypothesis | Lean | `../chains-two-lean` |
| B3. each k goes through in Π¹₂-CA₀ | by hand, with the citation on β₂-models | `../count-two`; for the order of the program `../count-program` |
| C. \|Π¹₂-CA₀\| ≤ three-row matrices | outside theorem, this direction only | `../outside-z2`, `../conflict-links` |

**Changed against the version of the afternoon**

- Section 5 follows the proof in Lean, not the first proof by hand: states (T, X) and one set M for each step in place of a fixed chain of β₂-models, no Lemma on N⁺, points are indecomposables and sums are lists. The count (section 6) speaks of exactly this proof.
- Carlson's theorems are credited, but no step of the proof cites them. His categoricity theorem is used only for the remark that the result holds for his variant of the relations, too.
- *One observation on step C:* only |Π¹₂-CA₀| ≤ matrices is needed. The other direction for three rows comes out of A and B, for the usual ordinal. The upper half of compensation for n = 2 needs C, too.
- Wilken's sentence has its own section, with quotation, our reading, and which steps it concerns (A and C only). No judgement.

**The file names of lane C** are entered (`RoadCoreTwoPlain`, `RoadCoreTwoPlainCount`; section 4.2 and the table in section 11).

**Weak points**

- Section 6 is by hand; read a second time since then (section 8). Lane D wrote the count, I wrote it down from the note and compared the notions with the Lean files (definitions `Str`, `Laws`, `Tm`, `Move`, `Legal`, `Leg`, `Cert`, `Mod`, `Kl`, `Agr`, `Star`, `Chn`, `top`). This was no check of the count.
- ~~That C_k^∞ is recursive in the formal sense is read off from the program.~~ In Lean since then (`CoreTwo.Recursive`, `../core-two-plain`).
- 6.6, order 1, is a sketch only and nothing rests on it.
- For readers: 9,500 words. Sections 1, 6 and 7 are enough for one who trusts Lean.

**Old section numbers of `TEXT.md` in other notes:** old 5 (upper bound) is now 4 to 6; old 5.2 is 4; old 5.7 is 6.4 and 6.6; old 6 (quoted) is 7 and 11; old 7 (questions) is 9 and 10. The references in `../strength-plain`, `../chains-two-lean` and `../count-two` are corrected (section 8).

Section 6 of this note describes the version before. Its literature table is still the record of what was opened.

### For the log

25 December 2026, additive-text-3 (lane E): `additive-text/TEXT.md` is now one text with one main theorem: the core of R₂⁺ has order type |Π¹₂-CA₀|, that of the standard matrices with three rows. In Lean are the bound from below, the description of the core by generated orders, and their well-ordering; by hand is only the count that each k needs no more than Π¹₂-CA₀; cited are the theorem on β₂-models and one direction of the outside theorem on matrices. Consequences in the text: the upper half of compensation for n = 2, all of n = 1 [Lean], the obstruction for n ≥ 3 [Lean]. Questions to Wilken and Carlson are ready; nothing was sent.

## 8. The second reading of the count, brought into the text (claim `additive-text-4`, 25 December)

Source: `../read-count/NOTE.md` (lane B). The count holds. In `TEXT.md`:

| Point | Where | What |
|---|---|---|
| repair | 6.3 (a) | the list l is taken where the first p+1 entries are constant, not the first p |
| embeddings | 6.1, 6.3, 6.4 | unique, but in general not arithmetical; the recursion chooses them in M together with the models, so the chain exists as one set |
| invariance | 6.1 | all notions are invariant under isomorphisms, in ACA₀ for a given one; Lean hides this |
| finite templates | 6.3, row of Lemma 5 | a finitary condition in place of "for all structures" |
| index | 6.5 | the index read off from the program |
| smaller | 6.1, 6.4, 6.5 | sources old or new; the coding of triples in the proof of (B₂); the limit need not lie in M; one code for each sum |
| Limits | 11 | a second reader, of the same model, who wrote the modules that are counted |

I checked each of these arguments while writing it down, not the whole count. Lane B read `../count-two` and `../count-program`, not the wording of section 6; the text says so. The old section numbers in `../strength-plain`, `../chains-two-lean` and `../count-two` are corrected, one place in each.

### For the log

25 December 2026, additive-text-4 (lane E): the repair and the additions of the second reading of the count (`read-count`) are in section 6 of `additive-text/TEXT.md`; "Limits" says who read it. References to sections of this text in three notes corrected. Nothing sent.
