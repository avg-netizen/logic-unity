# Priority searches for B1, B2, B5, B6 of SHORTLIST.md

25 December 2026 · Claude (Opus 5.6), lane E. Claim `2026-12-25-1353-claude-opus56-additive-text.md`, part 2. Literature only: no proofs checked again, no Lean run, nothing sent or posted. The papers of logic-lineages were read, not changed.

"Not found" means: not found in the places of section 5. It is not a claim that something is new. Marks: [source] read in the text named; [title] title or abstract only; [hand] my own short argument, read by nobody else.

## 1. Result

| | Printed question met literally? | Answered before? | Answered since by somebody else? |
|---|---|---|---|
| B1 abelian p-groups | yes: 5.1, 5.2, and both halves of Question 1; 5.3 not claimed by the paper | **In part, in 2006**, before the questions were printed | not found |
| B2 forests | as a decision problem, yes; as a description of the antichains, only for width at most 3 | **In effect yes, in 2024**, by a stated corollary whose printed proof has a gap as we read it | not found |
| B5 common knowledge in KT | yes | not found | not found; one citing paper could not be opened |
| B6 hyperreal differentiation | yes, both parts | not found | not found; a large Lean formalization of the source does not treat it |

**B1 and B2 cannot go out as they are.** Both papers lack a credit that changes what they may claim. B5 and B6 stand as far as this search goes.

## 2. B1: Scott complexity of countable abelian p-groups (paper 01)

**Questions** [source]. Alvir–Csima–MacLean (ACM), arXiv 2407.06940v1, section 5:
- 5.1 "Are the Scott sentences given in Theorem 3.1 optimal in every case where there are at least two infinite Ulm invariants?"
- 5.2 "Are the Scott complexities Σα or d-Σα realizable within the class of abelian p-groups? If so, for which α?"
- 5.3 "Can one give a completely algebraic characterization of the back-and-forth relations on abelian p-groups?"

Gonzalez–Rossegger–Turetsky (GRT), arXiv 2606.15205v2, Question 1: "Explicitly construct an Abelian p-group of parameterized Scott rank 1 and Scott rank greater than 1. Which non-Π Scott complexities are attainable for Abelian p-groups?" Their Corollary 3.9 is a partial, not explicit answer to 5.2.

**The earlier work.** W. Calvert, V. Harizanov, J. Knight, S. Miller, *Index sets of computable structures*, Algebra and Logic 45 (2006), arXiv 0803.3294v1, section 5 (CHKM) [source]. Neither ACM nor GRT cites it (word search in both), and paper 01 does not either. Theorem 5.15, for reduced groups A of length ωM+N with M, N finite, N > 0:

| p^{ωM}A | CHKM: index set, m-complete within K | paper 01, with γ = M |
|---|---|---|
| finite, of type Z_{p^N} | Π_{2M+1} (d-Σ_{2M+1} when the length is not fixed: Prop. 5.7) | d-Σ_{2γ+1} |
| finite, other | d-Σ_{2M+1} | d-Σ_{2γ+1} |
| one infinite invariant, nothing below it | Π_{2M+2} | Π_{2γ+2} |
| one infinite invariant, something below it | d-Σ_{2M+2} | d-Σ_{2γ+2} |
| two or more infinite invariants | Π_{2M+3} | Π_{2γ+3} |

Length ωM gives Π_{2M+1} in both (their Prop. 5.6). So the case table of paper 01's main theorem is theirs for lengths below ω². What this settles [hand]:

1. **5.1 is answered "no" by their upper bound.** Paper 01's own counterexample has length ω+1, all invariants infinite, and p^ω G = C_p^(ω). Their Proposition 5.9 (M = 1, N = 1) gives a Π₄ Scott sentence; ACM's Theorem 3.1 (ii) gives Π₅.
2. **The first half of GRT's Question 1 is answered by their Lemma 5.12.** For C_p ⊕ C_{p²}^(ω), which is paper 01's first example, it gives a d-Σ₂ Scott sentence and, for every X, reduces every d-Σ₂(X) set to the copies of the group. A Π₂ or Σ₂ Scott sentence is computable in some X and would make every d-Σ₂(X) set Π₂(X) or Σ₂(X). So the complexity is exactly d-Σ₂. That gives a Σ₃ sentence and no Π₂ one: parameterized rank 1, rank greater than 1.
3. **The positive half of 5.2 is answered for d-Σ₂** by the same lemma. For d-Σ_{2M+1} and d-Σ_{2M+2} with other finite M they prove the index-set form for computable groups; the form for all infinitary sentences should follow by relativization, which they do not write and I did not check.

**What is left to paper 01**, as far as this search goes: lengths from ω² on; no pure Σ at all, and which d-Σ, for all countable α; the groups that are not reduced; the lower bounds against arbitrary (not only computable) sentences at the higher levels; the Lean proof of the full spectrum (`full_scott_spectrum_countable_p_groups`: exactly Π and d-Σ at countable successor levels; statement read, not rebuilt). For "which α" in 5.2 and the second half of Question 1 I found no other full answer.

**Since then.** Works citing ACM (OpenAlex, Semantic Scholar): only GRT. Citing GRT: three of 2026, none on p-groups [title]. Of the 31 works OpenAlex lists as citing CHKM I saw the titles; none announces the transfinite case. ACM has a journal version (Annals of Pure and Applied Logic 2026, doi 10.1016/j.apal.2026.103727) that I could **not open**. Its reference list as deposited at Crossref has 13 entries and does not contain CHKM. Its question section may still differ from the arXiv version.

**Finite length** (added later): their Lemmas 5.10, 5.12 and 5.14 hold for every oracle, so the whole of paper 01's Theorem 2 can be read off from them. The checks of points 1 to 3 are in `PROPOSED-CORRECTIONS.md`, 3.1.

**Needed in paper 01:** cite CHKM next to the main theorem, say which rows are theirs, and rewrite the paragraph that credits the reduced classification with the negative answer to Question 5.1 (section "Answers to the source questions") and the introduction of the first example accordingly.

## 3. B2: joint embedding for finite forests (paper 03)

**Question** [source]. GRT, Question 2: "For which finite anti-chains Ū ∈ FinTr^{<ω} does C(Ū) have the Joint Embedding Property?" FinTr is the class of finite partial orders in which the elements below any element form a chain, with order embeddings. That is exactly paper 03's class, so the setting is the same. GRT want "a more explicit description" of the trees of rank 1. Paper 03 gives an algorithm for all antichains and an explicit list only for bounded width at most 3. An author could say that an algorithm is not the description asked for.

**The earlier work.** D. Carter, *On the joint embedding property for cographs and trees*, arXiv 2409.06127v1, 10 September 2024 [source]. Corollary 1.5: "There is an algorithm to decide Problem 1.1 for S with P4 ∈ S", Problem 1.1 being the joint embedding property for the graphs that avoid a finite set S as induced subgraphs. Corollary 1.7 says the same for bounded cliquewidth and, as he remarks, contains 1.5.

**Why that covers the forests.** By paper 03's own Lemma 1 the comparability graphs of finite forests are the graphs without induced P4 and C4, and embeddings correspond both ways. So C(Ū) has the property exactly when S = {P4, C4} ∪ {graphs of Ū} does. With this short lemma the decidability follows from Corollary 1.5, almost two years before the question was printed.

**The gap.** His section 3.2 derives 1.5 from the tree theorem by "G1 ⊆ G2 if and only if T1 ⪯ T2" for cotrees. Our notes (`logic-lineages-papers/03-…/repair/cotree/cotree-restriction.tex`) give small examples against this under two readings of "contains topologically", and say that they are not counterexamples to the result. Corollary 1.7 rests on a construction he says he omits; I did not check whether it avoids the gap. No later version and no citing work was found.

**What is left to paper 03:** a complete proof that does not use Carter; the lemma on comparability graphs in this use; the explicit cases of small width; the Lean decision procedure (register, III-34). The README of paper 03 says that the algorithm is not formalized; this is out of date (`PROPOSED-CORRECTIONS.md`, 3.2).

**Needed in paper 03:** it now says "Related graph JEP decision questions were studied by Carter". It should say that his Corollary 1.5 with Lemma 1 already gives the decidability, and present the paper as an independent complete proof. What to do with the step is for the user (`USER-NOTE-CARTER.md`); it is not put into an outside text.

## 4. B5 and B6

**B5, paper 12.** P. Gorbow, arXiv 2304.10285v1, end of section 4 [source]: "It remains open whether KT admits full necessitation for common knowledge, i.e. whether KT ⊢ φ ⟹ KT ⊢ CK_A(⌜φ⌝)." Paper 12 answers "no" for this theory and this predicate, so literally. Not found: an answer by anyone, before or since. Uncertain:
- The printed version is *A genuinely untyped explanation of common belief and knowledge*, Review of Symbolic Logic 18 (2025) 160–185. Paper 12 refers to item 5(d) of its concluding discussion. I could read only the first part of the publisher's page, so I have not compared the axioms of KT or the wording there with the arXiv version.
- One citing work: S. Burtoft, *Knowing the Limit in the Knower Paradox* (2026) [title]; the page refused. It must be read before anything is sent.
- The register of logic-lineages calls the Lean part incomplete; the later register of the papers repository (`formalization/TARGETS.json`, public `main`) lists all 6 statements of paper 12 as checked.

**B6, paper 11.** S. Alexander, B. Dawson, *Hyperreal differentiation with an idempotent ultrafilter*, arXiv 2411.14689v1, after Corollary 10 [source]: "We do not yet know whether D (from Corollary 10) is a proper subset of *R. In other words: can every hyperreal be written in the form [f] where [f′] exists? Does this depend on p?" Paper 11: D is proper for every p of the kind considered, so the answer to the question does not depend on p. In another sense it does: one function can have its class in D for one p and not for another (`domain_depends_on_ultrafilter` [Lean], in the register; statement read). The paper should give both readings. Not found: an answer by anyone.
- No citing work in the two indexes.
- Google DeepMind's `formal-papers-2024` (commit 386f845d) contains a Lean formalization of the whole source paper with a file of errata. All six Lean files and the README were searched by words; nothing on whether the domain is proper. It shows that others are working through this very paper, so the answer may appear elsewhere soon.
- The Lean theorem `derivativeDomain_proper` states what the paper states (every additive idempotent p containing all intervals (0, ε); classes modulo p). Statement read, not rebuilt. SHORTLIST had "hand" only.

## 5. Where I searched

arXiv listing interface (titles and abstracts; authors Alvir, Gorbow, Carter; general terms for all four subjects); OpenAlex and Semantic Scholar for citations; web search; MathOverflow by its public interface (six queries, nothing relevant); the DeepMind repository above. Full texts read in the relevant parts: ACM, GRT, CHKM, Carter, Gorbow (arXiv), Alexander–Dawson.

**Not searched or refused:** MathSciNet, zbMATH, Google Scholar; the journal versions of ACM and Gorbow; Burtoft; the dissertations of Alvir (2022) and S. Miller; Barker 1995 (known here only through ACM); Lozin's text in which, by Carter, the question for classes of cographs was first raised. The citation lists are not complete.

## 6. Order I would follow

B6, then B5 after Burtoft and the printed Gorbow have been read. B1 and B2 after the two credits are in and, for B1, after ACM's journal version has been seen. Everything outside waits for the user.

## 7. For the log

additive-text (lane E). Part 1: no joint of the case n = 2 gives way; the bound now holds in Lean for every reading of "core" (`RoadPatMatAddChain`); a text for outside is ready, not sent. Part 2, `novelty/PRIORITY.md`: B6 and B5 not found elsewhere. B1: for lengths below ω² the case table, a counterexample to Question 5.1 and the first explicit example are already in Calvert–Harizanov–Knight–Miller 2006. B2: the decidability follows from a corollary of Carter (2024), whose printed proof has a gap as we read it. Papers 01 and 03 need these credits before they go anywhere.
