# Published problems near the programme: a literature search (24 December 2026)

The question: which published open problems, not yet in the register of `logic-lineages`
(`OPEN-PROBLEMS.md`, rows I-1 to IV-6), would be solved or made clearer by I-1 (patterns of
embeddings, as Carlson set the programme), by the other Tier I programmes, or by the steps
beyond I-1 (S1 to S7 there)?

## 1. What is missing or uncertain

- **"Not found solved" means only that.** For each entry of section 4 I looked for later papers
  by search and in the newer papers I had open. I did not go through complete citation lists.
- **Nothing here solves a listed problem as its authors probably mean it.** One conjecture fails
  as printed (no. 1). That argument rests on a published bound of Qi and on a hand proof of ours,
  not on Lean.
- **The result Z₂ = BM4 (section 2) is taken from its authors' repositories.** I read the
  exposition and the README files. I did not build the Lean code.
- **Thin subjects.** Epistemic arithmetic: two papers with problems opened, no strong link found;
  the papers on Penrose's argument in the system DTK were not opened. Vaught's conjecture and
  orbits of c.e. sets: no problem with a stated link to patterns was found, so none is listed.
  Term rewriting: only the RTA list. Oberwolfach reports: none opened.
- **Not reached:** theses other than Buriola's; Friedman's lists; papers behind a paywall.
- The grades are my judgement. "Would follow": the problem is a part or a corollary of the
  programme. "Tool": the programme would supply a method, with steps missing. "Analogy": the same
  words or shapes only.

## 2. A new fact that changes the ground: a notation system for second-order arithmetic

The Bashicu matrix system BM4 is a computable system of finite matrices with an expansion rule.
R. Hunter proved that it is well-ordered (arXiv 2307.04606). In December 2026:

- A. P. Goucher, *From Second-Order Proofs to Bashicu Matrices* (4 December 2026,
  github.com/apgoucher/z2_eq_bm4): in Lean, the proof-theoretic ordinal of full second-order
  arithmetic Z₂ is the order type of BM4 (`Z2BM4.z2_eq_bm4`).
- hzyhhzy, github.com/hzyhhzy/proof-theoretic-ordinal-results (12 December 2026): in Lean, the
  matrices with at most n+1 rows have the ordinal of Π¹ₙ-CA₀, for every n ≥ 0, with ACA₀ at n = 0
  (`BMSBounds.pto_eq_rowLimit`).
- koteitan, github.com/koteitan/bmsocf: a collapsing function for the ordinal of Z₂ by finite
  reflection, also with Lean proofs.

I found no mention of these results in either project. They matter for I-1 and I-2. According to
the README of koteitan/transfinite-row-bms, hzyhhzy reads row r of a matrix as
Σ_{r+1}-elementarity between levels of the constructible hierarchy. The patterns of order n use
the relations ≤₁, …, ≤ₙ of the same kind on ordinals. **So the natural test is to compare the
patterns of order n with the matrices of n rows.** This question is mine. I did not find it in
print, and I have not examined it.

**Added 24 December 2026, 23:13: further repositories, pointed out by the user.** READMEs read, nothing built or checked. The laver-table README says that an AI model obtained most of its results; the column-ordinal-notations README credits its notation systems to one.

| Repository | Claim that matters here | Bears on |
|---|---|---|
| hzyhhzy/laver-table-results, `zermelo/` | Lean: Zermelo set theory with all true Π⁰₁ sentences does not prove that the first-row periods of the Laver tables are unbounded | no. 1 and no. 4 below; stronger than LU-A-T3 as a statement of unprovability |
| the same, `iblp/030/` | Lean: a segment of the patterns that grew out of Qi's is well-ordered without large cardinals. On paper only: its order type is the ordinal of third-order arithmetic Z₃ | no. 2 (rank of Qi's patterns), notes A-R800 |
| Phyrion1343/1Y-Well-Ordering-Lean, omega-Y-Well-Ordering-Lean | Lean: the 1-Y sequences and a weak version of the ω-Y sequences are well-ordered | no. 7 (Hunter's plan) |
| Phyrion1343/WO-PTO-Lean | Lean: exact ordinals of some theories as ranks of single 1-Y expressions | no. 7 |
| hzyhhzy/column-ordinal-notations-hzy | many notation systems with well-ordering proofs, some up to the ordinal of Z_ω; also candidates and pseudo-orders | background only |

**Worked out since:** no. 5 in N:free-generators (computations only; row 34 of the blocked list); no. 1 in N:laver-periods (`../laver-periods/NOTE.md`, `TEXT.md`); section 2 in N:patterns-matrices; the outside projects in N:outside-z2 (|Z₂| = type of BM4, |Π¹ₙ-CA₀| = matrices with at most n+1 rows, and the Zermelo result on Laver tables hold as said; "type of iBLP = |Z₃|" is not established). With `PatMat.type_std_le` (N:matrix-lower) the second gives, by citation, κ_N ≥ |Π¹_{N−1}-CA₀|, once our standard matrices with N rows are known to be theirs with at most N rows (not proved in Lean).

## 3. The ten best

Ordered by strength of the connection and by how soon present methods could reach the problem.
Numbers in brackets refer to section 4.

**1. Growth of periods in Laver algebras of any size** [1]. J. P. Aguilera and M. Iannella,
*Non-dyadic Laver algebras*, arXiv 2610.06106 (October 2026), section 5, Conjecture 1:
"It is provable in Peano Arithmetic that lim_{n→∞}(τⁿ(1)) = ∞." Here τⁿ(1) is the period of the
first row of the algebra on {1, …, n}, for every n.
- *As printed this fails.* Suppose PA proves it. Restrict to n = 2^m: PA then proves that the
  first-row periods of the Laver tables are unbounded, so the function "least m with period at
  least k" is provably total in PA. As PA is sound, the free algebra statement "A_∞ is free" is
  true. Then by Qi's bound, in the form LU-A-T3 of `CONJECTURES.md` (no large cardinal; hand proof),
  this function dominates every function that PA proves total: a contradiction.
- *The limit itself looks false.* I computed the algebras of size up to 1500: period 2 occurs 316
  times, the last three at 1491, 1495 and 1499. This is evidence, not proof. The authors'
  Conjecture 2, that every a ≥ 2 is a period infinitely often, also contradicts the limit. A note
  in logic-lineages on III-25 had already seen that the two conjectures conflict.
- *What they probably mean* is that the periods are unbounded, that is, lim sup = ∞. This is not
  touched by the argument, because sizes other than powers of 2 may do the work. Missing: an
  infinite family of sizes with provably growing periods.
- Bears on it: S4. Proved now: LU-A-T3, for the printed form. Grade: **answered as printed; tool**
  for the lim sup form.

**2. Rank of Qi's starting pattern** [2, 3]. R. Qi, *Notes on Laver Tables*, arXiv 2501.06733v5
(July 2026), Question 4: "Calculate the height of LTY_n for each n. Calculate r(p_init)."
Question 2: "Is it true that for any 0<n<ω, during the calculation of f(p_init,n) from definition,
no non-copyable blp will appear?"
- Bears on it: I-1. The rank is one value of the calibration that I-1 asks for. The theorem needed
  is an order-preserving map from the descendants of p_init onto a notation system, in both
  directions. Qi shows that p_init has a rank from the axiom I2 and believes that much less is
  enough.
- Proved now: the rank of the smaller pattern p_BO exists with no large cardinal (note A-R800).
  p_init itself is parked there.
- Grade: **would follow** for r(p_init), if I-1 is solved in a form that includes Qi's patterns.
  **Tool** for Question 2 and for the yarn orders LTY_n.

**3. Exact strength of Kruskal's theorem with labels** [14]. G. Buriola and A. Weiermann, arXiv
2511.11196v2, Conjecture 5.1: "RCA₀ ⊢ KT_ℓ(ω) ↔ Π¹₂-ωRFN(Π¹₂-BI₀↾Π¹₃) [by F. Pakhomov]" and
"RCA₀ ⊢ ∀n KT_ℓ(n) ↔ Π¹₂-RFN(Π¹₂-BI₀) [by A. Freund]". RFN is a reflection principle, BI bar
induction.
- Bears on it: S5 and S3. Needed: our equivalence, with an arbitrary well-order of labels as a
  parameter, and then the step from "ϑ of the label order is well-ordered" to Π¹₂ reflection.
- Proved now: RCA₀ derives that Kruskal's theorem for terms over c, g(1), f(3) is equivalent to
  "no descent" in a fixed notation system (`gf_nd_iff_prv`), and the same with one more symbol
  (`fo_mo_iff_prv`). The finite form is, over RCA₀, exactly a 1-consistency scheme
  (`Rac.Tib.strength`). These are cases with a fixed signature and no labels.
- Grade: **tool**.

**4. Strength of "the Laver tables grow"** [4]. R. Dougherty and T. Jech, arXiv math/9209202,
section 10: "The main one, of course, is the exact strength of the statement 'A∞ is free'; the gap
between 'more than PRA' and 'there is an n-huge cardinal for each n' is rather large." Repeated as
open in S. Cramer et al., arXiv 2604.08768 (2026), introduction, and in P. Biane, 1810.00548.
- Bears on it: I-1 at the level of rank-into-rank embeddings, and S4. Needed: a well-foundedness
  proof for the patterns that arise in the tables, in a theory weaker than ZFC with I3.
- Proved now: PA does not prove it (LU-A-T3, hand proof resting on Qi). The project has the
  question as LU-A-Q1, but it has no row of its own in the register.
- Grade: **tool**. No proof from less than a large cardinal was found.

**5. Free algebras on one and on many generators** [5]. S. Cramer et al., arXiv 2604.08768,
Question 66: "Can the conclusions of Theorems 36 (1), 50, and 59 be proven in ZFC? Or do the
conclusions of Theorems 36 (1), 50, and 59 imply Con(ZFC)?" The part on Theorem 50 is II-15. New
here: 36(1), the free algebras on n and m generators satisfy the same Σ₁ sentences; and 59, the
algebra C₁ is homogeneous.
- For 36(1) a clear target: for finitely many pairs of different terms in two variables, find two
  elements of the one-generator free algebra that keep every pair different. That gives the Σ₁
  statement. The free algebras are computable, so the statement is Π⁰₂ and each true instance can
  be found by search. (My remarks, not checked in Lean.)
- Bears on it: S4. Proved now: the selected part of II-15 on Theorem 50, in logic-lineages.
- Grade: **tool**.

**6. Jech's two hypotheses on Laver tables** [6, 7]. T. Jech, *Large ordinals*, arXiv
math/9411207. Section 3.1, Threshold Hypothesis: if p_n(a) = 2^k and c+1 is the threshold of a in
A_n, then p_{k+1}(c) = 2p_k(c); "We conjecture that (TH) holds in every A_n". Section 4.6,
Uniqueness Hypothesis: "We conjecture that (UH) holds in every A_n".
- Both are statements about finite tables, and they describe the ordinals reached from critical
  points. Bears on it: the comparison part of I-1, and S4.
- I checked both by computer for all a and all n ≤ 13: no exception. This is not a proof.
- Proved now: nothing directly. Grade: **tool**.

**7. Matrices, the next systems, and a proof without set theory** [11, 12]. R. Hunter, arXiv
2307.04606v3, section 3: the plan "to continue proving the well-orderedness of similar notation
systems with larger order types, such as Y sequence and its extension ω−Y sequence", and "the task
to find a 'self-contained' proof of well-orderedness of BMS (that is, a proof using only concepts
that are directly related to BMS, which excludes stability and ordinal collapsing functions)".
- Bears on it: I-1 and I-2. Needed: a map from matrices with n rows to patterns of order n that
  sends an expansion step to a smaller pattern.
- Proved now: canonical tapes, with a polynomial comparison and a well-foundedness proof, at a
  much lower strength. Only the method carries over.
- Grade: **tool**. See section 2. Since a proof for all matrices is beyond Z₂, "self-contained"
  cannot mean "provable in Z₂".

**8. Trees with the gap condition and a fixed number of labels** [15]. M. Rathjen, J. Van der
Meeren and A. Weiermann, arXiv 1505.01359, introduction: "It is still open to classify the strength
of Friedman's assertion for the case that the set of labels consists of n elements where n is fixed
from the outside."
- Bears on it: S5, and II-4 for higher patterns. Needed: maximal order types for n ≥ 3 labels,
  then upper maps from bad sequences to the notations.
- Proved now: such upper maps for K₁ and K₂ in RCA₀, without the gap condition.
- P. Uftring (arXiv 2507.21877, 2025) settles sequences and some binary trees, not all trees.
- Grade: **tool**.

**9. Laver's conjecture on orders of braids** [8]. P. Dehornoy, *Laver's results and
low-dimensional topology*, arXiv 1401.3302, Conjecture 2.8: "If (S,∗) is a free LD-system, the
restriction of the D-ordering to every family of the form D_S(a⃗) is a well-order." "The conjecture
remains open when a⃗ has length 3 and more."
- Bears on it: the well-foundedness part of I-1. Needed: a rank on left divisors in the free
  algebra, for example by patterns. Dehornoy notes that the conjecture is equivalent to a statement
  about free LD-systems only.
- Proved now: nothing directly. Grade: **tool**, a weak one.

**10. Ordinal analysis by reflection beyond bar induction** [21, 22]. Problem list of the Wormshop
2012 (L. Beklemishev, J. Joosten), Problem 18: "Give a provability-algebraic ordinal analysis of
impredicative theories such as ID₁ and Π¹₁-CA." Problem 14 asks whether the likeness between the
notations from the logic GLP and those of Schütte and Simpson, which drop ordinal addition, can be
explained by provability algebra: "is there a provability algebraic analog of ordinal addition?"
- Partial progress: arXiv 2610.20115 (October 2026) gives a reflection calculus for bar induction
  and names β-model reflection as the next step.
- Bears on it: S3, patterns relative to dilators as reflection. Needed: a reduction property for
  the reflection operator that matches the pattern level.
- Proved now: `Rac.Tib.strength`, one exact equivalence with a 1-consistency scheme, far below ID₁.
- Grade: **tool**.

## 4. The full table

Every source here was opened. "Now" says whether something already proved in this project bears on
the problem. Unless a remark says otherwise: not found solved as of the search.

### Laver tables, self-distributive algebras, braids

| No. | Problem | Source | Bears on it | Grade | Now |
|---|---|---|---|---|---|
| 1 | PA proves that the first-row periods tend to infinity | Aguilera–Iannella 2610.06106, Conj. 1 | S4 | answered as printed; tool | LU-A-T3 |
| 2 | Height of the yarn orders LTY_n; rank of p_init (Q4). Does height α give height 2^α? (Q3) | Qi 2501.06733v5, section 5 | I-1 | r(p_init) would follow; rest tool | p_BO only |
| 3 | No non-copyable pattern below p_init (Q2); a good value for f(p_init,1) (Q1) | same | I-1 | tool | no |
| 4 | Exact strength of "A_∞ is free" | Dougherty–Jech math/9209202, section 10 | I-1, S4 | tool | LU-A-T3 |
| 5 | Theorems 36(1) and 59 in ZFC, or do they imply Con(ZFC)? | Cramer et al. 2604.08768, Q66 | S4 | tool | II-15, for Theorem 50 only |
| 6 | Threshold Hypothesis | Jech math/9411207, 3.1 | S4 | tool | tested to n = 13 |
| 7 | Uniqueness Hypothesis | same, 4.6 | S4 | tool | tested to n = 13 |
| 8 | D-orders of free LD-systems are well-orders on the sets D_S(a⃗) | Dehornoy 1401.3302, Conj. 2.8 | I-1 | tool | no |
| 9 | "For all n, j_(2^{f(n)}−3) has critical sequence beginning γ₀↦γ₁↦γ_{f(n)}↦γ_{f(n+1)}" | Dougherty math/9503204, Conj. 8.1 (n = 0, 1 proved there) | S4 | tool | no |
| 10 | "Is there an analogue of C₁ for two (or more) generators?"; a definable algebra for countable sets of embeddings; ℓ⁻¹p stays in the algebra | Cramer et al., Q67, Q37, Conj. 28 | I-1, S4 | tool for Q67, else analogy | no |

Also opened, weaker. Each counts as one entry, numbers 32 to 36.

| No. | Problem | Source | Bears on it | Grade |
|---|---|---|---|---|
| 32 | A free two-generator algebra of embeddings from I3 alone | Dimonte 1701.01343, Q1.1, and 1707.02613, Q4.9. From I2: Brooke-Taylor, Cramer, Miller 2508.02244 | I-1 | tool |
| 33 | j proper and k non-proper generating a free algebra | Dimonte 1701.01343, Q4.2 | I-3 | analogy |
| 34 | "Does the Polish algorithm always converge?"; embedding conjecture; word problem for LDI | Dehornoy 1711.09792, Q3.22, Q3.6, Q4.5 | S4 | analogy |
| 35 | Place n-tremendous cardinals in the large cardinal order; does every multigenic table have a cover?; Sierpinski conjecture | Van Name 1812.02761, 10.2, 10.5, 10.9 | I-1 (calibration) | tool for 10.2, else analogy |
| 36 | Long descents in B_∞⁺ give the results known for three strands | Carlucci–Dehornoy–Weiermann 0711.3785, 4.5 | S5 | tool |

### Ordinal notations and strong theories

| No. | Problem | Source | Bears on it | Grade | Now |
|---|---|---|---|---|---|
| 11 | Well-order of the Y and ω−Y sequences | Hunter 2307.04606v3, section 3. For 0−Y a Lean proof is claimed (Phyrion1343/0Y-Well-Ordering-Lean) | I-1, I-2 | tool | no |
| 12 | Self-contained proof that BMS is well-ordered | same | I-1, I-2 | tool | method only |
| 13 | Transfinite rows: is the system well-founded, and does it reach Z_ω? | github.com/koteitan/transfinite-row-bms, "Open problems" | I-2 | tool | no |
| 37 | Strength and well-foundedness of the n-th notation system | Taranovsky 1610.04633v3; unproved statements there are marked as conjectures | I-2 | tool | no |
| 38 | Spiders reach the Buchholz ordinal | Fernández-Duque 1605.08867, Conj. 7.27 | S3 | tool | no |
| 39 | Isomorphism between a term system for the extended Veblen function and ordinals | Massmann–Kwon 2310.12832, Conj. 3.16 | I-1 | analogy | no |
| 40 | "Are there natural types of well-founded structures, whose automatic presentations are tame, yet much larger proof-theoretic ordinals are presentable?" | Beklemishev–Pakhomov 2407.10198, section 10 | I-1: patterns are such structures; decidability of their theories would be needed | tool | one moving map decidable, three with sums undecidable |

### Well-quasi-orders, Kruskal, reverse mathematics

| No. | Problem | Source | Bears on it | Grade | Now |
|---|---|---|---|---|---|
| 14 | Exact strength of labelled Kruskal | Buriola–Weiermann 2511.11196v2, Conj. 5.1 (also 2511.11297v3, Conj. 6.1) | S5, S3 | tool | `gf_nd_iff_prv`, `fo_mo_iff_prv`, `Rac.Tib.strength` |
| 15 | Gap condition with n labels, n fixed | Rathjen et al. 1505.01359 | S5 | tool | upper maps for K₁, K₂ |
| 16 | "What is the strength of the statement '3 is bqo'?" | Marcone 1707.08365, Q3.11. Partial: Freund 2206.11132 gives ACA₀⁺ below, ATR₀ above | S5 | analogy | no |
| 17 | Is Fraïssé's conjecture equivalent to ATR₀? Length of the order L_α | Marcone Q6.29; Montalbán, *Open questions in reverse mathematics* (2011), Q21, Q22. Still named open in 2609.12581 (2026) | II-4, S5 | analogy | no |
| 18 | Lower bounds for the minor and immersion theorems on natural classes of graphs | Krombholz–Rathjen 1907.00412 | S5 | analogy | no |
| 19 | Homomorphism order with gap condition, for theories above ATR₀ | Chopra–Pakhomov 2602.09830, section 5 | S5 | tool | no |
| 20 | Closure of wqo under ×ω and Ramsey for pairs; closure under +ω and well-ordering principles | Buriola–Weiermann 2511.11196v2, section 5.2 | S5 | tool | no |
| 41 | How strong is "D_L is a dilator" for some linear order L? | Freund 2404.06872, Q3.15; also Q4.6 | S3 | tool | no |
| 42 | Bounds for the type of sequences with finite range, length ω^ω and more | Altman 2409.03199, introduction | S5 | analogy | no |
| 43 | Cone avoidance for ordered variable words; does RCA₀ prove CSL(k,ℓ)? | Anglès d'Auriac et al. 2207.12828, Q3.8, Q5.4 | S6 | analogy | no |
| 44 | A general construction of coherent sequences in layered semigroups | Barrett 2008.01925, Problem 83 | S6 | tool | no |

### Dilators, reflection, provability algebras

| No. | Problem | Source | Bears on it | Grade | Now |
|---|---|---|---|---|---|
| 21 | Provability-algebraic analysis of ID₁ and Π¹₁-CA | Wormshop 2012 list, Problem 18 | S3 | tool | small case only |
| 22 | GLP notations against Schütte–Simpson | same, Problem 14 | S3 | tool | no |
| 23 | "Phrase the analogy" between large cardinals in topological completeness and in proof-theoretic ordinals | same, Problem 11 | S3, one scale of reflection | analogy | no |
| 24 | "What is the value of s¹₂(T) for a natural Σ¹₂-sound T? For example, what is s¹₂(Π¹_n-CA₀)?" | Jeon 2406.03801, Q8.1; also Q8.3 | I-2, S3 | tool | no |
| 25 | Must s¹₂(T) be admissible? Which ordinals are o¹₂(T)? | Aguilera–Pakhomov 2109.11652, Q37 to Q39 | S3 | analogy | no |
| 26 | Π¹₂ and Π¹₃ consequences; 0♯ as a dilator | Jeon 2501.11220, Q8.1, Conj. 8.2, 8.3 | S3, I-1 at 0♯ | tool | no |
| 27 | Reflection order without the substitution rule; descents at higher Turing degrees | Pakhomov–Walsh 1805.02095, Q4.6, Q3.10 | S2 | tool | no |
| 28 | Monotone Π₁ operators and iterated consistency; the case of 1-consistency | Walsh 2106.05794, Q8.18 | S2 | analogy | no |

### Large cardinals, epistemic arithmetic, Goodstein, rewriting

| No. | Problem | Source | Bears on it | Grade | Now |
|---|---|---|---|---|---|
| 29 | "Does the existence of a nontrivial elementary embedding from V to V imply the consistency of ZFC + I₀?" | Goldberg 2006.01084, Q6.4 | I-3 | would follow only from a full comparison of the two sides; so analogy | no |
| 30 | Extendible above an ultraexacting cardinal against the HOD Hypothesis | Aguilera et al. 2509.10254, Q7.1 | I-3 | analogy | no |
| 31 | Is there an r.e. subtheory of PA(GL) that is unsound for the language with box? | Kurahashi–Okuda 2110.02576, Problem 7.4 | I-4, S1 | analogy | no |
| 45 | An alternative Goodstein principle is not provable in KP | Fernández-Duque–Weiermann 2111.15328 | S5 | tool | no |
| 46 | "Which ordinals correspond to reduction graphs in the λ-calculus?" | RTA list, Problem 45 | S5 | analogy | no |
| 47 | An embedding theorem for directed graphs, for termination orders | RTA list, Problem 73 | S5 | analogy | no |

Total: 47 entries. Several join questions from one source.

**Seen, but already in the register:** II-15 (Theorem 50 part of Question 66), III-25
(Aguilera–Iannella Conjecture 2), II-14 (Walsh Question 9.5), III-28 (Pakhomov Problem 7.3), III-30
(Freund on slow consistency), III-31 (Goodstein with multiplication), III-22 (Hindman and ACA₀),
II-8, II-4, I-3.

**Seen, but found solved:** Marcone Q4.8 (2304.00278) and Q6.24 (2405.13842); Montalbán Q27 on
Carlson's relation <₁ (Freund, 2022); the conjecture on |(Π¹₁-CA₀)⁻| in Van der Meeren et al.
1411.4481, 5.31 (Arai 1603.01342 says that it is refuted); Hunter's hope for BMS at the level of
second-order arithmetic (section 2); RTA Problems 23 and 81; the Endrullis–Klop–Overbeek conjecture
on Buchholz hydras (2612.29269). The questions of Buriola and Weiermann on ordinal analysis over
RCA₀ and RCA₀* are at least partly answered by Buriola et al., 2610.26336 (October 2026).

## 5. Leads not opened

- S. K. Miller, *Archive for Mathematical Logic* (doi 10.1007/s00153-015-0464-5): a search summary
  says it calls "are the left divisors of every term well-ordered?" a long-standing open question,
  and names a conjecture of J. Moody. Related to no. 8.
- A. Corradini and S. Galvan on Penrose's second argument in DTK (doi 10.12775/LLP.2021.019), and
  the note of 2024. For I-4 and S1.
- P. Koellner, *On the question of whether the mind can be mechanized*, II (2018). Part I was
  opened: no listed problem.
- Oberwolfach report 2006/52 (doi 10.4171/OWR/2006/52), for phase transitions.
- arXiv 2401.12531, 2112.04980, 2201.05284, 2208.04752: the download failed or gave no text.
- mathoverflow.net/q/518288, where the question behind section 2 was asked.

## 6. Search log, in short

- arXiv interface by title and abstract, for: Laver tables, braids, Kruskal, better-quasi-orders,
  gap condition, patterns of resemblance, Bashicu, dilators, reflection, Gödel's disjunction,
  Carlson–Simpson, Graham–Rothschild, Martin's and Vaught's conjectures, structural reflection.
- About 120 arXiv papers fetched as text and searched for "question", "problem", "conjecture" and
  "open"; the passages quoted here were read in place. For most papers I read only those passages.
- Web searches on the same subjects, the longer kind for Z₂ and BM4 and for the growth of Laver
  tables.
- Two small programs, in Python: Jech's hypotheses for n ≤ 13, and first-row periods for sizes up
  to 1500. They were run once and are not kept in the repository.
- No topic was stopped by a safeguard.
