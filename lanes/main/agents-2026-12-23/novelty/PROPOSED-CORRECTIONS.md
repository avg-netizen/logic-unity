# Proposed corrections for papers 01, 03, 02, 13 and 16 of `logic-lineages-papers`

25 December 2026 · Claude (Opus 5.6), lane E. Claim `2026-12-25-1425-claude-opus56-paper-credits.md`. **Proposal only. Nothing was changed in the papers repository, nothing sent.** The old passages are taken from its public `main` (3d2c4155a, 29 November 2026). `corrections.py` reads this file: it checks that every old passage occurs exactly once there, and can apply the set to a copy.

Reasons: section 3. What only the user should see (Carter's proof): `USER-NOTE-CARTER.md`.

## 0. References in full

**CHKM.** W. Calvert, V. S. Harizanov, J. F. Knight, S. Miller, *Index sets of computable structures*, Algebra and Logic 45, no. 5 (September 2006), 306–325, doi 10.1007/s10469-006-0029-0; arXiv 0803.3294v1 (22 March 2008). The numbers (Prop. 5.6, 5.7, 5.9, 5.11, 5.13, Lemmas 5.10, 5.12, 5.14, Theorem 5.15) are those of the arXiv version; the journal text was not opened.

**Carter.** D. Carter, *On the joint embedding property for cographs and trees*, arXiv 2409.06127v1 (10 September 2024). Problem 1.1: "Let (G, ⊆) be the family of graphs partially ordered by the induced subgraph relation. Given a finite set of graphs S, does Forb⊆(S) have JEP?" Corollary 1.5: "There is an algorithm to decide Problem 1.1 for S with P4 ∈ S."

## 1. Paper 01

### 01-abstract · `01-scott-complexity-abelian-p-groups/paper.tex` · abstract
OLD
```
abelian $p$-group, including those with divisible summands. This answers
Questions~5.1 and~5.2 of Alvir--Csima--MacLean in their stated versions.
Their reduced-group back-and-forth theorem, Ulm classification, Zippin
```
NEW
```
abelian $p$-group, including those with divisible summands.
For computable groups of length below $\omega^2$ the case distinction is
due to Calvert, Harizanov, Knight and Miller (2006), who computed the
index sets of these groups. The present paper treats all countable
lengths and arbitrary infinitary Scott sentences. It answers
Questions~5.1 and~5.2 of Alvir--Csima--MacLean in their stated versions;
the negative answer to Question~5.1 already follows from the results of
2006. The reduced-group back-and-forth theorem of Alvir, Csima and
MacLean, Ulm classification, Zippin
```

### 01-intro · `01-scott-complexity-abelian-p-groups/paper.tex` · section 1, second paragraph
OLD
```
rank conventions and for the non-$\Pi$ spectrum. Their abstract
existence argument is prior work, rather than a new conclusion here.

The simplest useful example is
```
NEW
```
rank conventions and for the non-$\Pi$ spectrum. Their abstract
existence argument is prior work, rather than a new conclusion here.

An earlier source for part of the answer is the work of Calvert,
Harizanov, Knight and Miller~\cite{CHKM} on index sets. For a computable
reduced abelian $p$-group of length $\omega M+N$ with $M,N<\omega$, their
Proposition~5.6 and Theorem~5.15 determine the exact level of the index
set, that is, of the set of indices of computable copies, within the
class of reduced groups of the same length. The cases are those of
Theorem~\ref{thm:reduced-classification}, and the upper bounds come from
Scott sentences. The additions here are the lengths from $\omega^2$ on,
lower bounds against arbitrary infinitary sentences at every infinite
length, and the results on pure $\Sigma$ complexity and on groups that
are not reduced.

The simplest useful example, contained in \cite[Lemma~5.12]{CHKM}, is
```

### 01-theorem1 · `01-scott-complexity-abelian-p-groups/paper.tex` · after Theorem 1
OLD
```
The terminal multiplicities are those of the bounded group
$G_{\omega\gamma}$, not the complete list of Ulm invariants of $G$.
```
NEW
```
For $\gamma<\omega$ and computable $G$ the rows correspond to the cases
of \cite[Theorem~5.15]{CHKM}, and the limit case to
\cite[Proposition~5.6]{CHKM}. There is one difference of convention. If
$H$ is cyclic, the index set is $\Pi^0_{2\gamma+1}$ within the class of
reduced groups of the same length, because the length is given in
advance; without that restriction a Scott sentence must also exclude
shorter groups, and the level is the $d\text{-}\Sigma_{2\gamma+1}$ of the
table.

The terminal multiplicities are those of the bounded group
$G_{\omega\gamma}$, not the complete list of Ulm invariants of $G$.
```

### 01-theorem2 · `01-scott-complexity-abelian-p-groups/paper.tex` · end of Theorem 2
OLD
```
multiplicities is \cite[Theorem~4.2]{ACM}; the proof below supplies
the remaining cases, including arbitrary finite summands above the
unique infinite multiplicity.
```
NEW
```
multiplicities is \cite[Theorem~4.2]{ACM}. All three cases can also be
read off from \cite[Lemmas~5.10, 5.12 and~5.14]{CHKM}, which give the
Scott sentences and, relative to every oracle, the hardness of the set of
copies. The proof below treats the remaining two cases directly,
including arbitrary finite summands above the unique infinite
multiplicity.
```

### 01-rank-gap · `01-scott-complexity-abelian-p-groups/paper.tex` · after the difference spectrum
OLD
```
every countable $\beta\geq1$. This supplies concrete examples for their
Question~1; their prior abstract existence result remains credited.
```
NEW
```
every countable $\beta\geq1$. This supplies concrete examples for their
Question~1; their prior abstract existence result remains credited.
For $\beta=1$, the case in which they ask for an explicit group, the
example $C_p\oplus C_{p^2}^{(\omega)}$ and its exact complexity are
contained in \cite[Lemma~5.12]{CHKM}.
```

### 01-answers-1 · `01-scott-complexity-abelian-p-groups/paper.tex` · section "Answers to the source questions"
OLD
```
Theorem~\ref{thm:reduced-classification} gives a negative answer to
\cite[Question~5.1]{ACM}. Infinite Ulm invariants below the terminal
```
NEW
```
The answer to \cite[Question~5.1]{ACM} is negative. This already follows
from \cite[Proposition~5.9]{CHKM}, whose proof gives a $\Pi_{2M+2}$ Scott
sentence for computable groups of length $\omega M+N$ with exactly one
infinite terminal multiplicity and no shorter terminal summand.
Theorem~\ref{thm:reduced-classification} shows the same at all countable
lengths and determines when the generic bound is optimal.
Infinite Ulm invariants below the terminal
```

### 01-answers-2 · `01-scott-complexity-abelian-p-groups/paper.tex` · same section
OLD
```
published restriction, while the successor realizations already lie in
the reduced subclass.
```
NEW
```
published restriction, while the successor realizations already lie in
the reduced subclass. For finite levels the corresponding index sets of
computable groups were shown to be complete at the levels
$d\text{-}\Sigma^0_{2M+1}$ and $d\text{-}\Sigma^0_{2M+2}$ in
\cite[Propositions~5.7 and~5.11]{CHKM}.
```

### 01-bibliography · `01-scott-complexity-abelian-p-groups/paper.tex` · bibliography
OLD
```
\bibitem{CT} F.~Calderoni and S.~Thomas,
```
NEW
```
\bibitem{CHKM} W.~Calvert, V.~S.~Harizanov, J.~F.~Knight and S.~Miller,
\emph{Index sets of computable structures},
Algebra and Logic 45(5) (2006), 306--325.
\url{https://doi.org/10.1007/s10469-006-0029-0}.
Numbers refer to arXiv:0803.3294v1.
\bibitem{CT} F.~Calderoni and S.~Thomas,
```

### 01-readme · `01-scott-complexity-abelian-p-groups/README.md` · third paragraph
OLD
```
This answers Questions 5.1 and 5.2 of Alvir–Csima–MacLean in arXiv:2407.06940v1, and supplies explicit rank-gap examples for Question 1 of Gonzalez–Rossegger–Turetsky, arXiv:2606.15205v2.
```
NEW
```
This answers Questions 5.1 and 5.2 of Alvir–Csima–MacLean in arXiv:2407.06940v1, and supplies explicit rank-gap examples for Question 1 of Gonzalez–Rossegger–Turetsky, arXiv:2606.15205v2. Part of this was known earlier: Calvert, Harizanov, Knight and Miller (*Index sets of computable structures*, Algebra and Logic 45 (2006), arXiv:0803.3294) found the same case distinction for the index sets of computable reduced groups of length below ω². The negative answer to Question 5.1 and the simplest rank-gap example already follow from their results. The paper adds the lengths from ω² on, lower bounds against arbitrary infinitary sentences at every infinite length, and the results on pure Sigma.
```

### 01-sources · `01-scott-complexity-abelian-p-groups/SOURCES.md` · table
OLD
```
| Alvir, Greenberg, Harrison-Trainor and Turetsky, *Scott complexity of countable structures*,
```
NEW
```
| Calvert, Harizanov, Knight and Miller, *Index sets of computable structures*, [Algebra and Logic 45 (2006)](https://doi.org/10.1007/s10469-006-0029-0), [arXiv:0803.3294v1](https://arxiv.org/abs/0803.3294v1) | Earlier work, not a premise. Section 5 gives the case distinction for index sets of computable reduced groups of length below ω²; Proposition 5.9 implies the negative answer to Question 5.1; Lemma 5.12 contains the first example. |
| Alvir, Greenberg, Harrison-Trainor and Turetsky, *Scott complexity of countable structures*,
```

### 01-provenance · `PROVENANCE.md` · item "Scott complexity"
OLD
```
- **Scott complexity:** credits Alvir–Csima–MacLean's reduced-group analysis,
```
NEW
```
- **Scott complexity:** credits the index-set classification of Calvert–Harizanov–Knight–Miller (2006) for computable reduced groups of length below ω², Alvir–Csima–MacLean's reduced-group analysis,
```

### 01-status · `01-scott-complexity-abelian-p-groups/paper.tex` · "Preparation and status"
OLD
```
published inputs; no independent human audit, formal verification, or
historical priority claim is asserted. No private notes, named project
```
NEW
```
published inputs; no independent human audit or historical priority claim
is asserted. Lean versions of the numbered statements are listed in the
formalization register of this repository. No private notes, named project
```

### 01-readme-status · `01-scott-complexity-abelian-p-groups/README.md` · last paragraph
OLD
```
This is a working manuscript assembled with AI assistance, without independent human review or a formal certificate. It is not a historical-priority claim.
```
NEW
```
This is a working manuscript assembled with AI assistance, without independent human review. The register [TARGETS.json](../formalization/TARGETS.json) lists its twelve numbered statements as checked in Lean. It is not a historical-priority claim.
```

## 2. Paper 03

### 03-abstract · `03-joint-embedding-finite-forests/paper.tex` · abstract
OLD
```
any two permitted forests have a permitted common extension? We answer
this question effectively by passing to comparability graphs, decomposing
```
NEW
```
any two permitted forests have a permitted common extension? For finite
graphs without an induced four-vertex path, Carter (2024) states the
decidability of the corresponding question, and the comparability graphs
of forests are of this kind. We give an independent decision proof
for forests by passing to comparability graphs, decomposing
```

### 03-intro · `03-joint-embedding-finite-forests/paper.tex` · section 1, second paragraph
OLD
```
binary representations of a graph when testing the ideal cover. Related
graph JEP decision questions were studied by Carter~\cite{Carter}; the
algorithm proved here uses the independent tree-language inputs stated
in Section~3.
```
NEW
```
binary representations of a graph when testing the ideal cover.

The corresponding question for graphs was studied earlier by
Carter~\cite{Carter}. His Corollary~1.5 states that there is an algorithm
which, given a finite set $\mathcal S$ of finite graphs containing the
four-vertex path $P_4$, decides whether the graphs without an induced
subgraph in $\mathcal S$ have JEP. By Lemma~\ref{lem:bridge} below, the
question for forests is the case in which $\mathcal S$ also contains the
four-cycle $C_4$. Thus the decidability in Theorem~\ref{thm:decision}
also follows from his corollary together with that lemma. The present
proof is independent of his work. It uses the tree-language inputs
stated in Section~3, and it does not cover the graph families that contain
$P_4$ but not $C_4$, which his corollary includes.
```

### 03-scope · `03-joint-embedding-finite-forests/paper.tex` · section "Countable realizations and scope"
OLD
```
Vaught ordinal. The present paper answers its finite-forest Question~2
by an effective criterion, and gives a direct structural answer for
antichain obstructions. It does not establish a model-counting theorem
```
NEW
```
Vaught ordinal. The present paper answers its finite-forest Question~2
by an effective criterion; the existence of such a criterion also follows
from \cite[Corollary~1.5]{Carter} and Lemma~\ref{lem:bridge}. An explicit
description of the forbidden families is given only for a single poset
antichain, that is, for bounded width.
The paper does not establish a model-counting theorem
```

### 03-bibliography · `03-joint-embedding-finite-forests/paper.tex` · bibliography
OLD
```
cographs and trees}, arXiv:2409.06127v1 (2024).
```
NEW
```
cographs and trees}, arXiv:2409.06127v1 (10 September 2024), Problem~1.1
and Corollary~1.5.
```

### 03-status · `03-joint-embedding-finite-forests/paper.tex` · "Preparation and status"
OLD
```
review; no implementation or formal verification of the full decision
algorithm is claimed. No historical priority
claim is made for those deductions. The repository contains the full
```
NEW
```
review. The decision algorithm and its correctness also have a Lean
formalization in the repository; no practical implementation is claimed.
No historical priority
claim is made for those deductions. The repository contains the full
```

### 03-readme-1 · `03-joint-embedding-finite-forests/README.md` · second paragraph
OLD
```
The proof here does not depend on Carter's graph corollary.
```
NEW
```
Carter, *On the joint embedding property for cographs and trees* (arXiv:2409.06127v1, 2024), Corollary 1.5, states an algorithm for finite sets of forbidden graphs that contain the four-vertex path; with the comparability-graph lemma of this paper, the decidability for forests also follows from it. The proof here is independent of that corollary.
```

### 03-readme-2 · `03-joint-embedding-finite-forests/README.md` · last paragraph
OLD
```
This is an AI-assisted working manuscript with hand proofs. The full decision algorithm has not been implemented or formalized; independent human review and historical priority checks remain outstanding.
```
NEW
```
This is an AI-assisted working manuscript with hand proofs. The decision algorithm and its correctness are formalized in Lean: `forestDecisionExact` in `formalization/LogicLineages/ModelsAlgebra/Forests/RankedIdealForestDecisionStatementChecks.lean`, recorded on 31 October 2026. No practical implementation is provided. Independent human review remains outstanding.
```

### 03-sources-1 · `03-joint-embedding-finite-forests/SOURCES.md` · table
OLD
```
| Related graph JEP work. No theorem from this preprint is a premise of the present decision proof. The separate source-repair notes explain the containment issue. |
```
NEW
```
| Corollary 1.5 states the decidability for finite sets of forbidden graphs containing the four-vertex path. With the comparability-graph lemma it also gives the decidability for forests. No theorem from this preprint is a premise of the present decision proof. |
```

### 03-sources-2 · `03-joint-embedding-finite-forests/SOURCES.md` · last paragraph
OLD
```
The repaired mathematical algorithm is not claimed to be an implementation or a Lean result. Bounded controls
```
NEW
```
The algorithm has a Lean formalization (`forestDecisionExact`, see the README) but no practical implementation. Bounded controls
```

### 03-verification · `03-joint-embedding-finite-forests/VERIFICATION.md` · last paragraph
OLD
```
The full decision algorithm has not been implemented or formalized. These records do not constitute independent human review or a priority search. Existing Lean component results retain their separately recorded scope; this repair adds no kernel-checked target.
```
NEW
```
These records of 30 October concern the manuscript and do not constitute independent human review. The decision algorithm was formalized in Lean afterwards (31 October 2026, `forestDecisionExact`); its record is `formalization/verification/repair-2026-10-31/RankedIdealForestDecisionStatementChecks.json`. It has no practical implementation.
```

### 03-provenance · `PROVENANCE.md` · item "Finite forests"
OLD
```
- **Finite forests:** Carter supplies the general graph JEP algorithm. The manuscript proves the exact order/graph transfer and the explicit width classification; it does not claim an independent implementation of Carter's algorithm.
```
NEW
```
- **Finite forests:** Carter (arXiv:2409.06127v1, Corollary 1.5) states a decision algorithm for finite sets of forbidden graphs containing the four-vertex path; with the order/graph transfer it also gives the decidability for forests. The manuscript proves that transfer, an independent decision procedure from published tree-ideal and Parikh theorems, and the explicit width classification.
```

## 2a. Papers 02, 13 and 16 (from `PRIORITY-2.md`)

Smaller, and separable from the rest. For 13 see the remark in `PRIORITY-2.md` first: the paper contradicts a printed theorem.

### 02-abstract · `02-exponential-comparison/paper.tex` · abstract
OLD
```
are $\Pi^0_1$-complete already at exponential depth two. In contrast,
extensional equality is decidable with any finite number of independent
variables, and universal comparison is decidable with one independent
variable at arbitrary finite depth. The proofs give an existential
```
NEW
```
are $\Pi^0_1$-complete already at exponential depth two. In contrast,
extensional equality is decidable with any finite number of independent
variables, a special case of a theorem of Macintyre for which we give
explicit normal forms, and universal comparison is decidable with one
independent variable at arbitrary finite depth. The proofs give an existential
```

### 02-intro · `02-exponential-comparison/paper.tex` · after the three conclusions
OLD
```
The number of variables in the undecidability reduction grows with the
input. We do not establish a smallest fixed number of variables at which
```
NEW
```
Conclusion~(2) is not new as a decidability statement. For all terms built
from $1$ and variables by addition, multiplication and exponentiation
over the positive integers, Richardson~\cite{Richardson} proved that
identity is decidable in one variable, and Macintyre~\cite{Macintyre} in
several. Since $2^f g=(1+1)^f\cdot g$, the terms considered here are among
them. The normal form and the computation of a separating tuple below are
given for this fragment. For one variable, Levitz~\cite{Levitz} studied
the order of eventual dominance on a class of functions which contains
$\mathcal F_1$; conclusion~(3) concerns the inequality at every input.

The number of variables in the undecidability reduction grows with the
input. We do not establish a smallest fixed number of variables at which
```

### 02-bibliography · `02-exponential-comparison/paper.tex` · bibliography
OLD
```
\bibitem{Matiyasevich} Y.~V.~Matiyasevich,
```
NEW
```
\bibitem{Richardson} D.~Richardson, \emph{Solution of the identity
problem for integral exponential functions}, Zeitschrift f\"ur
mathematische Logik und Grundlagen der Mathematik 15 (1969), 333--340.
\bibitem{Macintyre} A.~Macintyre, \emph{The laws of exponentiation}, in
Model Theory and Arithmetic, Lecture Notes in Mathematics 890,
Springer, 1981, 185--197.
\bibitem{Levitz} H.~Levitz, \emph{An ordered set of arithmetic functions
representing the least $\varepsilon$-number}, Zeitschrift f\"ur
mathematische Logik und Grundlagen der Mathematik 21 (1975), 115--120.
\bibitem{Matiyasevich} Y.~V.~Matiyasevich,
```

### 13-intro · `13-reinforcement-learning-transformations/paper.tex` · section 1
OLD
```
We give a complete classification for the four standard frameworks
in version~5 of their paper. A previous counterexample note
\cite{Counterexample} supplies one positive instance contradicting the
claimed deterministic-to-stochastic obstruction. Here a single positive
construction decides every positive case, and a separate obstruction
decides every remaining case. Both arguments are included in full.
```
NEW
```
We classify the pairs of the four standard frameworks in version~5 of
their paper. In \cite[Theorem~2]{AP} the twelve pairs of distinct
frameworks are answered, five positively. In the notation of
Definition~\ref{def:four} the five are
$F_{DS}\to F_{DD}$, $F_{DS}\to F_{SD}$, $F_{DS}\to F_{SS}$,
$F_{DD}\to F_{SD}$ and $F_{SS}\to F_{SD}$. The classification below, for
the definition as printed, has these five and three more:
$F_{DD}\to F_{DS}$, $F_{DD}\to F_{SS}$ and $F_{SD}\to F_{SS}$. The
difference is whether one agent is also compared across two environments,
which the printed faithfulness condition does not require; the stronger
condition is discussed at the end. The nonexistence of a transformation
$F_{SS}\to F_{DD}$, by mixing agents, is due to
\cite[Theorem~4]{AP}. An earlier note \cite{Counterexample} contains one
of the additional positive cases. Here a single positive
construction decides every positive case, and a separate obstruction
decides every remaining case. Both arguments are included in full.
```

### 16-intro · `16-persistent-marking-termination-ordering/paper.tex` · introduction, second paragraph
OLD
```
The ordering is inspired by the marked recursive comparisons and numbered
computability argument developed by Kop \cite[Chapter~5]{kop}. We specify
```
NEW
```
Path orderings for typed lambda terms that orient the recursion rules of
T are known: the higher-order recursive path ordering of Jouannaud and
Rubio \cite{horpo} and the computability path ordering of Blanqui,
Jouannaud and Rubio \cite{cpo}. Neither relation is transitive
\cite[Section~5.3]{cpo}. The aim here is one transitive and decidable
relation together with its exact ordinal height.

The ordering is inspired by the marked recursive comparisons and numbered
computability argument developed by Kop \cite[Chapter~5]{kop}. We specify
```

### 16-bibliography · `16-persistent-marking-termination-ordering/references.bib` · new entries
OLD
```
@phdthesis{kop,
```
NEW
```
@article{horpo,
  author = {Jouannaud, Jean-Pierre and Rubio, Albert},
  title = {Polymorphic Higher-Order Recursive Path Orderings},
  journal = {Journal of the ACM},
  volume = {54}, number = {1}, pages = {1--48}, year = {2007},
  doi = {10.1145/1206035.1206037}
}
@article{cpo,
  author = {Blanqui, Fr{\'e}d{\'e}ric and Jouannaud, Jean-Pierre
            and Rubio, Albert},
  title = {The Computability Path Ordering},
  journal = {Logical Methods in Computer Science},
  volume = {11}, number = {4:3}, year = {2015},
  doi = {10.2168/LMCS-11(4:3)2015}
}
@phdthesis{kop,
```

## 3. Reasons and checks

### 3.1 The three short arguments for paper 01, checked again on the text of the source [hand]

"Within K" in CHKM (Definition 1.2): I(A) is Γ within K if I(A) = R ∩ I(K) with R in Γ; complete within K means that every S in Γ is reduced to I(A) by a computable sequence of groups **in K**. So hardness within K is also hardness outright, but an upper bound within K is not yet a Scott sentence.

1. **Question 5.1, negative.** Only an upper bound is needed. The statement of Proposition 5.9 gives it for the index set within K only; the **proof** gives a Scott sentence outright, since its conjunction contains "abelian p-group", G_{ωM} ≅ C and the invariants below ωM. The proof has a slip: it speaks of a computable d-c.e. Scott sentence for C, where Lemma 5.10 gives a Π₂ one. The slip does no harm. For the example (length ω+1, all invariants infinite, G_ω = C_p^(ω)) I checked the sentence directly: "every u_n is infinite" is Π₃; "px = 0 on G_ω" is Π₃; "G_ω is infinite" is a conjunction of Σ₃ sentences; together Π₄, and Ulm's theorem makes it a Scott sentence. The bound of Alvir–Csima–MacLean for this group is Π₅. No relativization is used, and the group need not be computable. **Holds.**
2. **C_p ⊕ C_{p²}^(ω) is exactly d-Σ₂.** Lemma 5.12 with N = 2, k = 1, m = 0. Part 1 is an outright Scott sentence. Part 2 is stated "for any X", so the step to arbitrary sentences is covered: a Π₂ (or Σ₂) Scott sentence is computable in some X, the sequence (C_n) is X-computable, and every d-Σ₂(X) set would be Π₂(X) (or Σ₂(X)). All C_n have length N, which only strengthens the hardness. A d-Σ₂ sentence is Σ₃, so the parameterized rank is at most 1; without a Σ₂ sentence it is not 0; without a Π₂ sentence the other rank exceeds 1 (definitions: Gonzalez–Rossegger–Turetsky, section 2). **Holds.**
3. **d-Σ levels for M ≥ 1.** Propositions 5.7 (2) and 5.11 are proved for computable A and sets without an oracle. They exclude simpler *computable* Scott sentences, not all infinitary ones. Relativizing Theorem 5.5 to X should give the rest, but it is not printed, so the proposed text claims only the index sets. **Holds in this weaker form**, which is the form of PRIORITY.md.
4. **Fixed length.** It matters in one row only: H cyclic (Prop. 5.7 (1)), Π_{2M+1} for fixed length and d-Σ_{2M+1} otherwise. Paper 01 has no fixed length, so its value is the second. The text after Theorem 1 says so.
5. **Finite length (Theorem 2 of paper 01).** Lemmas 5.10, 5.12 and 5.14 all have an outright Scott sentence and hardness for any X. So all three cases, the one credited to Alvir–Csima–MacLean included, are already there. This goes further than PRIORITY.md said and is in the proposed text (01-theorem2).

### 3.2 Paper 03: is the algorithm formalized?

Yes, twice, and the README is out of date.
- In the papers repository, on public `main`: `forestDecisionExact`, for the algorithm of the paper itself (ideal cover, cotree automata, Presburger inclusion), with a total Boolean function on finite codes and the class of forests exactly as in the paper. The record names the three standard axioms. The register `formalization/TARGETS.json` has all 11 numbered statements of paper 03 as checked. The README sentence is from 30 October, the Lean proof was recorded on 31 October.
- In logic-lineages, a private repository: `iii34_uniform_decidable`, another algorithm, on codes of finite orders; this is what the register there means by III-34.

I read the two statements and the definitions they use, and did not rebuild either. "Not implemented" remains true in the sense of a usable program.

The same kind of sentence is out of date in paper 01: the register lists all 12 statements as checked. I read the statement for Theorem 1 (`reducedScottFullSource`); it has all rows of the table. The two status passages (01-status, 01-readme-status) can be left out without harm to the credits.

### 3.3 When the texts are applied

A trial on a copy: all 30 passages found once. Papers 01, 02, 03 and 13 build without undefined references or overfull lines (01: 16 pages instead of 15; 02: 9; 03: 9; 13: 8). Paper 16 builds with 29 pages and the two overfull lines that its record already names. In the repository the PDFs, `VERIFICATION.json`, the page counts in `VERIFICATION.md`, the dates on the title pages and `SHA256SUMS` must be renewed with them.
