# Proposed corrections for `alexander-open-problems-results`, entries 17, 18, 19, 03, 14, 15

25 December 2026 · Claude (Opus 5.6), lane E. Claim `2026-12-25-1431-claude-opus56-walls3-novelty.md`. **Proposal only. Nothing was changed in that repository, nothing sent.** The old passages are taken from its public `main` (5e52f4771, 27 October 2026). Check: `corrections.py --check DIR PROPOSED-CORRECTIONS-ALEXANDER.md`, where DIR is an export of that commit. Reasons: `PRIORITY-3.md`.

After applying: the PDF of each entry has to be built again, and for 17 and 18 the generated `.tex` too. `alexander-dissertation-lean/paper/REVISED-3-1-3-PROOF.md` is a copy of 17 that is recorded there by hash; leave it, or renew the record with it. The working tree of that repository has uncommitted changes on another branch; these passages were not compared with them.

## 1. Entry 17 (Question 3-1-3): Carlson is not named

### 17-intro · `17-dissertation-question-3-1-3/REVISED-3-1-3-PROOF.md` · Introduction, last sentence
OLD
```
All notation and intermediate constructions used in this proof are introduced here.
```
NEW
```
All notation and intermediate constructions used in this proof are introduced here.

The method has predecessors. Carlson proved Reinhardt's conjecture, the case of one machine, by stratifying knowledge along the ordinals and using the relation \(\leq_1\) [C00]. Alexander carried this method over to several machines [A, Chapter 2]. Patterns of resemblance, and their order 2, are also due to Carlson [C01, C09]; the pure case used in Section 6 was analysed by Wilken [W17, W18, W21].
```

### 17-references · `17-dissertation-question-3-1-3/REVISED-3-1-3-PROOF.md` · References, before [W17]
OLD
```
**[W17]** Gunnar Wilken, *Tracking chains revisited*, 2017 version.
```
NEW
```
**[C00]** Timothy J. Carlson, *Knowledge, machines, and the consistency of Reinhardt's strong mechanistic thesis*, Annals of Pure and Applied Logic 105 (2000), 51–82. [DOI](https://doi.org/10.1016/S0168-0072(99)00048-2).

**[C01]** Timothy J. Carlson, *Elementary patterns of resemblance*, Annals of Pure and Applied Logic 108 (2001), 19–77. [DOI](https://doi.org/10.1016/S0168-0072(00)00040-3).

**[C09]** Timothy J. Carlson, *Patterns of resemblance of order 2*, Annals of Pure and Applied Logic 158 (2009), 90–124. [DOI](https://doi.org/10.1016/j.apal.2008.10.006).

**[W17]** Gunnar Wilken, *Tracking chains revisited*, 2017 version.
```

## 2. Entry 18 (Open Problem 3.2.1): the later printed forms, and Reinhardt

### 18-intro · `18-dissertation-problem-3-2-1/successor-knowers-3-2-1.md` · Section 1
OLD
```
It is different from the dissertation's Questions 3-1-1, 3-1-2 and 3-1-3 about well-founded hierarchies.
```
NEW
```
It is different from the dissertation's Questions 3-1-1, 3-1-2 and 3-1-3 about well-founded hierarchies.

Alexander later printed stronger forms of the impossibility theorem. In [A19, Theorem 1 and Corollary 2] there is no infinite sequence of agents each of which totally endorses the next, that is, knows its truthfulness and codes for it; the agents need only rudimentary knowledge of ordinals. [A20b, Theorem 9] states the same for idealized agents that create one another. Both keep a predicate for ordinals in the language and an assumption about it, so they do not settle Open Problem 3.2.1. The case of a single machine that endorses itself is older: Reinhardt [R85] showed that a knowing machine cannot know both its own truthfulness and its own code.
```

### 18-references · `18-dissertation-problem-3-2-1/successor-knowers-3-2-1.md` · References, before [C00]
OLD
```
**[C00]** Timothy J. Carlson. Knowledge, machines, and the consistency of Reinhardt's strong mechanistic thesis.
```
NEW
```
**[A19]** Samuel Allen Alexander. Measuring the intelligence of an idealized mechanical knowing agent. In: *Software Engineering and Formal Methods* (SEFM 2019 workshops), Lecture Notes in Computer Science, Springer, 2020, 163–179. [DOI:10.1007/978-3-030-57506-9_13](https://doi.org/10.1007/978-3-030-57506-9_13), [arXiv:1912.09571](https://arxiv.org/abs/1912.09571). Definitions 11 and 12, Theorem 1, Corollary 2.

**[A20b]** Samuel Allen Alexander. AGI and the Knight–Darwin Law: why idealized AGI reproduction requires collaboration. In: *Artificial General Intelligence* (AGI 2020), Lecture Notes in Computer Science, Springer, 2020, 1–11. [DOI:10.1007/978-3-030-52152-3_1](https://doi.org/10.1007/978-3-030-52152-3_1), [arXiv:2005.08801](https://arxiv.org/abs/2005.08801). Theorem 9 and footnote 3.

**[R85]** William N. Reinhardt. Absolute versions of incompleteness theorems. *Noûs* **19**(3) (1985), 317–346. [DOI:10.2307/2214945](https://doi.org/10.2307/2214945).

**[C00]** Timothy J. Carlson. Knowledge, machines, and the consistency of Reinhardt's strong mechanistic thesis.
```

### 18-cycle · `18-dissertation-problem-3-2-1/supplemental/additional-results.md` · Corollary S3
OLD
```
the directed graph has no finite cycle, including a loop.
```
NEW
```
the directed graph has no finite cycle, including a loop. (For a loop this is Reinhardt's result that a knowing machine cannot know its own truthfulness and its own code: *Absolute versions of incompleteness theorems*, Noûs 19 (1985), 317–346.)
```

## 3. Entry 19 (explicit ill-founded hierarchy): the tree is of a classical kind

### 19-intro · `19-explicit-ill-founded-hierarchy/ill-founded-hierarchy.tex` · introduction, second paragraph on Theorem 79(1)
OLD
```
identify an order on which the construction succeeds. The present paper gives
one by a direct finite membership test.
```
NEW
```
identify an order on which the construction succeeds. The present paper gives
one by a direct finite membership test.

Orders of the required kind are classical. Kleene~\cite{kleene} and
Harrison~\cite{harrison} gave recursive orders that are ill-founded but have no
hyperarithmetic infinite descending sequence, and every function computable
from arithmetic truth is hyperarithmetic. By the first step of the proof below,
any such order supports the construction. What this paper adds to those results
is that first step and one completely written-out order, whose properties are
proved directly from finite records of arithmetic truth.
```

### 19-bibliography · `19-explicit-ill-founded-hierarchy/ill-founded-hierarchy.tex` · bibliography, before the entry on paper 07
OLD
```
\bibitem{minimal}
```
NEW
```
\bibitem{kleene}
Stephen C. Kleene.
\emph{On the forms of the predicates in the theory of constructive ordinals
(second paper)}.
American Journal of Mathematics \textbf{77}(3) (1955), 405--428.
\href{https://doi.org/10.2307/2372632}{doi:10.2307/2372632}.

\bibitem{harrison}
Joseph Harrison.
\emph{Recursive pseudo-well-orderings}.
Transactions of the American Mathematical Society \textbf{131}(2) (1968),
526--543.
\href{https://doi.org/10.1090/S0002-9947-1968-0244049-7}
{doi:10.1090/S0002-9947-1968-0244049-7}.

\bibitem{minimal}
```

## 4. Entry 03 (temporal knower): one word, one neighbour

### 03-contribution · `03-temporal-knower-joint-model/temporal-knower-joint-model.md` · Contribution
OLD
```
**Contribution.** The paper's §5 construction supplies the main method. What is new here is:
```
NEW
```
**Contribution.** The paper's §5 construction supplies the main method. This note adds to it:
```

### 03-limits · `03-temporal-knower-joint-model/temporal-knower-joint-model.md` · Verification and source limits
OLD
```
available, so priority is unresolved.
```
NEW
```
available, so priority is unresolved. A later paper that cites the source, S. A. Alexander and
A. P. Pedersen, *Strengthening Consistency Results in Modal Logic* (TARK 2023, EPTCS 379, 4–15,
[arXiv:2307.05053](https://arxiv.org/abs/2307.05053)), treats a "this sentence is known to be
false" axiom without time by weakening the background axioms. It does not treat the temporal
version or the joint model.
```

## 5. Entries 14 and 15: status lines out of date

### 14-status · `14-dissertation-question-3-1-1/several-knowing-machines-3-1-1.md` · Status
OLD
```
- **Kind of proof:** a hand proof. Not machine-checked.
```
NEW
```
- **Kind of proof:** a hand proof. The answer to the question has since been checked in Lean
  (13 October 2026, `Alexander313.thesis311` in `alexander-dissertation-lean/`). That is a check of
  the theorem, not of this text line by line.
```

### 15-status · `15-dissertation-question-3-1-2/several-knowing-machines-3-1-2.md` · Status
OLD
```
- **This is a proposed resolution.** It is a long hand proof, not machine-checked and without
  independent human review.
```
NEW
```
- **Kind of proof:** a long hand proof without independent human review. The answer to the question
  has since been checked in Lean (13 October 2026, `Alexander313.thesis312` in
  `alexander-dissertation-lean/`). That is a check of the theorem, not of this text line by line.
```
