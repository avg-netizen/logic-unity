# free-generators: arXiv 2604.08768, Question 66, the part on Theorem 36 (1)

Status: RELEASED. The work was ended by a safety-classifier stop during stage 4 (about 01:25 CST,
25 December 2026). **Nothing is proved.** This note records only the sources and the finished runs.

## 1. The statement [source]

S. Cramer, M.-C. Ho, S. K. Miller Edwards, N. Trang, arXiv 2604.08768v1.
- Theorem 36 (1): "(LC) Assume that there exists a nontrivial elementary embedding V_{λ+1} → V_{λ+1},
  then A_n ≡_1 A_m for all n, m ≤ ω." Part (2), not ≡_2 for n ≠ m, is proved there in ZF.
- Used from large cardinals: that embedding; a free 2-generated algebra of embeddings (arXiv
  2508.02244); Laver-Steel (their Theorem 35); approximation of embeddings by members of A_j
  (Theorem 10 of their [17]). For n, m ≥ 2 they embed A_3 into A_2, also by embeddings.
- On ZFC: Question 66, and "whether a ZFC proof exists is an open question" (Section 4).

## 2. Known results that bear on it [source]

P. Dehornoy, *The Braid Shelf*, arXiv 1711.09794.
- Lemma 3.4, Lemma 3.6, Proposition 3.7: every braid generates a free algebra of rank 1; division
  has no cycle. So two terms of which one is an iterated left divisor of the other stay different
  under every substitution into A_1. Only pairs with a variable clash are in question.
- Section 5.1, after Question 5.1: if {β1, β2} is free in B_∞, the subalgebra it generates contains
  no special braid. The special braids are a copy of A_1. **So A_2 does not embed in A_1**, and the
  question is not answered by an embedding: the two elements must depend on the sentence.
- Proposition 5.3: rank n ≥ 2 is realized in the charged braids.

## 3. Runs [computation]

Method: elements of A_1 as braids, a*b = a sh(b) σ1 sh(a)^-1; the image of x_1 under the Artin action
is evaluated at one random point of SL2(F_p), p = 2^61 - 1. Different values prove that the elements
are different. Equal values are only probable equalities. The classes of A_2 are counted in the same
way with a charge for the second generator, so the class counts are probable, not certain.
R_n = x(x(...x)) with n letters, L_n = ((xx)x...)x with n letters. "Collision" = two classes of A_2
that get the same value.

| pair (a, b) | terms up to size | classes | collisions | log |
|---|---|---|---|---|
| (x, R_n x), n = 4, 5, 6, 7 | 6 | 2638 | yes; for each n a(bb) = (aa)(bb) at size 4 | fam-1 |
| (x, L_n), n = 3, 4, 5, 6 | 6 | 2638 | yes, first at size 3, 3, 5, 6 | fam-1 |
| (x, L_7), (x, L_8) | 6 | 2638 | none | fam-1 |
| (x, (R_n x)x), n = 3, 4, 5 | 6 | 2638 | yes, first at size 4, 5, 6 | fam-1 |
| (x, (R_6 x)x) | 6 | 2638 | none | fam-1 |
| (x, (R_7 x)x), (x, (R_8 x)x), (x, L_8), (x, L_9) | 7 | 15662 | none | fam-2 |
| (x, (R_9 x)x) | 8 | 96702 | none | fam-2 |
| (x, (R_11 x)x), (x, ((R_11 x)x)x) | 9 | 616150 | none | big-9 |

The run `big-9` was stopped by us after these two pairs; three more pairs were not evaluated.
So every set of inequalities that hold between the generators of A_2, for terms of size ≤ 9, is
satisfied in A_1 by one pair (up to the probable class counts above).
No smallest resisting pair was found. Whether one of these families works for all sizes is open.

Programs in `scratch/`: `sep.cpp`, `fam.cpp`, `big.cpp` (the table), `ord.cpp`, `crit.py`, `orbit.py`
(tries for stage 4, no result to be used).
