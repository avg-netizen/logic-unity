# Region U, fifteenth climb: how far up the tower for depth n (lane F, 26 December 2026)

Order 1 over the order alone. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean]; [hand], without a second reader; [literature]; [computed].

The tower is t(0) = 0, t(1) = 1, t(2) = ω, t(3) = ω^ω, … M(a) is (0, ω^a) with < and ≤₁. Let c(n) be the least place from which the type of depth n of M(a) is constant, and **s(n) the least step j such that t(j) ≥ c(n)**; this is the first step at which the check of `NOTE-4.md`, section 3a, succeeds.

**Answer.** Far more than one step for each quantifier, and more than doubling: **s(n) is itself a tower of exponentials whose height grows linearly with n.**

| | Bound | Grade |
|---|---|---|
| simple lower bound | s(n) ≥ 2ⁿ − 1 | Lean (`lower`; with sets `lower_monadic`) |
| upper bound | s(n) ≤ N², N the number of types of depth n | Lean (`upper`) |
| N | at most a tower of n twos with a quadratic polynomial in n on top | hand, from `Tp` |
| better lower bound | s(n) ≥ T(h) − O(1) with h = n/2 − O(log n), T(1) = 2, T(j + 1) = 2^T(j) | hand |

Module `RoadFoothillsSteps`. `upper` holds for every `Cong`, so for sets, too.

## 1. The simple lower bound [Lean]

A point that reaches a later point has a last exponent one step higher: if x reaches y > x, then ω^(e(y)) ≤ e(x) (`chain_step`). So there is a chain of L points below ω^a, each reaching the next, exactly if a > t(L − 1).

With n quantifiers one can say that there is a chain of 2ⁿ − 1 points: *there is a middle point, and before it and after it there are chains of 2^(n−1) − 1 points* (`Dy`). As in linear orders, one quantifier doubles the length. This sentence is false in M(a) for a ≤ t(2ⁿ − 2), and true for all larger a (`chain_down`, `chain_up`). So the check fails at each step j ≤ 2ⁿ − 2.

*Test with the table of `NOTE-4.md`.* Depth 1: true from a = 1 on; the table says constant from 1. Depth 2: a chain of 3 points, true from a = ω + 1 on; the table says constant from **ω + 1**. So in both cases the chain sentence gives the exact value. Depth 3: a chain of 7 points, true only for a > t(6), a tower of five ω. The entry "last change seen at ω·4 + 1" is only the place where the program ran out of memory; **the true c(3) is above ω^(ω^(ω^(ω^ω))).** No run along the exponents could have reached it.

## 2. The upper bound [Lean]

Let m(a) be the type of M(a), and N the number of types.

1. *m never returns to an earlier value* (`new_value`). If m(a) = m(b) for a < c < b, all types between divide each other from the left, and then all values of successors are the same (`next_eq`, the algebra of `steady`).
2. *Between two changes* (`closed_up`). Let m have the value p from c on. Let U(r) be the set of the types of the reaches A(x) for c ≤ x < t, t the (r + 1)-th step above c. If U(r + 1) = U(r), this set is closed under s, u ↦ p·R(s)·u, so the check at c succeeds, and p stays for ever. Otherwise U grows, at most N times. So a change comes within N + 1 steps of the tower, or never.

So there are fewer than N changes, each at most N + 1 steps above the one before: the check succeeds at each step j ≥ N². This answers "how high can one change lie above the one before": at most N + 1 steps.

**What this gives for the procedure.** `NOTE-4.md` said that the number of steps is not bounded by the proof. Now it is: N² steps are enough, and N has a computable bound.

## 3. A chain can carry any word, so the number of steps is a tower [lemma and translation Lean, the rest hand]

*The grades of each part are in section 3a (sixteenth climb, module `RoadFoothillsWords`).*

> **Lemma.** Let b₁, …, b_{L−1} be natural numbers. Put e_L = 0, e_i = ω^(e_{i+1}) + b_i, x₁ = ω^(e₁), x_{i+1} = x_i + ω^(e_{i+1}). Then the points ≤ x_L that reach x_L are exactly x₁, …, x_L, and x_i reaches exactly b_i points further than x_{i+1}. Also e₁ < t(L). [Lean: `only`, `reach`, `ee_tower`]

*Proof.* ρ(ω^l + b) = ω^l + ρ(l) + b for finite b, l < ε₀. So x_i reaches x_i + ω^(e_{i+1}) + ρ(e_{i+1}) + b_i, which is the reach of x_{i+1} and b_i points more. By `closedM`, a point strictly between x_i and x_{i+1}, or before x₁, does not reach x_{i+1}, or x₁. ∎ (`scratch/words.py`: the reaches are right for all 120 words with L ≤ 5, b_i < 3 [computed].)

For a point v let C(v) be the set of the points ≤ v that reach v. It is a finite linear order. Give its points letters: x has the letter b if x reaches exactly b points further than its successor in C(v). For b ≤ B this needs depth log₂ B + O(1). **So every first-order sentence about finite words can be translated into a sentence "there is v such that C(v) …", and every word occurs** [Lean: `translation`, `exists_enc`]. A sentence whose shortest word has length L becomes true only above t(L − O(1)), and stays true.

> **Theorem.** For each h there is a sentence of depth 2h + O(log h) about words, whose shortest word has length ≥ T(h − 1).

*Proof* (known method, after Stockmeyer 1974). Letters 0, 1, m₁, …, m_h. *Numbers of level 1*: m₁ and one bit. *Level j + 1*: m_{j+1}, then all numbers of level j in their order, each with one bit before it; these bits are the binary digits. So level j has T(j) numbers. "Two numbers of level j + 1 are equal": for each part of the first there is an equal part of the second with the same bit. This costs two quantifiers for each level. "Successor", "all digits 0", "all digits 1" cost O(1) more. The sentence says: the word begins with m_h, and in each block of level j + 1 the first part is 0, the last one is the greatest number, and neighbours are successors. By induction on j each block then contains all numbers of the level below. So the word has at least T(h − 1) letters, and such words exist. ∎

With 2h + O(log h) = n this is the lower bound of the table. Both bounds are towers of exponentials; the heights are n/2 − O(log n) and n + O(log* n). I have not tried to close the gap.

> **Corollary** [hand; literature as above]. The first-order theory of (ε₀, <, ≤₁) is decidable, but no procedure decides it in time bounded by a tower of exponentials of fixed height.

*Proof.* The satisfiability of first-order sentences on finite words has no such procedure, and it is translated by the lemma. ∎ So the certificate cannot be replaced by something quick. What makes the theory hard is the long chains, not the ordinals.

## 3a. Which part of "not elementary" is Lean (sixteenth climb)

| Step | Grade |
|---|---|
| The points ≤ x_L that reach x_L are exactly x₁, …, x_L; x_i reaches exactly b_i points further than x_{i+1}; the exponents are below t(L) | Lean (`only`, `reach`, `ee_tower`) |
| Every finite word over ℕ is carried by some v < ε₀ | Lean (`exists_enc`) |
| Conversely, for each v < ε₀ the points before v that reach v are finitely many, and they carry a word if no letter is above B | Lean (`finite_chain`, `word_of`) |
| **A first-order sentence φ is true in some finite word with letters ≤ B iff `star B φ` is true in (ε₀, <, ≤₁)** | Lean (`translation`) |
| `star B φ` can be written down quickly from φ: linear in the length of φ, up to the writing of variables, for fixed B and letters ≤ B; its depth is at most the depth of φ plus B + O(1) | hand, by reading off the recursion `tr`; Lean only has that it is a function defined by recursion |
| Whether a first-order sentence is true in some finite word is not decidable in elementary time, for a fixed finite alphabet | literature: Stockmeyer 1974, Fact 5.1, with one short step by hand; section 3b |
| So the first-order theory of (ε₀, <, ≤₁) is not elementary | follows from the two lines above; no complexity theory in Lean |
| The theory is decidable | the finite check is Lean (`RoadFoothillsMonadic.certificate`); that its data can be computed is hand (`NOTE-4.md`, section 3a) |
| The sentence of depth 2h + O(log h) with shortest word ≥ T(h − 1), and with it the better lower bound of the table | hand; not used for the corollary |

Details of the Lean statement. The word has the letters of the points *before* v, so v itself has no letter, and the empty word is allowed. The formulas on words have <, = and "the letter at x is c"; the signs of `WF` are `lt`, `eq`, `let'`, `neg`, `and`, `ex`. `star B φ` says: there is v such that no point of its chain reaches more than B points further than the next one, and φ holds with its quantifiers restricted to the chain. The letter c is said by counting, with c + 2 quantifiers; section 3 says how to do it with log₂ c + O(1), which is by hand and matters only for the constants. The Lean theorem is stated for every relation R that satisfies the definition of ≤₁ over the order alone (`ResP`).

## 3b. The source for "not elementary"

L. J. Stockmeyer, *The Complexity of Decision Problems in Automata Theory and Logic*, thesis, MIT 1974 (https://people.csail.mit.edu/meyer/Stockmeyer-thesis.pdf). Read: chapter 5 up to Theorem 5.7 without the proofs of Lemmas 5.4 and 5.5, and the statement of Theorem 4.27 with the beginning of its proof. Not read: the rest of that proof and Lemma 4.26, on which the lower bound rests. Page numbers are the printed ones. A star-free expression is built from 0 and 1 with union, product and complement; NE(star-free) is the set of those whose language is not empty.

- *Fact 5.1, p. 162* (from Theorem 4.27, p. 108): "For all rational b > 3, NE(star-free) ∉ NSPACE(g(⌈log_b n⌉, 0)). In particular, NE(star-free) is not elementary-recursive."
- *Theorem 5.2, p. 165*: "(1) NE(star-free) ≤ SAT(N, <). (2) Therefore SAT(N, <) is not elementary-recursive" (≤ is his reduction in polynomial time and linear space). SAT(N, <) is the set of the first-order sentences in < and *one* set P that are true in (N, <, P) for some P ⊆ N. He says that (2) was obtained independently by Robertson. *Theorem 5.6* has the same for every infinite linear order, *Theorem 5.7* for the first-order theory of linear order without P.

**So the thesis speaks of infinite orders with one predicate, not of finite words.** The step to finite words is short [hand]. For each E he gives a formula F_E(x, y) with: F_E(i, j) is true iff i ≤ j and P(i)P(i + 1)…P(j − 1) is in L(E) (p. 165). By induction F_E(x, y) implies x ≤ y, so the points z that it asks for (in products, and in "y = x + 1") lie between x and y. So it means the same in a finite word that contains x and y. Hence L(E) is not empty iff ∃x ∃y F_E(x, y) is true in some finite word over {0, 1}: take a word of L(E) and one more letter behind it. So truth in some finite word is not elementary, **already for two letters, that is, B = 1 in `translation`**, and with three variables, as he remarks for F_E (p. 166).

*Who states it for finite words.* For example Brihaye, Pinchinat and Terefenko, arXiv 2312.00458, in the part on FO[<] on finite words: "The satisfiability problem for FO[<] is non-elementary", called folklore, with reference to this thesis and to Meyer's paper on the weak monadic theory of successor.

## 4. What could be wrong

Sections 1 and 2 are Lean, and in section 3 the lemma and the translation. In the theorem of section 3 the depth count and the letters in positions "just before m_j" and "just after m₁" should be read again; the constants do not matter. That satisfiability of first-order sentences on finite words is not elementary follows from Stockmeyer's Fact 5.1 by a short step (section 3b); his proof of the lower bound was not read. By hand, too: that the bound for N passes to a bound in n.

The statements are for M(a), the points > 0. With the point 0 nothing changes for n ≥ 2.

## 5. Next

1. **The exact c(3)** (middle): is it t(6) + 1, as the chain sentence suggests, or higher? From the lemma words appear at higher depth only, so the chain sentence may still be the last change for n = 3.
2. **Over sums** (middle): there chains begin at collapses. By the same words the monadic theory of (κ*, <, ≤₁) is hard for the same reason, and the number of *classes* ν_h needed for depth n should obey the same two bounds.
3. **Closing the gap** between n/2 and n (near; probably standard).

## For the log

26 December 2026, foothills U, fifteenth climb (lane F). **For depth n the types of (ω^a, <, ≤₁) change at least up to step 2ⁿ − 2 of the tower and not after step N², N the number of types** [Lean, `RoadFoothillsSteps.lower`, `lower_monadic`, `upper`]. For n = 1, 2 the lower bound is the exact place. By hand: chains carry arbitrary finite words, so the number of steps is a tower of exponentials of height at least n/2 − O(log n); the theory of (ε₀, <, ≤₁) is decidable but not elementary. Orders 2 and 3, labelled patterns, E and I not treated.

26 December 2026, foothills U, sixteenth climb (lane F). **A first-order sentence is true in some finite word with letters ≤ B iff its translation is true in (ε₀, <, ≤₁)** [Lean, `RoadFoothillsWords.translation`]. With Stockmeyer's Fact 5.1 (thesis, 1974, p. 162) and a short step to finite words the theory of (ε₀, <, ≤₁) is not elementary.
