# chains-reverse: the strength of "all orders C_k^∞ are well-ordered"

Lane B, 25 December 2026, Claude Opus 5.6. By hand; no new Lean, no computation. T is Π¹₂-CA₀. Grades: [Lean], [hand], [source] (opened, statement read), [outside] (Lean of others, compiled by us, proofs not read), [reading] (from a description of a proof), [memory].

**W**: for every k the computable order `CoreTwo.Rk k` (C_k^∞) has no infinite descending sequence.
**Ref**: every Π¹₁ sentence provable in T is true.
**WF₃**: for every t there is no infinite sequence of expansions A ↦ A[n] that starts from D_t = (0,0,0)(1,1,1)…(t,t,t).

## 0. Result

| | Statement | Grade |
|---|---|---|
| 1 | ACA₀ proves Ref → W | [hand], complete, on the count of `../count-two`, `../count-program` |
| 2 | ACA₀ proves W → WF₃; for each t only one order is needed, k = t+1 | [hand], complete, after the Lean step |
| 3 | There is a **true Σ¹₁ sentence E** such that ACA₀ + E proves W ↔ Ref | [hand], on the ordinal equality |
| 4 | ACA₀ alone proves WF₃ → Ref, hence **W ↔ WF₃ ↔ Ref** | **open here.** It follows if one finite statement, (U) of section 4, is provable in ACA₀. The outside proof looks as if it gives that [reading]; nobody has checked it. |
| 5 | T does not prove W, not even with all true Σ¹₁ sentences added | for T itself in Lean, together with the outside project (`QiOutside.not_derivable`, `../row-limit-sandbox/NOTE.md`, section 2); with true Σ¹₁ sentences [hand], on [Lean], [outside], and Kreisel's theorem [source, second hand] |
| 6 | A Π⁰₂ form P follows from the 1-consistency of T | [hand], complete |
| 7 | T does not prove P | **open here**; it follows if T proves the primitive recursive form of (U) |

So the guess is right up to a true Σ¹₁ sentence. Such sentences do not change proof-theoretic ordinals, so this is the equivalence in the sense of ordinal analysis. The equivalence over ACA₀ itself should not be claimed yet.

**Relativized orders are not needed.** If T proves φ(X) for a Π¹₁ formula with a free set variable, it proves ∀Xφ(X), which is again a Π¹₁ sentence. If finitely many facts "n ∈ X", "n ∉ X" are used as axioms, they become the premise of an implication. So Ref with set parameters is Ref. Relativized orders belong to a stronger principle, in which T may use all facts about X at once, or the ω-rule (reflection by ω-models). That is not treated here.

**W has no set existence in it.** It is a true Π¹₁ sentence, so it holds in every ω-model of ACA₀, for instance in the arithmetical sets. It does not give T, only the reflection principle for T.

## 1. Ref → W

T is finitely axiomatizable, and all formulas below are fixed ones with k as a number variable.

1. Let σ(m) be "there is a state with m points", a Σ¹₃ formula (`../count-two/NOTE.md`, section 2). T proves σ(0) and ∀m (σ(m) → σ(m+1)). The second is `Chn.step`, *one* proof: the state, and with it the finite set of its points, is a variable.
2. T proves ∀k (σ(k) → `Rk k` has no descending sequence), again one proof: in `../count-program/NOTE.md`, section 2, k is a parameter of all formulas. The only thing said for a single k there is that S exists.
3. A proof of σ(k) for the numeral k consists of these two proofs and k applications of modus ponens. The function that gives it for k is elementary, and that it does so is provable in elementary arithmetic (EFA).

So **EFA proves: for all k, T proves that `Rk k` is well-ordered.** With Ref, W follows in ACA₀. ∎

*Other principles that give W.*
- T with induction for the one formula σ proves W directly.
- For every n the determinacy of all games in the n-th level of the difference hierarchy over Σ⁰₂: over ACA₀, "for all n" is equivalent to the reflection of T for Π¹₃ sentences [source: Pacheco, Yokoyama, arXiv 2209.04082, Theorem 16]. So this determinacy implies W. The converse fails, since W holds in the arithmetical sets.
- Their Theorem 8 describes reflection for Π¹₂ and Π¹₃ sentences by chains of coded β₂-models of every finite length. Such chains are what `Refl` is used for. W is the Π¹₁ member of this family, where no models can appear on the other side.

*Lemma 0* [folklore]. In ACA₀, Ref is equivalent to: "if T proves that the primitive recursive linear order with index e has no descending sequence, this is true". A Π¹₁ sentence is equivalent to the well-ordering of the Kleene–Brouwer order of its tree of failed attempts, by one proof in ACA₀ for all sentences in normal form.

## 2. W → WF₃

This is the step from matrices into the core, `PatMat.Add.add_step`, carried out inside C_k^∞ and not in the ordinals. In Lean it is stated for the ordinals only. What it uses of them is little.

**The structure.** K is C_k^∞ with its points E, the sums (non-increasing lists of points, in lexicographic order), ⊏₁ between points and sums, and ⊏₂ between points. In K the laws hold and the relations reflect: `CoreTwo.gen_rfl` [Lean, for the program's own structure]. In ACA₀ this is finite combinatorics on the stages, as in `../count-two/NOTE.md`, section 3. Reflection means:

- (R1) if a ⊏₁ b, then each finite template that is realized in [a, b), with parameters below a and targets below b, has copies below a and above any finite set below a;
- (R2) if a ⊏₂ c, then a template with parameters below a that has such copies cofinally below a has them cofinally below c (`Up`).

**The relations of a matrix.** For sums x < y let x = d + a with last term a, and y = d + v. T₁(x, y): a ⊏₁ v. T₂: also last x < last y. T₃: also last x ⊏₂ last y. A *realization* of a matrix gives its columns increasing sums ≠ 0 such that an ancestor in row i has the relation Tᵢ.

**Lemma.** *Let u_j be finitely many sums in [a, b), where a ⊏₁ b.*
*(A) There are copies u′_j below a, above any given sum below a. The order and T₁, T₂, T₃ are kept; so are ⊏₂ from given points below a to the last terms; last terms below a stay, and the others go above a given finite set.*
*(B) If also a ⊏₂ c, there are such copies below c, above any given sum below c. If a given point p has p ⊏₁ c and p < last u′_j < c, then p ⊏₁ last u′_j.*

*Proof.* Let Z be the finite set of the terms ≥ a of the u_j. The terms below a are parameters. Take the template with one new point for each z in Z, with ⊏₂ as it holds between points of Z and from parameters to Z, and with z ⊏₁ v for every pair as in the definition of T₁ with z in Z. Here v is a last part of some u_j, so v ≤ u_j < b, as (R1) demands. A copy is a map φ on Z. Let φ be the identity on the parameters and let u′_j arise term by term. As the copies lie above all parameters, φ is increasing, so the order is kept and the part v of a pair goes to φ(v). What is left is T₁ for a pair whose last term x is a parameter, while v contains a term of Z. (If not, nothing changes.) Then φ(v) begins with a new point, so [x] < φ(v), and [a] ≤ v.
- In (A) all terms go down, so φ(v) ≤ v, and x ⊏₁ φ(v) by betweenness.
- In (B) x ⊏₁ v and [x] < [a] ≤ v give x ⊏₁ a. With a ⊏₁ c, which follows from a ⊏₂ c, we get x ⊏₁ c. As φ(v) < [c], betweenness gives x ⊏₁ φ(v).

The last claim in (B) is betweenness. The copies exist by (R1); for (B) by (R1) and then (R2). ∎

These are `copy_one` and `copy_two`/`copy_top` for three rows. For more rows `copy_top` needs more than betweenness; here it does not.

**The step.** *If f realizes a matrix A with at most three rows in K, and n is given, then some g realizes A[n] with all values below the last value of f.* The rest of `RoadPatMatAddStep` uses the ordinals only through these copies, betweenness, reflexivity of the rows, and computation with sums (I checked this at the places where the hypothesis on the relations is used, and read the case of copies above in full, not every line): a common left part does not matter, and between a sum below c and c there is room for a copy of size below a. For lists the last point reads: if c = e + c₀ with last term c₀ > a, and η = e + η₀ < c, put the terms ≥ a of η₀ behind e, and then the copy. The proof is an induction on the number of copies for a statement on finite objects with decidable relations.

**End.** Let A₀ = D_t, A₁ = A₀[n₀], … be an infinite sequence of expansions. D_t has t+1 columns, and a chain of t+1 points realizes it: g_i ⊏₂ g_j for i < j, and g_i + (g_j − g_i) = g_j. Take k = t+1. By the step, choosing the least code each time, we get realizations f₀, f₁, … whose last values descend in C_k^∞. This contradicts W. ∎

## 3. Ref from W with a true Σ¹₁ sentence

**E**: there is a set H such that for each e and each proof in T that the primitive recursive linear order with index e has no descending sequence, the corresponding section of H is an increasing map of this order into one of the C_k^∞.

- *E is Σ¹₁.* All after "there is a set H" is arithmetical.
- *E is true.* The type of such an order is less than |T|. And |T| is at most the supremum of the types of the C_k^∞: |T| ≤ `pto 2` = type of the matrices with three rows [outside] ≤ type of the core of R₂⁺ [Lean, `type_three_rows`] = that supremum [Lean, `TypeIsSup`].
- *ACA₀ + E proves W → Ref.* A descending sequence of an order as in E goes by H to one in some C_k^∞. Then use Lemma 0. ∎

E contains just the ordinal equality, no more. This is an instance of what is known in general [source: abstract of Walsh, arXiv 2209.09765]: up to true Σ¹₁ sentences, the ordinal is all that Π¹₁ consequences can tell.

**T does not prove W.** If it did, it would prove that the ordered sum of all C_k^∞, with one more point on top, is well-ordered. In a descending sequence of pairs (k, x) the number k is finally constant. The type of this order is greater than |T|. Contradiction. With a true Σ¹₁ sentence added to T the argument is the same, by Kreisel's theorem that this does not change |T| [quoted in the outside text `PROOF.md` as Walsh's Theorem 1.2].

## 4. What is missing for ACA₀ alone

**The statement.** In the outside proof of |T| ≤ (three rows), a proof in T that ≺ is well-ordered is turned into a finite program. The program runs on states, each of which contains a matrix with at most three rows, reached from some D_t. What is needed is:

> **(U)** For each proof in T that the primitive recursive order ≺ has no descending sequence there is such a program with a first state, such that the following holds. If a state has asked for the members x₀ ≻ … ≻ x_i, then for every y ≺ x_i the run goes on with the answer y; each step of the run replaces the matrix by an expansion of it.

(U) is a statement of arithmetic. **ACA₀ + (U) proves WF₃ → Ref:** feed the run with a descending sequence of ≺. The run is infinite, whether or not it asks infinitely often. So it gives an infinite sequence of expansions from D_t, arithmetical in the sequence. ∎ With sections 1 and 2 all three statements are then equivalent, over ACA₀.

**What is there.** `finite_extraction` for n = 2 [outside] gives a program with three rows for each proof; the paper text (`PROOF.md`, sections 3 and 4) describes the run and its progress. In Lean the result is used only for a rank function into the ordinals. So (U) is true as far as we can see [reading], but its Lean form is not the one above.

**What must be checked for "provable in ACA₀".**

1. *From the proof to the program.* The outside argument is a completeness argument: if there is no program, an open branch gives a countable model of T in which the statement fails. In ACA₀ the branch exists. That the model contradicts the *given* proof needs truth for all formulas of this proof, whose length may be nonstandard. My suggestion: take a finite axiom system of T and eliminate cuts first, which is possible in ACA₀. Then only parts of finitely many fixed formulas occur, and truth for them is arithmetical.
2. *Number functions.* The programs may use any arithmetical functions (`Palette`). For a primitive recursive ≺ a fixed finite list should do.
3. *The run.* Its rules are finite operations on matrices. The induction is on the grade of the program, a number, for an arithmetical statement.

I see no obstacle in any of the three. But this is a proof of some 300 Lean modules that I have read only in its description, so this is an estimate, not a result.

**Can it be had by citation?** Not from what I opened.

| Text | Theory | Use here |
|---|---|---|
| Arai, arXiv 2311.12459, Theorem 1.3 with N = 1 | Σ¹₃-DC + BI | above T, so not the ordinal of T |
| the same, section 8 | Z₂ | states the exact model of what we want: well-ordering up to the ordinal is equivalent to Π¹₁ reflection of Z₂ over RCA₀; no primitive recursive descending sequence is equivalent to its 1-consistency over IΣ₁ (Corollary 8.4) |
| Arai, arXiv 2208.12944, introduction | comprehension for Σ¹₂ formulas without parameters, with Π¹₁-CA₀ | contained in T, without its set parameters |
| Rathjen, *An ordinal analysis of parameter free Π¹₂-comprehension* | the same kind | known to me by title and by Arai's citation only |

An analysis of exactly Π¹₂-CA₀ with details I have not found; I recall that Rathjen announced one [memory]. Even with it one would need a comparison of its notations with the C_k^∞ or the matrices, provable in ACA₀. That is why the outside proof is the better source: its notations are already the matrices.

## 5. A Π⁰₂ form

> **P**: for every k and every primitive recursive function p (given by an index) there is n such that p(n+1) < p(n) fails in C_k^∞.

> **P′** (finite, no functions): for all k and c there is N such that there is no sequence l₀ > l₁ > … > l_N in C_k^∞ in which each l_i is a sum of at most A(c+i) points from the first A(c+i) stages of the program. A is Ackermann's function.

> **P″** (matrices only): for every t the sequence D_t, D_t[1], D_t[1][2], D_t[1][2][3], … reaches the empty matrix.

P′ is a statement on finite patterns of slow descent. P″ can be stated in a paper in ten lines, without orders or theories, in the style of Kirby–Paris and Goodstein.

**Proved** [hand]:
- *1-consistency of T implies all three, over PA.* T proves W for each single k, and the proofs are given by an elementary function (section 1). So for each k, and each index or number, T proves the existential statement: for P directly; for P′ by König's lemma, since there are finitely many candidates for each l_i; for P″ by section 2, which T contains. 1-consistency makes them true.
- *Each instance k (or t) is provable in T.*
- *P′ implies P*, since every primitive recursive function is below i ↦ A(c+i) for some c.

**Not proved: that T does not prove them.** The ordinal cannot show it: P, P′, P″ are true sentences of arithmetic, and adding them to T does not change |T|. One needs the proof behind the ordinal:

> If T proves (U) in primitive recursive form (states coded by numbers, the run primitive recursive in the answers, and the step of section 2 with primitive recursive bounds), then T proves P → 1-consistency of T. So T proves neither P nor P′.

*Proof.* Suppose T proves a false sentence ∃yθ(y), θ bounded. Order the numbers so: as long as no witness has appeared, larger numbers count as smaller; the numbers above the first witness come after all others, in their natural order. T proves that this primitive recursive order has no descending sequence, since T proves that there is a witness. In fact 0, 1, 2, … descends. The run with the answers 0, 1, 2, … gives a primitive recursive sequence of expansions without end, and by section 2 a primitive recursive descending sequence in C_{t+1}^∞, against P. So P implies that T is 1-consistent, and Gödel's theorem applies. ∎

For P″ one needs in addition that the fixed choice 1, 2, 3, … lasts at least as long as the run of the program. For all of Z₂ this kind of comparison is done, for another function, with the trick `enc` (`../total-f-text/TEXT.md`, section 6). But `enc` adds a row, so it leaves the three rows. For three rows it is not done.

**What can be used in a paper today:** W itself. It is a Π¹₁ sentence on explicit computable orders, true, each instance provable in T, the whole not provable in T. For the Π⁰₂ form: "follows from the 1-consistency of T; we expect it to be equivalent".

## 6. The case n = 1

Not entirely free. For chains with ⊏₁ alone let W₁ be the corresponding statement, and take matrices with two rows.

- W₁ → (two rows): section 2 with part (A) only [hand].
- (two rows) → Ref for Π¹₁-CA₀: again (U), for two rows; not checked.
- Ref → W₁: the count for order 1 exists only as a sketch (`../additive-text/TEXT.md`, 6.6). The computable orders of order 1 are not written out in Lean.

In substance n = 1 is known: the core of R₁⁺ has type 1^∞ [Lean], the ordinal of Π¹₁-CA₀ [literature]. For Buchholz's notations the equivalence of well-ordering with Π¹₁ reflection over ACA₀ is folklore, and Buchholz's hydra game is the known Π⁰₂ form [both memory].

## 7. What is folklore

- That an ordinal analysis gives "well-ordering of the notations ↔ Π¹₁ reflection ↔ (for Π⁰₂) 1-consistency"; Lemma 0; the argument with the ordered sum; the order from a false existential sentence in section 5; slow descent (Friedman) and hydra games.
- That true Σ¹₁ sentences do not change the ordinal (Kreisel).
- Ours is only the object: that for Π¹₂-CA₀ the orders can be the C_k^∞, generated by three finite rules, with no collapsing functions. I have not searched whether such a statement has been made for the matrices.

## 8. For the targets

| Target | Change |
|---|---|
| Main result, order 2 with addition | A second face that can be stated now: W is a concrete true Π¹₁ sentence, not provable in Π¹₂-CA₀, with every instance provable, and equivalent to Π¹₁ reflection up to a true Σ¹₁ sentence |
| Equivalence over ACA₀ | reduced to (U), a statement on the outside proof; nothing on patterns is missing any more |
| Π⁰₂ independence | implied by 1-consistency; unprovability conditional on (U) in primitive recursive form |
| n = 1 | the order-1 count is still to be written out; no news in substance |
| Rows 33, 35 to 38 | not touched; no safeguard stop |

`texts.py`: three proposed passages, not applied.
