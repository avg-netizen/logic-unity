# foothills J: where to test, what the ordinal does not see, relative counts, closed systems, uniform proofs

Lane D, Claude Opus 5.6, 26 December 2026. Map: `PROGRAMME.md`. No safeguard stop. Two searches for section 1 gave no such statement; the criterion `wf_iff_up` is possibly known, Girard's book not read. No claim of novelty.

## 1. Where to test that a system keeps well-orders [Lean]

`LogicUnity/CrossRepo/RoadFoothillSystems.lean` (mathlib only). A system has constructors t of finite arity. A term over X is a constructor with an increasing tuple from X; the terms are linearly ordered, and strictly increasing maps X → Y respect this.

- **ω is not enough** (`Pair`). One constructor with two arguments x < y; compare y first, and for equal y let the *larger* x give the smaller term. This is well-founded over ω, since only finitely many x are below y. Over ω + 1 it is not: y = ω, x = 0, 1, 2, …
- **ω + (k − 1) is enough** (`wf_of_test`), for finitely many constructors with arities at most k ≥ 1.
- **This is sharp [hand].** Take k arguments, compare all but the smallest from above in the usual way, and the smallest in reverse. This is well-founded over ω + (k − 2) and not over ω + (k − 1).
- **The criterion** (`wf_iff_up`). A system with finitely many constructors is well-founded over every well-order **if and only if raising a block of neighbouring arguments, above all their old values, always raises the term.** This is one comparison for each constructor and each block, at most k(k+1)/2 for each constructor. So for finite systems the property is decidable from the comparison table [hand], while for computable systems it is Π¹₂-complete.
- **Simpler form** (`up_iff_mono`, `../M/NOTE.md`, section 2): a finite system keeps all well-orders if and only if each constructor grows in each argument.
- **ω·k is enough** for infinitely many constructors with arities at most k (`wf_of_test_bounded`).

*Proof of the criterion.* Take a descending sequence of terms with one constructor. By Dickson's lemma no argument goes down. Suppose some moving arguments stay below a value that others pass. Exchange the two parts: either the lower part alone gives a descending sequence, or the upper part alone does, since only the relative position of arguments counts. So one can assume that all moving arguments have the same limit. Then a later term has the whole moving block above its old values, and is smaller. Conversely, a block whose raising lowers the term can be raised again and again.

**Without a bound on the arities nothing countable is enough**, even if terms grow with each argument [hand; known in substance, see the map]. Let α be a countable order with a fixed enumeration q₀, q₁, … A term over X is a finite sequence from X that is ordered like q₀, …, qₘ. Longer sequences are smaller; otherwise compare at the first difference. An infinite descending sequence is an embedding of α in X. So the system is well-founded over a well-order X exactly if α does not embed in X.

**Answer to question (a).** Commuting with limits and intersections is never enough by itself. What helps is finiteness: a bound on the arities gives a test order ω·k, finitely many constructors give a finite test.

## 2. What the ordinal of a theory does not see [sandbox]

`outside/Blind.lean`. T = `theory n` with true arithmetic. A, B computable, A without ranks below |T| (for example, a well-order at least as long as |T|). True Σ¹₁ sentences may be used, too.

- **`blind_above`.** Let S(X) be *any* statement about a set X. Add to T: "for every well-founded X into which A can be mapped increasingly, S(X)". If the new theory proves that B is well-founded, then B has ranks below some β < |T|. **So the ordinal stays the same, whatever S is.**
- *Proof.* In a model where A is not well-founded, the new axiom holds for lack of such X. So T proves "A or B is well-founded", and `disj` (`../D/NOTE.md`, section 11) gives one of the two.
- **The new axiom can be strong [hand].** Let A be a computable well-order and S(X) = "E(X) is well-ordered", with E(A) computable and at least as long as |T + WO(A)|. Then the axiom does not follow from T and true Σ¹₁ sentences: together with WO(A) they would prove WO(E(A)).

**Answer to question (b).** The strength of "for every well-order X" splits. Its values at orders that T proves well-founded are seen by |T|. What it says about longer orders is invisible to |T| and is seen by the dilator of T, whose value at α is |T + WO(α)|. Two theories with the same ordinal can differ as much as one likes at the first order that neither proves.

## 3. A count relative to a well-order from outside [sandbox]

- **`saturation_rel`.** In every model of `theory (j + 1)`, for every set X of the model: if W(X) is well-founded, so is S(X). Here W and S are arithmetical in X. To be shown, in models of ACA₀ only: a well-founded W(X) makes X a good start; a round keeps goodness; a good state after k rounds gives the minimum property of S(X).

So all laws of `saturation` survive. The start is the only place that uses the well-order of X, and it may, because a chain of models can be built above any set, and a well-order remains one in a smaller model. X need not be computable. The conclusion is the full Π¹₂ statement, not a bound for one ordinal.

- **`one_state`** (`../D/NOTE.md`, section 10) survives with X as part of each state: steps have to keep the ranks of old points, those of X included [hand]. If X is allowed to grow, this is a new question.

**Answer to question (c).** A count by reflection is relative by nature. The absolute count is the case X = ∅.

## 4. Systems closed under themselves [Lean]

`LogicUnity/CrossRepo/RoadFoothillClosure.lean`. E is a *closure* of D over X (`Clo`) if E = X + D(E) and E is generated: all elements of X lie below all proper terms, proper terms are ordered by D, and nothing else is in E. A closure exists over every X (`exists_clo`).

- **The criterion** (`clo_iff`, any number of constructors). Closures over well-orders are well-founded **if and only if** D keeps well-orders and **the greatest argument decides** (`Top`): if the greatest argument of p is above all arguments of q, then p is above q.
- **Finite systems** (`clo_iff_up`): the test is `Up` and `Top` over ℕ. Both speak only of the relative position of two tuples, so this is a finite check of the comparison table.
- *Why `Top` is needed.* Suppose p < q although the greatest argument of p is above all of q. Put q itself in the last place of p, then the result, and so on. This sequence descends for ever.
- *Why it is enough.* With `Top` each stage X, X + D(X), … is an initial segment of the next. A union of well-orders in which each is an initial segment of the next is a well-order.

**In print.** `Top` says that D(I) is an initial segment of D(X) whenever I is one of X. These are Girard's *flowers*; the normal dilators of Aczel and Freund–Rathjen (arXiv 1904.04630) are close to them, and there fixed points and their strength are studied: a derivative for every normal dilator is equivalent to Π¹₁ bar induction. That `Top` is enough is thus known in substance. The converse and the finite check were not found in two searches (Girard's book not read).

**Strength for finitely many constructors [hand].** Let D pass both tests and let α be infinite. The type of the closure over α depends only on the greatest arity:

| greatest arity | type of E(α) |
|---|---|
| 0, with c constants | α + c |
| 1 | α·ω |
| 2 or more | α^ω |

*Proof for arity k ≥ 2.* Below a fixed greatest argument m there are finitely many constructors and at most k − 1 places filled from below m. So these terms have type at most a finite multiple of the natural power m^(k−1), and one stage leads from ω^δ at most to ω^(δ⊗k) times a finite number. From below, one free place under m already gives the sum of all m < α, which takes ω^δ to ω^(δ·2). All stages together give α^ω.

**So a finite system that may be closed in this way never gives more than α^ω.** Strength needs infinitely many constructors (D(X) = ω^X has `Top`, and its closure over ∅ is ε₀), or a D without `Top`. For the latter no well-founded E with E = X + D(E) in the exact order exists, and one must weaken the order, as Bachmann–Howard fixed points do.

## 5. Provable for each computable X, not for every X [hand]

T = ACA₀ with all true arithmetic; true Σ¹₁ sentences may be used, too. ε⁺(α) is the next ε-number after α; it is |T + WO(α)| for computable α (arXiv 2109.11652, Theorem 9; 2406.03801, Theorem 3.8) [literature].

**Statement.** There is a computable system D that keeps well-orders such that

1. D(α) < ε⁺(α) for every α; hence for each computable X, "if X is well-founded, so is D(X)" is provable from T and one true Σ¹₁ sentence;
2. "for every X, if X is well-founded, so is D(X)" is not provable from T and any true Σ¹₁ sentence, not even with X restricted to computable orders.

*Construction.* For a computable linear order C let L(C) be the search tree for a countable coded ω-model of "ACA₀, and C is not well-founded", with truth values for the subformulas of this one sentence only (ACA₀ is finitely axiomatized). C is ill-founded exactly if L(C) has a branch. An element of D(X) is a C with a finite attempt at two things at once: a map from L(C) to X that strictly decreases along the tree, and a descending sequence in C. The order is Kleene–Brouwer. If X is well-founded there is no infinite attempt, since C or L(C) fails.

*Proof of 1.* If L(C) has rank above α or a branch, the attempts at the map have rank at most ω·α + ω: follow a path in L(C) on which the map must go wrong. If L(C) has rank at most α, it is a proof in ω-logic, of this height and with cuts of a fixed complexity, that C is well-founded. Cut elimination and boundedness put C below a tower of fixed height over ω·α + ω. The bound is the same for all C and lies below ε⁺(α), also after the Kleene–Brouwer order. For X that is ill-founded, "X is ill-founded" is the Σ¹₁ sentence.

*Proof of 2.* A true Σ¹₁ sentence is "C is ill-founded" for some computable C. Suppose T with it proves the general statement. If L(C) had no branch, take for X its Kleene–Brouwer order: then the identity and a descending sequence of C give an infinite attempt. So the theory proves that L(C) has a branch, that is, an ω-model of ACA₀ with this sentence. True arithmetic carries over to ω-models. So the theory proves its own consistency, against Gödel's theorem (a proof uses finitely many arithmetical truths).

**What it says.** Values do not decide provability: D stays below |T|(α) at every α, and yet D has no natural embedding into any dilator that T proves with true Σ¹₁ sentences, since "there is a natural embedding" would itself be such a sentence. The literature stresses that the dilator of a theory must be taken as a functor and not as a function on ordinals; this is an example of the gap. Such an example was not found in print (two papers looked at, no wide search).

*A small example of the same gap.* Two constructors f, g of one argument. In D compare the argument first, then f < g: type 2·α. In E put all f below all g: type α·2. Then D(α) ≤ E(α) for every α, but no map of constructors embeds D in E naturally.

Together with section 2: what a theory says about all X is seen neither by its ordinal nor by the values of its dilator.

## 6. Dead ends

- *"X = ω is enough for finite systems"*: refuted by `Pair`.
- *"Terms that grow with each argument need only small tests"*: false without a bound on arities (section 1), true for finite systems.
- *A scale of theories by |T| plus the strength of one well-ordering principle*: section 2 shows that the first says nothing about the second.
- *Strength of a closed finite system from its blocks*: there is almost none to read off; only the greatest arity counts (section 4).
- *An example for section 5 in which all D(α) stay below one bound*: impossible. Then D(X) for one X would contain all cases, and its one Σ¹₁ sentence would serve for all.

## 7. Checks

RoadFoothillSystems, RoadFoothillClosure: official builds here, in no root file. Blind: compiled on the T14, needs `Names`, `Saturate`; kernel replay (`leanchecker`, without `--fresh`): EXIT 0. Axioms propext, Classical.choice, Quot.sound; no sorry.
