# foothills J: where to test, what the ordinal does not see, relative counts

Lane D, Claude Opus 5.6, 26 December 2026. Map: `PROGRAMME.md`. No safeguard stop. Two searches for section 1 gave no such statement; Girard's book was not read. No claim of novelty.

## 1. Where to test that a system keeps well-orders [Lean]

`LogicUnity/CrossRepo/RoadFoothillSystems.lean` (mathlib only). A system has constructors t of finite arity. A term over X is a constructor with an increasing tuple from X; the terms are linearly ordered, and strictly increasing maps X → Y respect this.

- **ω is not enough** (`Pair`). One constructor with two arguments x < y; compare y first, and for equal y let the *larger* x give the smaller term. This is well-founded over ω, since only finitely many x are below y. Over ω + 1 it is not: y = ω, x = 0, 1, 2, …
- **ω + (k − 1) is enough** (`wf_of_test`), for finitely many constructors with arities at most k ≥ 1.
- **This is sharp [hand].** Take k arguments, compare all but the smallest from above in the usual way, and the smallest in reverse. This is well-founded over ω + (k − 2) and not over ω + (k − 1).
- **The criterion** (`wf_iff_up`). A system with finitely many constructors is well-founded over every well-order **if and only if raising a block of neighbouring arguments, above all their old values, always raises the term.** This is one comparison for each constructor and each block, at most k(k+1)/2 for each constructor. So for finite systems the property is decidable from the comparison table [hand], while for computable systems it is Π¹₂-complete.
- *Special case:* a finite system whose terms grow with each argument keeps all well-orders [hand, from the criterion].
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

## 4. Dead ends

- *"X = ω is enough for finite systems"*: refuted by `Pair`.
- *"Terms that grow with each argument need only small tests"*: false without a bound on arities (section 1), true for finite systems.
- *A scale of theories by |T| plus the strength of one well-ordering principle*: section 2 shows that the first says nothing about the second.

## 5. Checks

RoadFoothillSystems: official build here, in no root file. Blind: compiled on the T14, needs `Names`, `Saturate`; kernel replay (`leanchecker`, without `--fresh`): EXIT 0. Axioms propext, Classical.choice, Quot.sound; no sorry.
