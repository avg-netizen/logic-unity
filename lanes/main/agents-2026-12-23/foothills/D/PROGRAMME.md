# foothills D: counts by reflection. Map

Lane D, Claude Opus 5.6, 26 December 2026. Results: `NOTE.md`. Grades: [Lean], [sandbox] (compiled on the T14 with modules of outside projects), [hand], [literature] (abstract or statement seen today), [memory].

## The region

A *count* shows that an ordinal, given by a generated order, is at most the ordinal |T| of a theory T. The count for order 2 had four parts: stages C_k with a computable order; stages that are initial segments; a free extension that maps into every realization; and for each k a proof in T that C_k is well-ordered, by k nested models that agree on Σ¹₂. The region asks which of these parts a count needs, and what can stand in their place. Its natural obstacles are a *gap* (the generated order is no initial segment) and a missing *comparison* (no computable order between the generated objects). Both can be studied on small systems of our own.

## Landmarks

- Over RCA₀, Π¹₁-comprehension is equivalent to "every dilator has a well-founded Bachmann–Howard fixed point" (Freund; Theorem 1.3 of arXiv 2112.08005) [literature]. Patterns of resemblance relative to dilators have the same strength (Freund, arXiv 2012.10292) [literature]. So order 1 is counted by *one collapse*.
- Π¹₂-induction along ℕ is equivalent to fixed points of normal 2-ptykes (Freund, arXiv 2006.12111) [literature]. This is one type level higher; the search showed no such equivalence for Π¹₂-comprehension.
- Sequences with the gap condition: the addition-free collapsing functions give a maximal linear order for two labels, but not for more (Van der Meeren, Rathjen, Weiermann 2017) [literature].
- |T| does not measure Σ¹₂ consequences. There is an ordinal for those (Jeon, arXiv 2406.03801) and a dilator for Π¹₂ consequences (Jeon, arXiv 2501.11220) [literature].
- Reflection rank equals the Π¹₁ ordinal for Π¹₁-sound extensions of ACA₀⁺ (Pakhomov–Walsh, arXiv 1805.02095) [literature].
- `BetaModels.chains`: chains of models of ACA₀ that agree on Σ¹ₙ, for each n ≥ 1 [sandbox, lane B].

## Outposts, ranked

"Yes/No" says what the answer changes in the view of upper bounds for higher orders.

**1. A bound for a witness that nobody can name. DONE [sandbox].** *Idea: own.* T proves "for some e, the computable relation R_e is well-founded". Is the rank of a true R_e below |T|? *First test:* two relations, neither provable by itself. *Yes:* a count needs neither a linear order on all generated objects, nor a comparison, nor initial segments. *No:* it would need at least a uniform choice of e. Small. Distance: far, it speaks of no patterns.

**2. One collapse over a gap. DONE [Lean].** *Idea: own, after the collapsing functions.* Which laws of `th : T → X` (terms above the gap, points below) give the well-order of X, and when do pieces of T give initial segments of X? *First test:* leave out one law at a time. *Yes:* a gap does no harm to the count below it. *No:* a gap would end the method. Small. Distance: far.

**3. Set witnesses. ANSWERED by the literature** (Jeon, Theorem 4.15 after Aguilera and Pakhomov; NOTE, section 7): yes, the Σ¹₂ ordinal is the right scale. *Idea: from 1; it is where 1 stops.* T proves "there is a well-order X, a set and not an index, with an arithmetical property θ". Then |T| is no bound: the least X may have type ≥ ω₁^CK (NOTE, section 2). Question: is the least true type always below the Σ¹₂-ordinal of T, and is this attained by θ of the form "a pattern of relations is realized in X"? *First test:* one relation only, "x ≺_{Σ₁} y" in toy structures. *Yes:* there are two counts, by |T| and by the Σ¹₂-ordinal, and what separates them is whether realizations can be made computable. *No:* the Σ¹₂-ordinal is the wrong scale. Medium. Distance: near row 33 if used for κ₃; the toy version is free.

**4. The laws of a saturation count. DONE [sandbox]** (NOTE, section 5): an abstract theorem for each n; order 0 does not fit; a law on unions is needed when a round builds one growing object, and not when its questions are independent. *Idea: from count-test.* Four laws: tasks about a union are tasks about a stage; an answer for the union is an answer at the stage; "is a good object" has lower complexity than the reflection of the chain; the chain is a set in the next model. Conjecture: with these four laws, k rounds of saturation need k + 2 models, for each n. *First test:* write order 0 (X ↦ ω^X, T = ACA₀) and order 1 in this form; it fails if order 1 needs a fifth law. *Yes:* a list to check for any new relation. *No:* shows what is special about order 2. Medium. Distance: medium; stop before relations of order 3.

**5. Towers of gaps. DONE for fixed n [sandbox]** (NOTE, section 6); open: levels indexed by points of the order itself. *Idea: own; collapses as in ID_n.* Two or more gaps: X₀ < X₁ < … with a collapse from each level to the one below. Do the laws of outpost 2 pass from X₁ to its part over the accessible points of X₀? *First test:* two levels, where the support of a collapsed term must be the lower support of its content. Expected: n gaps cost n nested accessible parts, all n together |Π¹₁-CA₀|. Harder: levels indexed by points of the order itself (autonomous). *Yes:* a picture of how gaps add strength. *No:* a law that is missing in 2. Medium. Distance: far for fixed n; the self-indexed case looks towards row 38 only by analogy.

**6. Which part of the order above a gap does T still prove?** *Idea: own.* If the part below the gap has type |T|, T proves no point above the gap accessible, though each finite stage is provable. Question: is the type of the whole order always E(|T|), E being the operation that builds terms over X? *First test:* E(X) = ω^X above one point; expected ε₍β₊₁₎ over β. *Yes:* a rule for reading strength off an order with gaps. *No:* the operation is not functorial at the limit. Small to medium. Far.

**7. Provable disjunctions. DONE [sandbox; negative part by hand]** (NOTE, section 11): yes, T with true arithmetic proves such disjunctions; with one true Σ¹₁ sentence more, a witness always has a name. *Idea: from 1.* With all true arithmetic added to T, can T prove "R₀ or R₁ is well-founded", both true, and neither alone? *First test:* two presentations of one ordinal below |T| whose isomorphism is not arithmetical. *Yes:* outpost 1 is stronger than a search through provable orders. *No:* the witness can always be named, with true arithmetic as oracle. Small to medium. Far.

**8. A count by reflection ranks.** *Idea: distant, provability logic.* Is the k-th stage of a count the k-fold Π¹ₙ reflection over ACA₀, so that the stages can be read as theories? *First test:* order 0, towers of ω against iterated reflection. *Yes:* counts become a calculation with theories, without orders. *No:* stages of a count are finer or coarser than reflection. Medium. Far.

**9. Independent or growing rounds? DONE [Lean]** (NOTE, section 10): which tasks have answers can always be found by independent questions; one state with all answers needs a law on limits, and conservative steps are enough for it. *Idea: from 4.* A round with independent questions needs no law on unions. When can a round that builds a growing object be replaced by independent questions about its start? *First test:* toy closure systems where each task may destroy earlier answers. *Yes:* the hardest law of a count is avoidable. *No:* a small system in which it is not. Medium. Far, as long as the systems are toys.

**10. The converse for limits.** *Idea: from 9.* Conservative steps give limits of well-founded states. When must a system of tasks have conservative answers, if every growing round ends in a well-founded state, whatever the order of the tasks? *First test:* finite sets of tasks on trees. *Yes:* conservativity is the law on unions, not only a sufficient condition. *No:* a system with good limits for another reason. Small to medium. Far.

**Order of the open ones now:** 10, 6, 8, 5 (self-indexed).

**Not taken up:** counts by maximal order types of tree embeddings with gap condition (region B; the result for more than two labels above says that linear systems and embeddings part there).
