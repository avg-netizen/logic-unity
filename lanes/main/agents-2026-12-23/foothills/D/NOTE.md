# foothills D: outposts climbed

Sections 1 to 4: first climb. Sections 5 to 8: second climb. Sections 9 to 12: third climb (all on the same day).

Lane D, Claude Opus 5.6, 26 December 2026. Map: `PROGRAMME.md`. Toy systems of our own only; no pattern of order 3 occurs. No safeguard stop. No claim of novelty: ingredients (accessible parts, Bachmann–Howard fixed points, norms on Π¹₁ sets, the Kleene–Brouwer order) are standard.

## 1. A bound for a witness that nobody can name [sandbox]

`outside/WitnessBound.lean`, `outside/WitnessSide.lean`. T = `theory n` (Π¹ₙ comprehension) with all true arithmetic; |T| = `pto n`.

> `witness`. Let R_e be relations on ℕ, computable uniformly in e. If in each model of T some R_e (e may be a non-standard number) is well-founded, then for some true e, R_e is well-founded with ranks below some β < |T|.
>
> `witness_side`. The same with a second computable family C_e: if T proves "for some e, C_e and S_e are well-founded", then this is true for some e, with ranks of S_e below some β < |T|.

- *Not assumed:* that R_e is linear, that different e can be compared, that T proves the statement for any particular e.
- *Proof.* A node is a finite list with the beginning of a descending sequence of R_e for each e. Order the nodes lexicographically, longer lists first. (a) In each model of ACA₀, a set of nodes without least element gives descending sequences for all e at once (`no_min`). So T proves the nodes well-ordered, and their type is below |T|. (b) If each R_e has rank at least κ or is not well-founded, the empty node has rank at least κ (`rank_ge`). With κ = |T| this is a contradiction.
- *Π¹₁ side conditions* are covered: each has the form "C_e is well-founded", provably in ACA₀ [hand, Kleene's normal form].

**Both limits are sharp [hand].**

- *Σ¹₁ side conditions fail.* Let g be a computable well-order of any type, R₀ empty, R₁ = g, and A = {1} ∪ {0, if g has a descending sequence}. Logic alone proves "for some e in A, R_e is well-founded". The only true member of A is 1, with the type of g.
- *A set in place of an index fails.* Let θ(X) say: X = (N, <), N codes an ω-model of ACA₀, and < is the sum of all computable linear orders without a descending sequence in N. Π¹₁-CA₀ proves that some such < is a well-order (take N a β-model). But each true computable well-order is in the sum, so each well-ordered < has type at least ω₁^CK.

So |T| bounds a witness exactly as long as it is an index of a computable object and its property is Π¹₁.

## 2. One collapse over a gap [Lean]

`scratch/Collapse.lean` (mathlib only; not in the library, no build). X is linearly ordered (the part below the gap), T a set of terms with a relation ≺ (the part above), `th : T → X`, `supp t ⊆ X`.

| Law | |
|---|---|
| `Below` | x ∈ supp s ⇒ x < th s |
| `Law` | th t < th s ⇒ t ≺ s, or th t ≤ x for some x ∈ supp s |
| `Gen` | each point is some th t, and "x occurs in a term with value y" is well-founded |
| `Terms` | ≺ is well-founded on the terms over the accessible part W of X |

- **`wellFounded`:** the four laws give that X is well-ordered. The accessible part is used once; this is the one Π¹₁ comprehension.
- **None can be left out:** `no_below`, `no_law`, `no_gen`, `no_terms`, with ℕ reversed or ℤ as X.
- **`initial` (condensation):** let E ⊆ T be closed downwards under ≺. Then the points generated with terms from E are an initial segment of X. It needs the first three laws only.
- **`type_le` (the count below the gap):** if X is well-ordered, supports are finite, and T is the union of increasing pieces E_k that are closed downwards, then a bound for all pieces of X is a bound for X.

**What this says about gaps.** The whole order X + T is no initial segment of the ordinals, and this does no harm. What counts is that the pieces *above* the gap are initial there; the pieces below are then initial by themselves. Without it the count fails: take T of type ω·2 with empty supports and finite pieces E_k. All pieces of X are finite, and X has type ω·2 [hand].

The bound is for the part below the gap only. If that part has type |T|, then T does not prove that any point above the gap is accessible [hand].

## 3. Dead ends

- *"A count works if each proper initial segment embeds in a stage"*: true, but it only restates that the type is the supremum of the types of the stages. Dropped.
- *Arithmetic of the whole type instead of the part below the gap*: the whole always exceeds |T| as soon as the lower part reaches it, so no count by T can reach it. Left as outpost 6.
- *An abstract theorem for order 2 in the style of section 2*: without fixing the complexity of "good object" it is only the Löwenheim–Skolem argument. Left as outpost 4, with the laws that carry content.

## 4. Checks

Collapse: compiled here. WitnessBound, WitnessSide: compiled on the T14; they need the files of `../../count-test/outside/` up to OnNat. Axioms of all main theorems: propext, Classical.choice, Quot.sound; no sorry. Kernel replay of the two sandbox files (`leanchecker`, without `--fresh`): EXIT 0.

## 5. The laws of a saturation count [sandbox]

`outside/Saturate.lean`. Fix n = j + 1 ≥ 1 and T = `theory n` (Π¹ₙ comprehension). A *state* is a set X. A *question* on X is Σ¹ₙ: "is there W with first column X such that not F(W, m)", where F starts from an arithmetical relation R and has j alternations of set quantifiers. Y is a *saturation* of X, `Sq`, if its columns c₀, c₁, … are states, c₀ = X, and c₍ₘ₊₁₎ is an answer to question m about cₘ, or cₘ itself if there is none. So later questions may depend on earlier answers.

> `saturation`. Let < be a computable linear order, k a number, R₀, …, R₍ₖ₋₁₎ arithmetical, and `Good i X` any property of a stage and a state. Suppose that in every model of ACA₀ with true arithmetic
> (1) each state is good at stage 0; (2) a saturation with Rᵢ of a state good at stage i is good at stage i + 1; (3) a state good at stage k gives each non-empty set a <-least element.
> Then the type of < is less than `pto n`.

- **What the client no longer has to do.** Models, agreement and coding are inside the theorem. (1) to (3) are statements in ACA₀, for one model, without a hierarchy of models. `Good` may have any complexity.
- **k rounds use k + 2 models, for each n** (`rounds`): one for each state, and a last one in which all questions are answered. Truth in the last model is what matters: each answer is found in the model of the current state, and the sequence of answers is arithmetical in the code of that model. No choice principle is used. *Sufficient* only: that fewer models do not suffice is not claimed.
- **Why models at all [hand; from memory of Simpson's book, VII.6].** With truth in one model M in place of the last model, one round for all R gives Π¹ₙ comprehension over ACA₀ (let the answers carry the number of their question; then the set of answered m is arithmetical). The converse is strong Σ¹ₙ dependent choice. This follows from Π¹ₙ comprehension for n ≤ 2, but for n ≥ 3 the known proof assumes V = L-like choice. So for n ≤ 2 the models are a convenience, from n = 3 on they do real work.

**The checklist.** The conjecture of the map (four laws are enough) was not quite right. What a count has to supply is:

| | Law | Order 1 (towers, section 6) | Order 2 (`count-test`) |
|---|---|---|---|
| L1 | the questions have the form above | "is there a set without least element that contains q" | tasks about models of the class |
| L2 | an answer stays an answer later | trivial: V is fixed during a round | tasks about a union are tasks about a stage |
| L3 | the result of a round is a good object | **not needed** if the round only decides questions about V | **needed**: a union of well-founded models is one |
| L4 | good at the last stage ⇒ minimum property | the way down (`all_down`) | a stage embeds in the saturated model |

"The chain is a set in the next model" is no law of the client; it is proved once. L3 is the fifth law asked for. A union of an increasing chain of well-orders need not be a well-order, so L3 fails for bare well-orders. In order 2 it holds since the objects carry certificates. Order 1 avoids it: the questions of a round do not depend on each other. So the first thing to ask about a new count is whether its rounds are independent questions or build one growing object.

**Order 0 does not fit.** ω^X is well-ordered if X is; the proof turns a set in ω^X into a set in X. Stages go backwards and nothing is saturated. ACA₀ is counted by pulling back, not by collecting.

## 6. Towers of k collapses [sandbox]

`outside/Tower.lean`, outpost 5 for fixed k, as the instance n = 1 of section 5. Levels E₀, …, Eₖ of numbers, one computable relation <. Below the top each point x of level i is the collapse of a term tm x of level i + 1. Points occur in terms (K). Laws, for i < k:
- points of level i that occur in tm x are below x, and have smaller numbers;
- y < x on level i implies tm y < tm x, or y ≤ z for some point z of level i that occurs in tm x;
- what occurs in tm x on another level, or in points of level i that occur in tm x, occurs in x. Nothing occurs in points of level 0.

> `tower`. If ACA₀ proves "whenever V is well-ordered on each level below k, the terms of level k over V are well-ordered", then E₀ has type less than `pto 1`.

- *Proof.* Round i adds to V the accessible points of level i over V. At the end the top is well-ordered, and `down` goes down one level at a time. Each step is the argument of section 2, but only over points whose lower constituents are accessible.
- *k gaps cost k rounds, and |Π¹₁-CA₀| bounds all k together.* No law is missing for more than one gap; the third law, which says that a collapse keeps its lower constituents, is the only new one.
- *Known in outline:* this is how iterated inductive definitions prove the well-order of collapsing functions; compare Freund's equivalence for one collapse.
- **Limits.** The only instance checked in Lean is a trivial one of type ω (`small_laws`, `small_top`); it shows that the hypotheses can be met, not that they are met by an order of interest. That the core of R₁⁺ is a union of such towers was not shown. Its type is `pto 1` by another way (section 9).

## 7. Set witnesses: the second scale [literature, with hand additions]

T proves "there is a well-order X with θ(X)", θ arithmetical. How large is the least true type?

**The question has a published answer.** Jeon (arXiv 2406.03801) defines s¹₂(T), the supremum of the least ordinals at which provable pseudodilators break down. Values there, Theorem 4.15, credited to Aguilera and Pakhomov, and Proposition 4.16 [read today]:

| T | s¹₂(T) |
|---|---|
| ACA₀, ATR₀ with bar induction | ω₁^CK |
| Π¹₁-CA₀, also with bar induction | ω_ω^CK |
| Π¹₂-CA₀ | sup of σₙ, where σₙ is the least end of a chain of n ordinals with L_{α₀} ≺_{Σ₁} L_{α₁} ≺_{Σ₁} … |

The paper asks for the value for Π¹ₙ-CA₀, n ≥ 3, as an open question (8.1).

**Two additions [hand].**
1. *The scales agree.* For Σ¹₂-sound T ⊇ ACA₀, the supremum of the least types of set witnesses is s¹₂(T). Given D, let X be α together with a descending sequence in D(α). Given θ, let D(α) be the tree that looks for X, for Skolem functions of θ(X) and for an embedding of X in α.
2. *Upper bounds need one β-model only*, and no count: if M is a β-model of T, then X exists in M and is a true well-order, so its type is below the height of M. (The same argument is in the paper.) *Large values cost nothing:* for each computable well-order g, logic proves "there is X that is g, or X is empty and comes with a descending sequence of g"; only the first is true. So already weak theories reach every ordinal below ω₁^CK.

**Answers to outpost 3.** The Σ¹₂ ordinal is the right scale. For Π¹₂-CA₀ it is attained by "a finite chain of one relation ≺_{Σ₁} is realized". What separates the scales is the form of the witness: an index with a Π¹₁ property gives |T| (section 1), a set gives s¹₂(T), and nothing in between is saved by θ being simple.

*A case that looks small:* if θ is arithmetical and depends on the order type of X alone, then the least type is below ω^ω, for every T. For θ is then a computable infinitary sentence of finite rank (effective López-Escobar theorem [memory]), and such sentences do not separate types that agree modulo ω^r, for some finite r. So large values come from the additional set, not from the order.

## 8. Second climb: dead ends and checks

- *Order 0 as a saturation count:* does not fit (section 5).
- *"k + 2 models are necessary":* false as a general statement for n ≤ 2, where Π¹ₙ comprehension gives a round without models.
- *A scale between |T| and s¹₂(T) for simple θ:* the example with g in section 7 kills it.

Saturate, Tower: compiled on the T14, axioms propext, Classical.choice, Quot.sound, no sorry; kernel replay (`leanchecker`, without `--fresh`): EXIT 0. They need `WitnessSide.lean` and the files of `../../count-test/outside/`.

## 9. Orders 1 and 2 in one file [sandbox]

`outside/CoreOne.lean`:
- **`cores_pto`: the core of R₁⁺ has type `pto 1`, the core of R₂⁺ has type `pto 2`.**
- `oneInf_pto`: Wilken's 1^∞ is `pto 1`. `core_pure_two_pto`: the core of R₂ without addition has type `pto 1`, too.

Order 1 comes from `CompensOne.sameTypes` and `pto_matrices`, by comparison with the matrices of two rows, not by a count by reflection. Ten modules were missing on the T14; they were built there from the same sources with `tools/t14.sh build`.

## 10. Growing rounds and independent questions [Lean]

Outpost 9. `LogicUnity/CrossRepo/RoadFoothillRounds.lean` (mathlib only). States form a preorder; a state answers tasks 0, 1, 2, …, and answers persist. A growing round passes, for one task after the other, to a larger state with an answer, if there is one. The question was when independent questions about the first state X can replace it. It splits into three.

1. **Do the choices matter?** `sat_iff_stable` (if increasing sequences of states have upper bounds): all saturated states above X answer the same tasks if and only if no state above X destroys a task that has an answer above X. Then "has an answer above X" gives the result (`sat_eq_can`).
2. **Which tasks can be answered?** Independent questions are always enough (`decisions`). Ask for each *finite set* F of tasks whether some state above X answers all of F. From these answers one gets, without any growing state and without limits, a maximal set G of tasks with all finite parts answerable.
3. **Is there one state that answers all of G?** Only this needs a law on limits. `Lin.no_state`: well-ordered sets of rationals, with the tasks "the point q is there". All tasks are independent, all finite sets of them have answers, nothing is ever destroyed, and no well-ordered set answers all.

**When limits of well-founded relations exist.**
- `wf_of_stable_rank`: if each point changes its rank finitely often. `Down`: bounded ranks are not enough (all ranks finite at each stage, and the union descends for ever).
- `limits_wf`: always, if each step is *conservative*, that is, old points keep their ranks. End extensions are a special case.
- `one_state`: so if each answerable task keeps a conservative answer, one well-founded state answers all of them.

**Correction to section 5.** "Independent or growing" was not the right line. Independence settles the answers, never the existence of a common state (point 3 has both). The right question is **what the harvest uses**. If it uses only which tasks have answers, or finitely many at a time, no law on unions is needed; the towers of section 6 are of this kind. If it uses one state that has all answers, the law is needed, and conservative answers are a sufficient condition for it.

## 11. Provable disjunctions, and names for witnesses [sandbox; the negative part by hand]

Outpost 7. `outside/Names.lean`. T = `theory n` with all true arithmetic. "C is not well-founded", for computable C, is a Σ¹₁ sentence, and by Kleene's normal form each Σ¹₁ sentence is of this kind. `Provable n A`: T and one true sentence of this form prove that A is well-founded (finitely many can be joined to one, by the product of the relations).

- **`provable_iff`: for computable A, `Provable n A` holds if and only if A is well-founded with ranks below some β < `pto n`.**
- **`names`: if T and a true Σ¹₁ sentence prove "for some e, R_e is well-founded", then `Provable n R_e` for some number e.** So the Π¹₁ part of T with all true Σ¹₁ sentences has the numerical existence property.
- **`disj`**: in particular the disjunction property.
- `fm_of`: arithmetical formulas of the outside language are formulas of ours. So a proof about an outside presentation can be used in all models with true arithmetic.

*Proof of `provable_iff`, right to left.* Take an order W that T proves well-founded and that is longer than A. "There is an increasing map from A to W" is true and Σ¹₁; its attempts are finite lists. In a model where the attempts are not well-founded there is such a map.

**Without the Σ¹₁ sentences both properties fail, for n ≥ 1 [hand].** There are computable A and B, both well-founded, such that T proves "A or B is well-founded", but neither of the two.
*Proof.* T proves that the set H of true arithmetic exists, and decides each sentence "k ∈ H" correctly. T itself is recursive in H. So Rosser's argument works for T, with sentences that are arithmetical in H; T proves these equivalent to Π¹₁ sentences and to Σ¹₁ sentences. Let ρ be true and not provable in T, and let δ be undecided in T + ¬ρ. Then ρ ∨ δ and ρ ∨ ¬δ are true, their disjunction is provable, and neither is: a proof of ρ ∨ δ would decide δ in T + ¬ρ. Write both as "A is well-founded" and "B is well-founded". ∎
By `witness` one of A, B has ranks below some β < |T|. So **a small rank does not make a well-order provable, even with all true arithmetic; what is missing is exactly one true Σ¹₁ sentence, an embedding.**

**What this says about counts.** A count that cannot name its witness loses nothing but such an embedding. The ordinal |T| never sees the difference.

*Not searched:* the literature on existence properties of this kind. That |T| does not change under true Σ¹₁ sentences is standard (Kreisel).

## 12. Third climb: checks

`RoadFoothillRounds` and `RoadFoothillCollapse` (section 2, now with namespace `LogicUnity.FoothillCollapse`) are in the library, built with `tools/build.sh`, and in no root file. CoreOne and Names: compiled on the T14; kernel replay (`leanchecker`, without `--fresh`): EXIT 0. Axioms everywhere propext, Classical.choice, Quot.sound; no sorry.
