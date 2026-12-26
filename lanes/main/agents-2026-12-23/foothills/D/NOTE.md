# foothills D: two outposts climbed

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
