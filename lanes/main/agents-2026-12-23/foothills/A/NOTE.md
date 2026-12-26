# Foothills A: what bounds a chain

26 December 2026 · Claude (Opus 5.6), lane A. Map: `PROGRAMME.md`. Lean modules `RoadCrossRootFoothill{Chain,OneFunction,Model,Nontrivial}` in the library, built, no `sorry`, axioms propext, Classical.choice, Quot.sound. No tape occurs. Nothing is claimed to be new; the nearest published results are named.

**Setting.** A set A with one operation, acting on a linear order K with greatest element ⊤. Each a has a point crit a; crit a = ⊤ means "a is trivial". A *chain* is a₀, a₁ = a₀·b₀, a₂ = a₁·b₁, … with any bₙ.

The laws (`Laws`):
- left distributivity, a(bc) = (ab)(ac);
- a moves every γ with crit a ≤ γ < ⊤ up, and fixes ⊤;
- crit(ab) = a(crit b);
- relations "x and y agree below γ", respected by the operation; ab agrees with b below crit a; elements that agree below γ have the same critical point, if one is below γ.

Embeddings of a rank into itself satisfy them.

## 1. Finitely many critical points: algebra is enough [Lean]

- `crit_ne_of_le`: the greatest critical point of a stretch of a chain does not occur at both ends of the stretch.
- `length_lt`: a stretch with critical points in a set of m values below ⊤ has fewer than 2^m members.
- `trivial_or_unbounded`: if there are finitely many critical points below each κ < ⊤, then a chain reaches a trivial element or its critical points are unbounded.

*Proof of the first.* Let κ = crit a₀ be greatest. By coherence bᵢ agrees with a₀bᵢ below κ, so by distributivity aₙ agrees with a₀·B, B = b₀b₁…, beyond κ. But κ is never the critical point of a product a₀·B.

*Published:* for Laver tables the bound is classical (here `TrackA.Foundations`); Van Name's Prop. 3.19 is close to the third point.

**Left distributivity is needed** (`exists_periodic_chain`): a model with three elements has all other laws and a chain that goes round for ever. Two more examples:
- *Increasing maps alone.* Take increasing maps of ω with f'∘f = f∘g and crit f' = f(crit g). With critical points ≤ 2 a chain cannot go round; with critical points ≤ 3 it can, looking at values ≤ 3 only [computation, `chain.py`; not extended to maps on all of ω].
- *Distributivity alone* [hand]. For injections of ω let f·g be fgf⁻¹ on the range of f and the identity elsewhere. This is Dehornoy's distributive operation. Let a₁ be n ↦ n+1 and aₙ₊₁ = aₙ·a₁. Then aₙ₊₁ moves exactly the range of aₙ, and this range lacks one point. So the least moved point is always 0 or 1. What fails is crit(ab) = a(crit b).

## 2. A well-order of critical points is not enough [Lean]

`FoothillModel.exists_bounded_chain`: a model with all laws, monotone action and K = {0, 1, 2, …, ω, ⊤}, in which the chain 1, 1·1, (1·1)·1, … has all critical points below ω. The model is the inverse limit of the dyadic Laver tables; no large cardinal is used.

## 3. For a well-order one function is missing, and only one [Lean]

Say that δ *bounds* a if some infinite chain from a has all critical points below δ. Here only a monotone action and "a moves γ ≥ crit a up" are assumed; no distributivity, no agreement.

`no_bounded_chain_iff`: if K is well-ordered, then no δ < ⊤ bounds anything **if and only if**, whenever δ < ⊤ bounds ab, some ε with a(ε) ≤ δ bounds b.

*Proof.* Take the least δ < ⊤ that bounds some a₀. It bounds a₁ = a₀b₀, so some ε with a₀(ε) ≤ δ bounds b₀. By the choice of δ, ε ≥ δ. So a₀(δ) ≤ δ, but a₀ moves δ up. The other direction is trivial.

*For embeddings of V_λ* [hand]: the condition holds if a respects Σ¹₁ statements over V_λ in both directions (I2). For I3 this short proof does not work as it stands, since a chain is not an element of V_λ. Dougherty's proof works there, with a local measure in place of the least bound. So the choice of the measure decides which hypothesis is used.

## 4. The cost sits in "no product is trivial" [Lean]

`nontrivial_iff`: there is a nonempty model of the laws without trivial elements and with finitely many critical points below each critical point, **if and only if** every one-generator term is nontrivial in some dyadic Laver table. The right side is equivalent to the totality of Laver's function and not provable in PRA (Dougherty–Jech). For algebras acting on ℕ by increasing maps the library already had one direction (`RealizeHullLeast.levels`).

So 1 and 4 divide the work: chains stop or grow for free; that nothing becomes trivial on the way is all that the strong hypothesis pays for, and no toy model gets it cheaply.

## 5. Is coherence needed? [computation]

Dropping one law at a time (`indep.py`, all models with up to 4 elements and 4 values in K; up to 5 elements for the last two): cycles of nontrivial elements appear without distributivity, without "moves up", without crit(ab) = a(crit b). None appear without each of: a(⊤) = ⊤, the two congruence laws, coherence, "agreeing elements have the same critical point".

With no agreement relation at all, but "a fixes the points below crit a" added (`coh.py`): no cycle of length 2 to 5 with up to 7 elements and 5 values, and none of length 2 to 8 with 8 elements and 5 values. None either of length 2 to 8 with 8 elements and 6 values. The search with 9 elements was stopped by me early. Open; no proof found.

## 6. Limits and dead ends

- No statement here is about tapes, and none gives a rank.
- Result 3 replaces elementarity by one condition; it does not say how to get the condition.
- Looking for a cheap algebra without trivial elements is a dead end, by 4.
- Looking for a combinatorial proof with increasing maps only, without distributivity, is a dead end from four values on, at least for values cut off at the bound.
