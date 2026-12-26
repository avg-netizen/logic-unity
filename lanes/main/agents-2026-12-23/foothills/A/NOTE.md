# Foothills A: what bounds a chain

26 December 2026 · Claude (Opus 5.6), lane A. Map: `PROGRAMME.md`. Lean modules `RoadCrossRootFoothill{Chain,OneFunction,Model,Nontrivial}` (first climb, sections 1–4) and `…{Bare,Sharp,Measure,Alternate}` (second, 5–7) in the library, built, no `sorry`, axioms propext, Classical.choice, Quot.sound. No tape occurs. Nothing is claimed to be new; the nearest published results are named.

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

## 5. The agreement laws are redundant [Lean]

`FoothillBare`: `Bare` has left distributivity, "a fixes the points below crit a", "a moves γ with crit a ≤ γ < ⊤ up", a(⊤) = ⊤ and crit(ab) = a(crit b), and nothing about agreement. The theorems of section 1 follow: `length_lt`, `trivial_or_unbounded`, `no_cycle` (needed: finitely many critical points below the bound).

*Proof.* Identify x with tx for all trivial t. This is a congruence; the one step that is not obvious is (tx)b ~ ((tx)t)((tx)b) = (tx)(tb) = t(xb) ~ xb. Then let x and y agree below γ if rⁿx ~ rⁿy for some n and some r with crit r ≥ γ, where rⁿx = r(r(…(rx))). Coherence: aⁿ(ab) = (aⁿa)(aⁿb), and aⁿa is trivial for large n, so aⁿ(ab) ~ aⁿb. If critical points are not finite in number, cut off at the bound first.

*What is needed.* Without left distributivity: a cycle with three elements. Without "a fixes the points below crit a": a cycle with four (`FoothillSharp.fix_needed`). Without "moves up" or without crit(ab) = a(crit b): one element [computation]. Without a(⊤) = ⊤: no cycle up to 6 elements and 4 values [computation]; open.
The idea of defining agreement by powers of r is Van Name's (his section 2, for permutative systems).

## 6. Local measures [Lean]

`FoothillMeasure`. Dougherty's proof uses this, as a table of laws:
- `Escape`: if crit a < γ < ⊤, some δ < γ has a(δ) ≥ γ. For embeddings this is Kunen's theorem.
- `Measure`: a well-founded size(a, γ), for "good" γ, such that size(b, δ) is small for γ if δ < γ; place(a, γ, β) < size(a, γ) for small β; and size(ab, γ) ≤ place(a, γ, size(b, δ)) if δ < γ ≤ a(δ).

`Measure.no_chain`: these laws exclude chains below a good γ < ⊤. No other law is used. Taken alone they carry no information on where a measure comes from: in any system without such chains the rank of a in the tree of chains is a well-founded size that falls along products [hand].

**First test: which law does the model of section 2 violate?** `escape_iff`: *it satisfies `Escape` if and only if Laver's function is not total.* So if the function is total, the model fails already at `Escape`; if not, `Escape` holds and there is no measure at ω.
Consequence, `total_of_escape_principle`: a proof that the laws, a monotone action, a well-order and `Escape` exclude bounded chains would prove that Laver's function is total. So the measure cannot be dropped cheaply.

**Is there a system with a measure that does not come from embeddings?**
- *Yes, for any well-order of critical points* (`orderLaws`, `orderMeasure`, `escape_order`): a·b = b if b < a, and ⊤ otherwise (the order as a Heyting algebra, an example of Van Name's). All laws, `Escape` and a measure hold. But most products are trivial.
- *Without trivial elements the cost is always the same.* `chains_iff`: a system without trivial elements in which every chain passes every critical point exists if and only if Laver's function is total. This holds for every order type of critical points. So section 4 does not depend on finiteness, and infinitely many critical points below one another buy nothing.

## 7. Two players against one [Lean]

`FoothillAlternate`. Van Name calls a system *permutative* if each alternating sequence y, x, xy, (xy)x, … reaches a left identity (and left identities form a left ideal). His Problem 10.6 asks whether then all chains in finitely generated parts reach one; he conjectures that they need not.
- `alternate`: `Bare` and "powers of r make everything trivial that has no smaller critical point" give the condition on alternating sequences.
- `permutative_of_not_total`: if Laver's function is not total, the inverse limit of the dyadic tables is permutative, and the left powers of its generator never reach a left identity.
- `total_of_permutative`: so a proof that permutative systems have no such chain would prove that Laver's function is total. In other words, refuting his conjecture is at least as hard as that. Proving it is not touched by this.

## 8. Limits and dead ends

- No statement here is about tapes, and none gives a rank.
- `nontrivial_iff` and `chains_iff` are stated with the agreement laws; I did not restate them for `Bare`.
- Result 3 replaces elementarity by one condition; it does not say how to get the condition.
- Looking for a cheap algebra without trivial elements is a dead end, by 4.
- Looking for a combinatorial proof with increasing maps only, without distributivity, is a dead end from four values on, at least for values cut off at the bound.
