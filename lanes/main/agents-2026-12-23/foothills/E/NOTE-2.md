# Foothills E, second climb: collapsing functions with addition, and the number of steps

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-e2`. Lean: `RoadFoothillLadder` (on `RoadFoothillStage`; axioms propext, Classical.choice, Quot.sound). [hand] proofs have no second reader. E and I are not treated and none of this was tried on them. No literature search.

S is the first stage, K the stage with parameters, as in `NOTE.md`.

## 1. A collapsing function beside + and ω^x (outpost 7)

M is the set of ordinals below an epsilon number λ. Relations: <, the colour "≥ Ω", the graphs of + and of x ↦ ω^x, and the graph x = ψ(y) for y ≥ Ω, where ψ is weakly increasing with values below Ω. Suppose that S exists.

> **Theorem.** S = K iff ψ is constant from some point below S on.

**"Only if" needs nothing about the language** [Lean, `par_col`]: if copies keep the colour and the graph of ψ, whatever else they keep, a stage with parameters lies above the last growth of ψ. So addition is no third reason for equality: it cannot carry the information of ψ(S) into the core.

**"If"** [hand]. Let ψ be constant from b < S on.
1. *S is closed under + and ω^x.* Let x < S. Some tuple P below S has only copies that reach x. Let m be its greatest point. Copy P with ω^m added: the copy of m is at least x, and its power lies below S. For + use that S is closed under ω^x and that x + y < ω^{max(x,y)+1}; x+1 < S follows in the same way.
2. *Terms.* Every ordinal is a term in +, ω^x over epsilon numbers, by its hereditary Cantor normal form. Let e₁ < … < eₙ be the epsilon numbers ≥ S that occur in the points of a given tuple Z. The epsilon numbers below S that occur stay as they are. By 1, a point of Z is ≥ S iff some eᵢ occurs in it.
3. *Copy.* Let t < S lie above b, Ω and all parts below S of the points of Z. Take P that reaches t, and copy P ∪ {e₁, …, eₙ} below S. The picture contains ω^{eᵢ} = eᵢ. So the copies e′ᵢ are epsilon numbers with t < e′₁ < … < e′ₙ < S.
4. *Substitute* e′ᵢ for eᵢ in the points of Z. Order, + and ω^x of terms depend only on the order of the epsilon numbers in them, so they are kept. Points below S are fixed. A point ≥ S goes to a point ≥ e′₁ > b, so its value under ψ stays the same. ∎

**What addition does change: the place of S.** Let ψ be the usual function that names the Bachmann–Howard ordinal: ψ(α) is the least ordinal not in C(α), the closure of {0, Ω} under +, ω^x and ξ ↦ ψ(ξ) for ξ < α, with Ω = ω₁. It grows up to ε_{Ω+1} and is constant from there on.

| Language | S | K | |
|---|---|---|---|
| <, colour, graph of ψ | ≤ Ω·ω | ε_{Ω+1} + ω | **S < K** |
| the same with + and ω^x | ε_{Ω+ω} | ε_{Ω+ω} | **S = K** |

*First line* [hand]. For ψ(Ω(n+1)) ≤ δ < Ω one has ψ(Ωn+δ) = ψ(Ω(n+1)), since C(Ω(n+1)) has no element from Ωn+δ up to Ω(n+1). So there are infinitely many blocks below Ω·ω, one after the other, on each of which ψ is constant, with increasing values. A tuple groups its points ≥ Ω by their values; send the groups into different blocks and the other countable points between the values. So S ≤ Ω·ω, and ψ still grows there. For K: by `par_col` K > ε_{Ω+1}; the points ε_{Ω+1}+n can be fixed one by one, so K ≥ ε_{Ω+1}+ω, and there it holds.
*Second line* [hand]. n different epsilon numbers ≥ Ω are a picture, so S ≥ ε_{Ω+ω}. Below ε_{Ω+ω} there is room for every tuple by step 4, since ψ is constant from ε_{Ω+1} on.

**Reading.** A collapsing function grows as far as the functions reach under which it is closed. If the language contains these functions, a picture can speak of points that are closed under them. Then S lies past the last growth, and S = K. If the language is poorer than the closure, S stays below, and S < K. This is shown for the two lines above only. I expect it for other closures (for example with x ↦ ε_x in the closure and only +, ω^x in the language: S < K) [conj].

## 2. The number of steps from S to K (outpost 6)

S₀ = S, and S_{n+1} is the least point such that every tuple has a copy below it that fixes its points below Sₙ. Then K is the supremum of the Sₙ.

> **Bound** (`steps_le`) [Lean]. Let the relations be any number of colours, and c partial functions with visible domains, weakly increasing on their domains, with x ≤ f(x), given by "f(x) ≤ y". Then **K = S_c** at the latest.

*Proof.* If Sₙ < S_{n+1}, then some f has a parameter q < Sₙ with Sₙ ≤ f(q) < ∞, as otherwise the far region looks the same from everywhere (`jump`). For this f no point d ≥ Sₙ has a value: otherwise copy d and f(d) below Sₙ with the copy of d above q; by monotony f(q) < Sₙ. A later step needs such a parameter, too. If it lies below Sₙ, its value is already below S_{n+1}. If it lies above, it has a value, and f is excluded. So each step uses up one function. ∎

> **Sharp** [hand]. For each c there is such a system with K = S_c and S₀ < S₁ < … < S_c.

*Construction.* M = A₁ V₀ A₂ V₁ … A_c V_{c−1} V_c and one last point. Each A_i has type ω+1 and all its points are in the domain D_i. Each V_i has type ω: it lists all finite admissible pictures in the colours D_{i+2}, …, D_c and "none" as blocks, one after the other; values that a picture leaves open are put at the end of its block. *Admissible* means increasing values with x ≤ f(x). The n-th point of A_i has as value the n-th place of V_{i−1}; the last point a_i of A_i has the first place of V_i. Then S_i is the end of V_i. For given a tuple, move a_{i+1} to a late point of A_{i+1}, and the points ≥ S_i to a late block of V_i such that the value of the new parameter falls at the right place of the block; everything else below S_i stays. Conversely a_i forces copies into V_i, and long chains without colour go up to its end. For c = 1 this is the example of two copies of ω+1 with a longer second part.

> **No bound without monotony** (`Tower.main`) [Lean]. There is a well-order with one colour and one binary relation, of the form g(x) ≤ y with one partial function g, and points s₀ < s₁ < …, such that S_i ≤ s_i for all i, but no point is a stage with parameters.

With one more point on top, K is this point, and it is not reached in finitely many steps. The construction is the one above with one colour for all A_i: the words then need values of g that are not increasing.

**What this says.** The question "how far is K from S" has an answer that can be read off the language if the relations are monotone thresholds: at most one step for each function. Such systems are closed under minima and medians of copies, so least copies exist and one parameter at a time is enough (`NOTE.md`, 2). One function without monotony destroys the bound.

## 3. Left open

- Can the ladder be infinite when copies are closed under minimum, with finitely many relations? The tower is not closed under minimum, as far as I see [not proved].
- The conjecture on closures at the end of section 1.

## For the log

26 December 2026, foothills E, second climb (lane E): with + and ω^x beside a weakly increasing collapsing function ψ, S = K iff ψ is constant from some point below S on ("only if" in Lean, for any richer language); for the Bachmann–Howard ψ the stages are equal with + and ω^x and different without them [hand]. Steps from S to K: at most one for each function if the relations are monotone thresholds (`steps_le`) [Lean], sharp [hand]; no bound for one function without monotony (`Tower.main`) [Lean]. E and I not treated.
