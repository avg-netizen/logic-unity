# One-start tables and the earlier starts at a wide middle

## Outcome

* **[conj]** The arbitrary one-start statement remains open here, including the crossing with `b < c < d < e`, `T(a,b,d)`, `T(a,c,e)` and `¬T(a,b,e)`. Section 5 gives an equivalent existence lemma in terms of finite tests with an entire set of preservation requirements removed.
* **[Lean]** Every one-start table with a **common cutoff** occurs. Choose any index r and any subset of the indices before r. The chosen rows end exactly at the actual point bᵣ, all other rows are empty, and there are no triples among the b's. The width, number of gaps and length of the subsequent tail are arbitrary. See [CommonEnd.lean](CommonEnd.lean).
* **[Lean]** At a wide middle, the earlier starts are determined by **one threshold**. For the crossing construction there is a single most restrictive earlier start whenever any of them imposes a restriction. See [RoofCut.lean](RoofCut.lean) and [Protected.lean](Protected.lean).
* **[Lean]** The broader TRIPLES conjecture in ROADMAP fails. Two occurring seven-point tables have a nonoccurring intersection, given just nine points with consecutive windows. **[hand]** This rules out recognition by any family of positive Horn implications on the table entries, even an infinite family. The new law uses several starts, so it does not refute the one-start conjecture.

The arguments use the canonical `RecursiveTriples.T`. No measure is used. The infinite tail in `common_end` uses a well-order without a last point, as available for the ordinals. The other Lean results work on any well-order with the stated local hypotheses.

## 1. What a responder tells us about all earlier starts

**[Lean]** Assume `T(a,b,d)` and `b < t < d`. Write ρ for the least u in (a,b] such that every finite test below t admits a response fixing the tested points below a, sending b to a when present, preserving the positive triples and landing strictly below u. Responses can differ from test to test. Then

    for every x < a,    T(x,b,t)  ↔  T(x,a,ρ).

This is `RoofCut.threshold`. The bound exists because b works. For the reverse direction compose a response with bound ρ with a response for `T(x,a,ρ)` on its image. For the forward direction adjoin x,b,t to a test below t and respond using the row to d. The image of t is a roof of (x,a), strictly above all images of the original test. If it ever reaches ρ, use downward closure. Otherwise these image roofs are cofinal below ρ. Indeed, a common upper bound q below ρ would give a strict image bound q for all original tests. Now apply `top_cofinal`. The strict inequality t < d is how we get to test t itself.

**[Lean]** Equivalently for comparisons, if y < a reaches t at b and x < a fails there, some v strictly between a and b satisfies `T(y,a,v)` and `¬T(x,a,v)`. See `separate` and `upper`. **[hand]** In particular all the sets

    S(b,t) = {x < a | T(x,b,t)},    b < t < d and T(a,b,d),

for the same a, even with different b and d, are nested by inclusion. They are columns at a indexed by the linearly ordered thresholds. A proposed witness p in one of these sets brings along every earlier start whose roof at a is at least as high as p's. This also works with unbounded roofs, using inclusion of roof sets.

## 2. A seven-point obstruction to general recognition

**[Lean]** `RoofCut.either_roof` gives the following disjunction on y < x < a < u < b < t < d.

    T(y,b,t) ∧ T(x,a,u) ∧ T(a,b,d)  ⇒  T(y,a,u) ∨ T(x,b,t).

If the second alternative fails, take the separating v of section 1. Since x reaches u, v must be above u. Hence y reaches u.

**[hand]** Number the points from 0. The table consisting of exactly 045, 123, 245, 246 passes the old laws and violates this disjunction. The only downward addition needed is 245. No roof is a start or a middle of another listed triple, so there is no further fusion, fixed-pair or incoming demand.

**[Lean]** The stronger `RoofCut.not_intersection` uses two actual occurrences. Take a clique

    p < q < a < r < u < b < s < t < d

from consecutive windows. Write i and j for the immediate successors of a and b, and P for the starts z of `T(z,a,i)`. Then p,q belong to P. Use the following tuples in the seven positions above.

| Tuple | Selection | Missing alternative |
| --- | --- | --- |
| (y,q,a,u,b,j,d) | y is least in P | T(y,a,u) |
| (p,x,a,i,b,t,d) | x is least in P strictly above p | T(x,b,t) |

Both tuples have all three premises. For the first, `next_trans` gives `T(y,b,j)`. If y reached u at a, its two roofs would give a start below y with middle y by `cofinal_mid_of_two_roofs`. Compose at immediate successors with y's membership in P to contradict leastness. In the second tuple, reaching t at b would likewise put a member of P strictly between p and x. The two realized tables can have other entries. Their intersection retains the premises and loses both alternatives, which suffices.

**[hand]** Every rule with positive premises and one positive conclusion is preserved by intersection, as is a prohibition on a conjunction of positives. Thus the failure is specifically on the intersection side of A-R1463's reduction. This argument does not decide the single-omission side.

## 3. Arbitrarily wide rows with a common last roof

**[Lean]** `CommonEnd.common_end` uses zero-based b indices. Given n, a set J and n+4 consecutive-window points, it produces a and an increasing sequence above a with

    T(a,bᵢ,bⱼ)  ↔  i ∈ J and i < j ≤ n,
    ¬T(bᵢ,bⱼ,bₖ)  for all i,j,k.

In the brief's indexing take n = r−1 and shift J by one. The following are the main steps of the Lean proof.

1. Choose the least a beginning a clique of n+3 points with common external roof D, then the least such D for this a. Write the clique as X₀ = a through Xₙ₊₂. Testing the entire block including D against any `T(a,v,w)` with w > D would give a smaller first point. Hence every row from a ends by D. If a < y < D ≤ v, then `T(y,v,w)` would preserve a and send D to at most y, contradicting leastness of D. Also D immediately follows Xₙ₊₂, since an intermediate point would already work by downward closure.
2. For i < n use the gap (p,q] with p = Xᵢ₊₁ and q = Xᵢ₊₂. For an inactive index use the immediate successor of p. The long row at p blocks that successor as a middle by `wide_blocks_next`, and a successor cannot start a triple.
3. For an active index take the least y > p with `T(a,y,D)`. It is at most q. If `T(y,v,w)` with q < v < D, reflect a,p,y,v. The image s of y lies in (p,y) and satisfies `T(a,s,y)`. By `fixedPair` this reaches w, hence q. The clique row from q through Xₙ₊₂ to D raises it to D, contradicting leastness of y. This is the role of the extra clique point.
4. Append D and its successive successors. Step 1 prevents old selected starts from using any of these as a middle. All appended points are successors. Every chosen positive reaches D and no row from a can pass it.

**[hand]** For a finite tail one can drop the no-last-point assumption. Start with a longer window list, reserving a point H and enough points beyond H for that tail. Minimize a and then D among the blocks with D < H, using the initial clique before H for existence. A row from a past D still reflects the block to an endpoint below H. If its middle v is at most D, the image bound puts the endpoint below v. If v > D, the pin puts it below a. The least-endpoint argument is unchanged. There are enough successors after D by the reservation.

**[hand]** This construction itself cannot give two different positive cutoffs by moving one chosen row past D. In fact no x ≤ a can start a triple reaching above D. The same full-block test would send a below itself. Thus this supply of wide rows does not require an unbounded pair `(p,bᵢ)` with p < a.

## 4. Reducing the proposed mechanism to one bound

**[Lean]** Suppose

    a < q < b < c < d ≤ E,
    T(a,q,b),   ¬T(a,q,c),   T(a,c,E).

Define `Safe(v)` to mean that every x < a with `T(x,b,c)` satisfies `T(x,a,v)`. On a < v < b this condition is either vacuous throughout or is exactly `T(p,a,v)` for a single p < a with `T(p,b,c)`. At the least unsafe v choose a start witnessing unsafety. It fails at every higher v too. This is `Protected.control`. Even without q, `incoming` makes the set of starts below a at b constant from c through E.

**[Lean]** Under the displayed hypotheses `Protected.fits_iff` gives `T(a,b,d) ↔ Fits(a,b,c,d)`. To test Fits, take every finite F below d containing a,b,c. Require the usual increasing response h into b fixing points below a and sending b to a. Preserve all tested positive triples **except** those with middle b and roof at least c. In their place require, for every tested z ≥ c,

    Safe(h(z))   and   T(h(a),a,h(z)).

For necessity adjoin the one controlling p to F when needed. It reaches every such z by `incoming`. The original row from a reaches every such z by `top_down`. For sufficiency the displayed conditions handle all starts at or below a. A start x > a reaching c at b would raise `T(a,q,b)` to c by `incoming`, which q forbids. This exhausts the removed demands. In particular the test never asks whether the candidate row `T(a,b,z)` holds for z ≥ c.

**[hand]** Once `T(a,b,c+1)` holds, section 1 computes the controlling bound from the prefix alone. Compute ρ for tests strictly below c. Among x < a with `T(x,a,ρ)`, use the smallest roof height at a, cutting off the comparison at b. If none restricts images below b, use the original strict bound b. In the bounded case with maximal roof w < b the allowed images satisfy h(z) ≤ w. This is the **first available roof height at or above ρ**, not an independently assignable value. If two proposed witnesses have ordered heights, the one with greater height must also reach E at the other's middle whenever the smaller one is active there.

**[hand]** The fixed starts therefore impose just one bound in this configuration. A prescribed p need not be the controlling one. The moved start h(a) still has to work in the same response as the other images. Also failure at a selected point tests only points strictly below it. For a negative at bₖ one needs a failing finite test **below** bₖ. Merely running out of room when trying to copy bₖ itself would be too late.

## 5. The exact remaining lemma

**[conj]** For every n ≥ 1 there exist points in the following order, with each Iᵢ a nonempty closed interval [Lᵢ,Uᵢ]. Put Lₙ₊₁ = E.

    a < q₁ < … < qₙ < I₁ < c₁ < D₁ < I₂ < c₂ < D₂ < … < Iₙ < cₙ < Dₙ < E.

Require `T(a,qᵢ,Uᵢ)`, `¬T(a,qᵢ,cᵢ)` and `T(a,cᵢ,E)` for every i. In each Iᵢ, for each k from i through n, there is some b satisfying

    Fits(a,b,cᵢ,Dₖ)   and   ¬Fits(a,b,cᵢ,Lₖ₊₁).

This asks for the range of a finite-test predicate in each interval. It involves no requirement that the chosen b's be passive, no unbounded pairs, and no choice of a separate start per row. By section 4, after the initial check through cᵢ+1 one can use the threshold at cᵢ and the roof spectrum at a for all subsequent tests of that b.

**[hand]** This lemma is equivalent to the one-start statement for all sizes.

* Given the lemma, take bᵢ for k = μ(i). Section 4 turns the tests into a positive at Dₖ and a negative at Lₖ₊₁. Downward closure gives exactly the required entries at the selected points. For i < j < l, `T(bᵢ,bⱼ,bₗ)` would raise `T(a,qⱼ,bⱼ)` past cⱼ by `incoming`, a contradiction.
* Conversely use one enlarged one-start table. In each block put Lᵢ, one distinct candidate per k, Uᵢ, cᵢ, Dᵢ in that order. Prepend all q's and append E. Prescribe last selected roofs Uᵢ for qᵢ, E for cᵢ and Dₖ for candidate (i,k). Leave all other rows empty. The resulting occurrences meet the hypotheses of section 4 and give exactly the two tests.

**[conj]** The missing step is the simultaneous existence of those intervals with all the indicated changes from success to failure. The threshold theorem controls the other fixed starts once the prefix exists. It does not establish that these changes can be placed freely.

## Verification

**[Lean]** I ran the following from `lean/`. Each command exited successfully. The printed axiom sets contain only `propext`, `Classical.choice` and `Quot.sound`. Lake also reported existing local changes in dependency checkouts.

```sh
lake env lean ../lanes/astra/R-onestart/RoofCut.lean
lake env lean ../lanes/astra/R-onestart/CommonEnd.lean
lake env lean ../lanes/astra/R-onestart/Protected.lean
```
