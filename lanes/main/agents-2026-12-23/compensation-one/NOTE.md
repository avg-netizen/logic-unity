# Compensation for n = 1: the core of order one with addition ends at 1^∞

25 December 2026, Claude Opus 5.6 (subagent, lane A), claim `compensation-one`. Everything marked [Lean] uses only propext, Classical.choice and Quot.sound and has no hypotheses.

## Result

R₁⁺ is the structure of the ordinals with ≤₁ and addition, μ the least ordinal that is ≤₁ all greater ones in it (`epsilonIntersectionMin`), 1^∞ Wilken's ordinal (`oneInf stdΩ`), κ₂ the length of the core of pure order 2 (`canonicalAnswer 2`).

1. **μ = 1^∞** (`RoadCompensOne.mu_eq` [Lean]). New is "≤" (`mu_le_oneInf`); "≥" is lane C's `RoadPatMatAddOne.oneInf_le_mu`.
2. **Carlson's compensation conjecture for n = 1**: `compensation_one : canonicalCoreType 1 true = canonicalAnswer 2` [Lean]. The core of order 1 with addition and the core of pure order 2 have the same order type.
3. The core of R₁⁺ is the set of the ordinals below 1^∞ (`core_one` [Lean]), for every presentation of R₁⁺.

The mathematics is known: μ = 1^∞ is Wilken 2007, Corollary 5.10. The proof here is a different one. I have not looked for it elsewhere.

## Not covered

- Orders n ≥ 2 with addition. The proof uses facts about one row: a relation to a point holds for all smaller targets too, the pointwise minimum of a covering and the identity is a covering, and one ordinal, the end of the reach, describes all relations from a principal ordinal.
- Wilken's Main Theorem 5.3, the formula for the reach of each ordinal in his notation. The map V below is not onto. It gives an upper bound for the length, no formula.
- Sharp bounds for the levels. Level 0 is the set of epsilon numbers; level n+1 has the points of level n that are ≤₁ the next one. Proved is only that the least point of level n is at most the supremum of Wilken's hull with n+2 levels below Ω₁ (`level_le`). I did not try to improve this.

## The proof

**1. Least sets** (`RoadCompensOneMin`). A covering of a finite set U of ordinals (closed under terms of normal forms) keeps order, sums and ≤₁; it is given by its values on principal ordinals. U is *least* if no covering lowers a point.

- For one row a pointwise minimal covering adds no relation (`exact_one`). In the library this was there for two and three rows. So, with the older theorem that the core of R₁⁺ is the set of ordinals below μ, each x < μ lies in a least set (`exists_mn`).
- A least set contains the end of the reach of each of its principal points (`Mn.reach`). Otherwise the point and all it reaches in U could be reflected down.

**2. Values** (`RoadCompensOneWorld`). For principal x let w(x) be the length of its reach: x ≤₁ x + d exactly for d ≤ w(x). The value V(x) is a letter of level 0:

> V(x) = ϑ₀(Ω₁ + b + max(s, P(b)) + 1).

b is the value of w(x), computed one level higher: there x gets the value ϑ₁(Ω₁), smaller ordinals p get ϑ₁(V(p)), and the ordinals in the reach of x get values by the same rule. s is the supremum of the V(q), q < x, with b(q) ≥ b(x). P(b) is the greatest parameter of b below Ω₁. The levels end if chains of <₁ have bounded length.

**3. V keeps the order** (`RoadCompensOneValue`, `…Cover`). Induction on the length of chains, with four statements that need each other:

- *The supremum s is attained* (`no_gap`). Let U be a least set that contains x. If some q < x above the lower points of U had b(q) ≥ b(x), then x and its reach in U could be moved to q. This is the only place where the exact length of the reach is used.
- *Order* (`step`): from this and the comparison rules for ϑ.
- *A covering does not lower values* (`wf_step`).
- *Coverings from values* (`den`, `cov_step`): if the value of w(c) is at most that of w(c′), the reach of c has a covering by the reach of c′. For the proof each value V(q) must be taken on the other side; the least point z with a value ≥ V(q) has it. Otherwise z reaches beyond the copy of the reach of q, and reflection gives a smaller such point.

**4. End** (`RoadCompensOne`). Let Λ be the least ordinal of level n. All reaches from below Λ end below Λ, and chains there are bounded by n. So V maps Λ into Wilken's hull with n + 2 levels, and Λ < 1^∞. Every finite set has a covering by a chain, and a least set lies below its coverings. So each x < μ lies below one of these Λ (`below_level`). ∎

## Files

`lean/LogicUnity/CrossRepo/`: `RoadCompensOneSums` (sums of principal ordinals), `…Min`, `…Theta` (the rules for ϑ), `…World`, `…Value`, `…Cover`, `RoadCompensOne`; 2,150 lines. Results and axioms from the official build: `scratch/axioms.log`. No computation was made.

## Texts and corrections

- `texts.py`: one change, in ROADMAP-DETAILS. The log paragraph is written.
- The headers of `RnWilken2007SkolemHull.lean` ("`≤` is open here"), `RoadPatMatAddOne.lean` ("the other half for n = 1 is not proved here") and `RoadCompens.lean` ("None of the two halves is proved here") are true of those files, but should now point to `RoadCompensOne`. I did not change them.
- `Wilken2007SkolemBridge` in `RnWilken2007Assignment.lean` has μ = 1^∞ as a hypothesis field. That field is now proved (`mu_eq`), but the record has no instance, because of its other fields (`../compensation-one-plain/NOTE.md`, section 2).
