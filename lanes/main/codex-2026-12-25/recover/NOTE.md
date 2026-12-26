# RECOVER on arbitrary points

25 December 2026, Codex. Rows 12 and 24, following `N:integrate-gemini-12` §3. All results concern strong movers at arbitrary limit ranks, possibly different ranks and universes. The Lean modules under `lean/LogicUnity/CrossRepo/` have prefix `CodexRecover`.

## Signed observations at two points

**`Two.two_words` settles any two mixed words**, with application and composition both allowed. There is no shift, critical point or separation premise. This covers both examples left open in §3. `Two.common_iff` also transfers simultaneous strictly moving agreement of every finite family.

**`Both.signed_chains` allows all the labels aᵏ and aᵏ ∘ b simultaneously**, for arbitrary mixed a,b and k ≥ 0, with identity implicit. For crit a ≤ crit b, `Tower.signed` gives a larger family. Start with these two chains. At each step replace C by all aᵏ ∘ (a · u) for u in C, keeping pure powers. Any fixed number of steps is allowed. The theorem covers arbitrary subfamilies, including the entire infinite family and equivalent descriptions of the maps.

* When b(x) belongs to the a-orbit of x, projection preserves all equalities and distinctions between the two chains. If every point admits some exponent, pair each point with crit a. Injectivity forces one exponent globally, which transfers as equality of maps. Thus disjoint chains also have a disjoint copy (`Chains.uniform_power`). An input fixed by a is handled by projection.
* `Sample.sample_below` supplies the induction step. If x < a(r), some t < r has the full order on **all** words u at t equal to the order on a · u at x, including identity. This uses countable completeness and JointPins’ application test.
* Inside the range of a, use its preimage. Outside, all lifted outputs stay outside and different exponents cannot meet. Copy the sample at s and pair a(s) with crit a. Every lifted letter fixes the latter coordinate. `Power.first_power` works at the least failing input for arbitrary finite sets of tails u with crit u ≥ crit a.
* `Lift` and `Family` preserve upper bounds at every inverse threshold up to a common critical ceiling. A required bound x < θ gives x < a(preₐ θ), enough to sample below the weak inverse. Pairing with the projection adds all lower bounds (`Tower.exact_copy`). This preserves loops at the upper endpoint. When no edge joins distinct points, natural-number tags paired with the projection suffice for arbitrary labels and every finite arity (`Tags.no_edge`).

## Tools and reductions

* `Ordinal.ordinal_label` adapts bounded coding from [Laver, p. 14](https://arxiv.org/pdf/math/9204204#page=14). Push a labelling of a bounded rank far enough forward that words of equal shift agree on the labelling data. Equality on any chosen object then amounts to equality on an ordinal. Pair witnesses and separate shifts with a high critical orbit point. One arbitrarily high ordinal distinguishes every two different maps in a finite list (`separates`). This reduces the two-word case to moving agreement (`Pairs.two_iff_coinc`).
* `Cuts` transports all lower bounds preᵤ(crit v) ≤ x, where preᵤ takes the least input reaching or crossing its argument. Dot’s weak inverse transport makes this family stable under forward words and weak inverses. Its least strict upper bound in the target commutes with every word into Dot’s lower action and preserves movement. Its ordinary supremum gives a monotone map commuting with **actual** actions, because every mover preserves bounded countable suprema. These projections compose and reflect every critical test (`Projection.proj_act`, `proj_comp`).
* `Join` pairs ordinals x,y by m³ + ((m+1)x+y), where m is their maximum. It is injective, strictly increasing in either coordinate and equivariant. For fixed finite labels and points, weak order plus positive edges can be paired with separate witnesses for each required distinction. `Kernel.signed_iff_reflects` reduces the two-point question to implications between positive equations.
* For all finite label sets, `Rules.two_iff_tests_from` leaves **one equality class and one missing label** among the first 2ⁿ left powers. Only the common output must be below γₙ. For all arities `Weak.atlas_iff_transfer` and `recover_iff_transfer` need weak comparisons on a chosen subset of live powers and one disequality there. Projection supplies exact liveness.
* Equivalently, copy the finite equality profile at one input. A common left multiple d reads every pairwise equality as an edge from x to d(x). Full inclusion additionally needs the strict directions (`Profile.two_iff_copies`, `full_iff_copies`).
* No smaller point shares a forward image with a least failing x. Writing t for its projection within the same rank, 0 < t < x and t·x = x for ordinal multiplication. Otherwise divide by t and copy the smaller quotient and remainder independently. For equality profiles x must also be additively principal (`Division.first_two`, `first_full`). Pairing the projection with every critical point ≤ x gives one target point matching all critical tests and outside the range of every word moving it (`Root.universal`). This can break required equalities.

## Further comparisons and residual

Write N₁ = z and Nₖ₊₁ = Nₖ · z. From crit z on, N₅ and N₆ never meet z ∘ z, and N₇ is below the composition cube (`Fifth.fifth_ne_square`, `Sixth.sixth_ne_square`, `seventh_lt_cube`). The proofs use gaps at cuts of known regular cofinality and transport of agreement below a bound.

Rows 24 and 12 remain open for unrestricted families and full atlas equality. In particular the reductions leave partial coincidences among three or more arbitrary words. Critical tests alone can lose distinctions (`DotRecoverFullNamedBandObstruction`).

Checked each module with `lean -j2` and `#print axioms`. The adjacent logs show only propext, Classical.choice and Quot.sound for the printed results. No enumeration run.
