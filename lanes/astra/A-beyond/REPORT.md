# Track A beyond Λ

**PROVED.** A nine-row pattern has exact raw rank Θ = ω^(Λ·ω) = Λ^ω. A scoped term class extending `TailTerm` has exactly the raw ranks below Θ. Every rank of the four-K pattern F(4) and of Q′ is at least Θ·2. Every rank of Qi’s BO pattern is at least Θ·2 + ω. The exact rank and existence statements below use the repository’s `HasRankRaw`. The lower bounds on F(4), Q′ and BO assume a rank of the indicated input. All Lean identifiers introduced here are relative to `LogicUnity.Lanes.AstraA2`.

| Literal rows after the base | Result | Theorem |
|---|---|---|
| D = N(0) N(3) C(3,4) T(3,4,5) K(3,4,5,6) K(3,4,5,6) | Λ, also as an additive contribution over a stable ranked prefix | `rank_doubleBlock` |
| D followed by N(3), a leaf on the root | Λ·ω | `raw_crown` |
| D followed by N(4), a leaf on the owner | **Λ^ω** | `raw_ownerLeaf`, `ownerLimit_eq` |
| Three bare K siblings, F(3) | Every rank ≥ Θ | `flat_three_lower` |
| Four bare K siblings, F(4) | Every rank ≥ Θ·2 | `flat_four_lower` |
| Q′, one K followed by its child N(7) | Every rank ≥ Θ·2. Its rank exists exactly when all the F(d) ranks exist and then equals their supremum. | `child_four_lower`, `child_rank_iff` |
| BO | Every rank ≥ Θ·2 + ω | `bo_lower_strict` |

## Two K siblings and the exact range

**PROVED.** In `OwnerForest`, start with any old `TailTerm`. Each further root has n child nodes, each an owner with one unit and one marker bearing two successive bare K children. A U5 child forest k follows those owners under the same root. The new root adds

$$
\omega^{\Lambda\cdot n+t_5(k)}.
$$

`OwnerForest.rank_iff` proves the valuation on literal rows. `ownerForest_raw_range` identifies its range with α < Θ. For surjectivity, split off the final Cantor summand ω^c. Since c < Λ·ω, dividing by Λ gives a finite quotient n and a remainder below Λ. The earlier lane's U5 surjectivity realizes that remainder by k. The nine-row endpoint itself has a complete rank derivation. [Range theorem](../../../lean/LogicUnity/Lanes/AstraA2/ScopedRange.lean) · [Endpoint](../../../lean/LogicUnity/Lanes/AstraA2/Endpoint.lean)

The ninth row determines what E duplicates. With N(3), E(m) gives 2ᵐ disjoint roots, each adding Λ. With N(4), E(m) gives one root with 2ᵐ owners. The latter ranks are ω^(Λ·2ᵐ), cofinal in Θ. `Layout.adds_withKids` proves a general substitution law. Suppose a finite root block shifts with its index, obeys the entry bounds of `Layout`, preserves completion-stability, and adds ω^δ over every stable ranked prefix beginning with the base. Appending U5 children k inside that root gives ω^(δ+t₅(k)). In the induction on a U5 rank derivation, the final child-leaf case becomes a limit over repeated whole blocks. `Layout.adds_withOwner` then shows that one more double-K owner changes δ to δ+Λ. It computes the raw M image of the second K and every E approximant of that image. [Block copying](../../../lean/LogicUnity/Lanes/AstraA2/Layout.lean) · [U5 children](../../../lean/LogicUnity/Lanes/AstraA2/Grow.lean) · [Double-K owners](../../../lean/LogicUnity/Lanes/AstraA2/Owners.lean)

A simpler extension, `Several`, allows arbitrary successive additions of a U5 root forest, D, or D followed by N(3), from any `TailTerm`. Its exact range is α < Λ·ω². The respective additions are t₅(x), Λ, and Λ·ω. [Several.rank_iff and several_raw_range](../../../lean/LogicUnity/Lanes/AstraA2/Several.lean) · [Rank of D in context](../../../lean/LogicUnity/Lanes/AstraA2/Blocks.lean) · [Repetition](../../../lean/LogicUnity/Lanes/AstraA2/Repeat.lean)

**Standard-notation reading.** Taking the earlier lane's ternary reading Λ = φ(ω,0,0), the proved endpoint reads φ(ω,0,0)^ω. Lean proves the powers and the strict inequality Λ < Θ using the intrinsic common-fixed-point definition of Λ. This reading locates the endpoint. The ordinal of Q′ could be considerably larger. [Earlier notation convention](../../../tracks/A-reflection-algebra/notes/A-R34.md)

## Four copies and LU-A-C12

**PROVED.** At a terminal marker site let r be the previous roots, i the owner's earlier items, l the preceding unit forest, and k the marker's preceding ordinary children, in their U5 placement classes. For every d ≥ 0, M on d+1 consecutive bare local K children keeps d of them. It replaces the last with an ordinary child of the marker carrying a relocated copy of i. `Flat.Site.M_rows` and `rank_iff_replacement` give the literal output and rank equivalence. With two K and i empty the rank is exactly Λ for every r,l,k (`two_empty`). For an empty owner and k empty, the next E(m) repeats the entire remaining marker 2ᵐ times for every d. If i ends in an ordinary leaf, E(m) instead repeats the materialized child with that leaf removed, preserving all d earlier K. These equations include every finite owner used in the four-K test. [M and rank equivalence](../../../lean/LogicUnity/Lanes/AstraA2/Flat.lean) · [E_empty and E_owner_succ](../../../lean/LogicUnity/Lanes/AstraA2/Four.lean)

**EXECUTED.** Five four-K inputs with s = 0, 1, 2, 3, 5 ordinary leaves on the owner. The script compares five M images and all 25 E images at m = 0,…,4 against literal rows and steps. For s = 0 the latter have 2ᵐ three-K markers. For s > 0 there is one marker with three K followed by 2ᵐ ordinary children, each carrying s−1 leaves. Under C12's iteration reading, the corresponding indices over B₃ are 2ᵐ and ω^(ω^(s−1)·2ᵐ), respectively. Both sequences have positive-m supremum ω^(ω^s), as predicted. The computation checks the indices through the row shapes. A numerical value for the three-K operation is unnecessary for this comparison. [Script](test_flat.py) · [Actual indices](four-k.json)

**PROVED about the proposed operators.** `Operators.B` implements the stated transfinite iteration with pointwise suprema. B₁ = push. For every expansive g and every s, B_d(g)(s) increases strictly with d. With g₀(s)=s+ω^s, B₂(g₀)(0)=Λ and B₂(g₀)(s)>Λ whenever s>0. More strongly, B₃(g₀)(0) is at least the *next* common fixed point of all the fₙ above Λ. `four_scale_test` gives Θ·2 < B₄(g₀)(0), so the proposed fourth value clears the independently proved row bound. [Definitions and proofs](../../../lean/LogicUnity/Lanes/AstraA2/Operators.lean)

**CONJECTURE.** Under C12 the intrinsic candidate for Q′ is

$$
\Xi=\sup_{d<\omega}\omega^{\omega^{B_d(g_0)(0)}}.
$$

`Operators.child_of_flat` proves the implication from the predicted raw ranks at all positive dyadic counts to this exact rank. Independently, `child_rank_iff` shows that an actual rank of Q′ is equivalent to a family of actual ranks for *every* finite flat pattern with the prescribed supremum. The nondyadic counts enter by stable-prefix extraction, and `ranked_flats_mono` proves monotonicity of the actual ranks. Establishing rank existence or identifying these ranks with B_d for d ≥ 3 remains open. A raw rank of F(3) below the next common fixed point above Λ would falsify C12. A raw rank of exactly Θ·2 for F(4) would also falsify it. Neither finite-index consistency nor the one-sided inequalities decide whether Ξ is the small Veblen ordinal or stays inside ternary Veblen notation. I have no calibrated standard-notation reading for Ξ. [Exact reduction to all finite counts](../../../lean/LogicUnity/Lanes/AstraA2/FlatLimit.lean)

## Prefix extraction and the named pattern

**PROVED.** A prefix P is stable if every suitable row of P has empty completion in every extension of P. From a rank α of any extension of such a P of length at least two, `rank_prefix` extracts a rank β ≤ α of P. This is induction on the literal rank derivation, including the deletion case. A successful copy keeps the input through the penultimate row. A completion after P preserves P and a completion inside P is trivial. For independent U5 forests, `rank_graft` gives the stronger addition law α+t₅(x) after any stable ranked prefix beginning with the base. [Prefix theorem](../../../lean/LogicUnity/Lanes/AstraA2/Prefix.lean) · [Addition law](../../../lean/LogicUnity/Lanes/AstraA2/Suffix.lean)

For F(3), M exposes a child of the marker. E(1) starts a fresh marker. Cut to that marker head, apply M, expand the resulting child of the unit, cut to the new unit head and apply M. The first row of its output after D is N(4). Cutting there reaches the exact endpoint Θ. For F(4), the same operations retain a three-K prefix. Climbing one level further and expanding starts a second three-K root. Applying the first comparison within that copy adds Θ over the ranked three-K prefix. This gives Θ·2 for F(4) and then for Q′ through E(2). The certificates check every case, every expansion index and every prefix-stability condition. [Certificate rules](../../../lean/LogicUnity/Lanes/AstraA2/Descent.lean) · [Descent paths](../../../lean/LogicUnity/Lanes/AstraA2/Witness.lean) · [Four-copy bound](../../../lean/LogicUnity/Lanes/AstraA2/Four.lean)

**PROVED.** The four-row foreign prefix of BO has exact rank ω^ω. Four M moves reach the ordinary three-node chain. For all n earlier BO pairs, put y=5+2n and let X consist of the original third and fourth rows followed by those n pairs. After the base and X, the M image of the last pair at y consists of N(0) at y, N(y) at y+1, and (0,1,2,y,y+1,y+2,y+3)/3. The second M replaces that last row by (y,y+1,y+2,y+3)/1 followed by X with y added to every entry and every step retained. The shifted copy includes the foreign row. These formulas apply to every child of the known E_bo sequence. The rank ω^ω interprets the four-row prefix in terminal position. Substitution of an ordinary three-node chain for the foreign row inside subsequent copies remains unjustified. [Standalone rank](../../../lean/LogicUnity/Lanes/AstraA2/Witness.lean) · [PairMoves.pair_moves](../../../lean/LogicUnity/Lanes/AstraA2/PairMoves.lean)

The first complete pair takes seven M steps to the foreign prefix followed by Q′ shifted to start at row 5. Its rank, if present, is at least Θ. Prefix extraction obtains this pair from BO even though Definition 4.10 omits E(0). With two pairs, the second comparison reaches a shifted endpoint after the ranked first pair, giving Θ·2. Each further pair begins with an independent successor root and contributes at least one more. The positive E children of BO contain unboundedly many pairs, yielding **Θ·2+ω ≤ α** for any raw rank α of BO. The proof compares calibrated endpoints inside both patterns. A direct comparison between the full, presently unknown ranks of BO and Q′ remains open. [Two-pair certificate and unbounded lower bound](../../../lean/LogicUnity/Lanes/AstraA2/NamedBound.lean)

**EXECUTED.** All strings of 1 through 32 complete pairs were checked against both M formulas, giving 64 M equalities. E_bo was also checked at m = 0,…,5. The largest second M image had 133 rows. [Script](test_pairs.py) · [Counts and child lengths](pairs-32.json)

## A nonlocal K at every depth

**PROVED.** Nest d enclosing marker–owner–unit groups, each with empty owner, before an innermost marker. Place a local K on that marker followed by a second K referencing the *outermost* unit triple (3,4,5). Its parent is the innermost marker at row 6+3d. For every d the exact raw rank is Λ. M materializes the empty outer source as an ordinary leaf. E(m) then repeats the innermost local marker–K pair 2ᵐ times. The resulting U5 ranks are below Λ and dominate the original finite rungs even after all d enclosing groups. This supplies a lexical K(d) at every positive depth with another K already present; general captured sources and K with descendants remain open. [DeepCopy.M_external and rank_external](../../../lean/LogicUnity/Lanes/AstraA2/DeepCopy.lean)

## Remaining obstruction

At F(3), M followed by E(1) produces *two two-K markers in the same unit*. The second marker must act on the operator produced by the first. The rank and closure theorems here compose double-K **owners** under a common root. They determine the additive and exponential effects of that placement, while the same-unit operator composition is still unknown. My next target would be that precise two-marker input with a variable incoming U5 operator. To turn its valuation into a rank requires proving the positive-index supremum under composition and tracking the captured owner when M materializes it. The same missing interpretation already occurs among the children required for an exact Q′ rank. C12 survives the tests above.

## Verification

All nineteen modules are in `LogicUnity.Lanes.AstraA2` or its subnamespaces. Each file ends with axiom checks. The four targeted build roots below import all nineteen. The axiom output uses only `propext`, `Classical.choice` and `Quot.sound`, or subsets. The Python commands use the repository root as working directory. [Final build log](verified-build.log)

```bash
source ~/.local/share/python-env/bin/activate
python -B lanes/astra/A-beyond/test_flat.py
python -B lanes/astra/A-beyond/test_pairs.py
cd lean
lake build LogicUnity.Lanes.AstraA2.DeepCopy LogicUnity.Lanes.AstraA2.FlatLimit \
  LogicUnity.Lanes.AstraA2.NamedBound LogicUnity.Lanes.AstraA2.Operators
```
