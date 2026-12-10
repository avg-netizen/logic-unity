# Track A · two markers in one unit

**PROVED.** A marker with d bare local K children acts by the transformer B_d of LU-A-C12. With two two-K markers in the *same* unit, the second receives B₂(g) and returns B₂(B₂(g)). This gives unconditional exact ranks for F(3), all the other F(d), and Q′. The complete terms of the new grammar have exactly the ranks below Q′. The bound for p_BO rises to rank(Q′)·ω, conditional on its rank existing.

Let f₀(s) = ωˢ and fₙ₊₁(a) = veblenWith(fₙ,a,0). Their least common fixed point is Λ (`siblingOrdinal`), and Θ = ω^(Λ·ω) (`ownerLimit`). Write g₀(s) = s + ω^s, It(T,i,g) for transfinite iteration of a transformer with pointwise suprema at limits, and

$$
P_d=\omega^{\omega^{B_d(g_0)(0)}}=B_d(g_0)(0),\qquad
\Xi=\sup_{d<\omega}P_d.
$$

The definitions of B, P and Ξ are exactly the predecessor's `Operators.B`, `predicted` and `candidate`. Explicitly, B₀(g)(s) = Hier(g,ωˢ)(s) and B_{d+1}(g)(s) = It(B_d,ω^(ωˢ),g)(s). All new names below are relative to `LogicUnity.Lanes.AstraA3`. Ranks refer to Qi's `HasRankRaw`. The equality simplifying P_d holds because B_d(g₀)(s) is an epsilon number. [Original operators](../../../lean/LogicUnity/Lanes/AstraA2/Operators.lean) · [Epsilon and dyadic formulas](../../../lean/LogicUnity/Lanes/AstraA3/NormalForm.lean)

| Literal input or class | Exact result | Lean theorem |
|---|---|---|
| n markers with d bare K each in one unit, after incoming forest operator g, with previous roots of value r and captured owner items of value s | r + ω^(ω^((B_d iterated n times on g)(s))) | `raw_markerSeq` |
| Two two-K markers in that unit, with arbitrary prior U5 roots, owner items and forest | H(s) = B₂(B₂(g₀))(s). The exact range is {H(s) ∣ s < Λ}, with H strictly increasing. | `raw_two_U5`, `raw_two_reduced`, `two_marker_raw_range` |
| F(d), including d = 0 | P_d | `flat_rank_iff`, `raw_F3` |
| Q′, the pattern with a child of its K | Ξ | `child_exact_iff` |
| All complete terms with local bare K admitted anywhere among a marker's children | Exactly α < Ξ | `local_raw_range` |

**PROVED.** Let N be the next common fixed point of the fₙ above Λ. Then Θ < N < H(0) < P₃. To see the strict middle inequality, put g = B₂(g₀), so g(0) = Λ and g(Λ) ≥ N. B₀(g)(0) includes two applications of g to zero, and B₂(g)(0) is strictly larger. The last inequality compares iteration stages 2 and ω of B₂. Both numerical falsifiers of A-R37 §3 are excluded. F(3) exceeds N and F(4) exceeds Θ·2 by `four_scale_test` and `predicted_eq_B`. [Scale proofs](../../../lean/LogicUnity/Lanes/AstraA3/Scale.lean) · [Predecessor’s scale test](../../../lean/LogicUnity/Lanes/AstraA2/Operators.lean)

## What changes with the incoming operator

For any U5 forest l, iterating push for ω stages starting at op5(l) gives `limitAction` pointwise on every ordinal. The proof sandwiches the iteration between old calibrated actions, allowing a larger comparison argument above the U5 forest's floor. At ω iterations the finite shift of calibration disappears, and the least-common-fixed-point characterization absorbs the floor. Consequently B_d(op5(l)) = B_d(g₀) as functions for every d ≥ 2. Adding earlier U5 roots is absorbed by the epsilon number H(s). Every s < Λ is realized by well-formed U5 owner items, so the stated two-marker range is exact. [Incoming-operator absorption](../../../lean/LogicUnity/Lanes/AstraA3/Incoming.lean) · [Rank reduction and exact image](../../../lean/LogicUnity/Lanes/AstraA3/NormalForm.lean)

**REFUTED.** Applying `push` to the operator from the first two-K marker gives a strictly smaller ordinal for every occurrence covered by `raw_two_markers`, even with arbitrary earlier terms of the new grammar. Here `push = B₁` and `strict_B` separates B₁ from B₂ at the captured argument. The first result B₂(g₀) already lies outside the class of all op5(l). If an old operator represented it, applying B₂ at zero would give Λ by absorption, whereas H(0) > N > Λ. [Literal-rank refutation](../../../lean/LogicUnity/Lanes/AstraA3/Incoming.lean) · [Nonrepresentability](../../../lean/LogicUnity/Lanes/AstraA3/NormalForm.lean)

The exact U5 two-marker image has order type Λ. Its minimum is H(0), its supremum is H(Λ), and

$$
\Theta < N < H(0) < \sup_{s<\Lambda}H(s)=H(\Lambda)<P_3<\Xi.
$$

For the endpoint proof write hᵢ = It(B₁,i,B₂(g₀)). Since hᵢ(0) ≥ Λ, monotonicity gives hᵢ(Λ) ≤ hᵢ(hᵢ(0)) ≤ hᵢ₊₁(0). Each stage i < Λ is consequently covered by H(s) with s = i+1 < Λ. The third finite B₂ iterate at zero dominates H(H(0)), while P₃ takes the supremum over all finite iterates. [Image and endpoint proofs](../../../lean/LogicUnity/Lanes/AstraA3/NormalForm.lean)

## How the row proof handles capture

The five positions in `Term` distinguish roots, their child forests, ordinary node items, a unit forest and a marker body. Units have their usual placement below a nonroot ordinary node. A marker body is built by appending ordinary nodes with arbitrary item terms or a bare K reading that unit's owner. The grammar admits multiple markers in one unit and units nested inside materialized ordinary children. `from5_roots` preserves every literal row and the value of every well-formed whole U5 term. The same holds for every predecessor `OwnerForest` by `ownerLift_rows` and `ownerLift_value`, including roots with attached ordinary children following repeated owners. [Syntax](../../../lean/LogicUnity/Lanes/AstraA3/Syntax.lean) · [U5 embedding](../../../lean/LogicUnity/Lanes/AstraA3/Embedding.lean) · [OwnerForest embedding](../../../lean/LogicUnity/Lanes/AstraA3/OwnerForest.lean)

A body stores a transformer T and the ordinal κ of its trailing ordinary children. For item values v₁,…,vₖ in row order, that ordinal is the sum ω^v₁ + ⋯ + ω^vₖ. Its action is It(T,ω^κ,g). Initially T = Δ = B₀ and κ = 0. An ordinary child with items of value v changes κ to κ + ω^v. Appending K sets κ to zero and changes T to

$$
(g,s)\longmapsto \operatorname{It}(T,\omega^{\kappa+\omega^s},g)(s).
$$

M on this terminal K materializes an ordinary node carrying the complete owner items. At the captured value s its contribution is exactly ω^s, yielding the same result as the displayed transformer. Equality at that argument suffices along the active rightmost path. The new transformer retains its dependence on *other* arguments for later siblings. On a run of d bare copies the trailing κ stays zero, giving exactly B_d. An ordinary leaf after a body makes E(m) repeat that whole marker 2ᵐ times. Iteration additivity and normality in the index give strict decrease and convergence along m ≥ 1, including after composition. [Valuation](../../../lean/LogicUnity/Lanes/AstraA3/Value.lean) · [Iteration lemmas](../../../lean/LogicUnity/Lanes/AstraA3/Iteration.lean)

`Owner.Request.raw` checks the copied source interval and address redirection for C, T and K. The source can contain the new two-K bodies itself. `Term.stable` verifies every suitable completion in an extension. `Term.Move.raw` and `Term.Lim.raw` give literal cases, M images, and every E image. Induction on evaluated ordinal and transient count then proves `Term.rank_iff`. Its prefix version `rank_append` adds the computed rank over every stable ranked prefix containing the base. [Copy calculation](../../../lean/LogicUnity/Lanes/AstraA3/Capture.lean) · [Literal M](../../../lean/LogicUnity/Lanes/AstraA3/Moves.lean) · [Literal E](../../../lean/LogicUnity/Lanes/AstraA3/Limits.lean) · [Rank theorem](../../../lean/LogicUnity/Lanes/AstraA3/Rank.lean)

With empty owner, `flat_to_markerSeq` identifies M followed by E(m) on the last marker with d+1 K. It gives 2ᵐ markers with d K and preserves the earlier unit forest. `flat_rows` identifies the empty-site specialization with the repository's `CopyChild.flat` for every d. More generally `site_rows` identifies the new encoding with `Flat.Site.rows`, including arbitrary prior U5 children before the bare Ks. `site_three_child` proves the literal M, E(1) and H(0) rank for arbitrary earlier U5 roots and forest. [Named-input theorems](../../../lean/LogicUnity/Lanes/AstraA3/TwoMarkers.lean) · [Predecessor’s literal sites](../../../lean/LogicUnity/Lanes/AstraA3/Sites.lean)

At the empty site the nine rows after the base are N(0), N(3), C(3,4), T(3,4,5), K(3,4,5,6), K(3,4,5,6), **T(3,4,5), K(3,4,5,9), K(3,4,5,9)**. The last two K refer to marker 9 in the original unit 5. The rank P₃ is the supremum over m ≥ 1 of the 2ᵐ-fold B₂ iterates from g₀ evaluated at zero (`flat_three_dyadic`). Separately, the dyadic F(d) ranks discharge the hypothesis of `Operators.child_of_flat` for Q′. [Raw rows with all addresses and steps](row-checks.json) · [Dyadic formula](../../../lean/LogicUnity/Lanes/AstraA3/NormalForm.lean)

## Why Ξ is the exact range endpoint

Put Gₙ = Bₙ(g₀) and Kₙ = Gₙ(0). `Domination.bounds` gives a finite witness n with value ≤ Kₙ for every term. Operators are compared at ordered inputs above a floor, and a body transformer must preserve that comparison for every larger floor. This property passes through arbitrary transfinite iterations. Gₙ(Kₙ) ≤ Kₙ₊₁ absorbs application of a bounded operator to a bounded owner. Conversely, if α is below a term's value, a successor, equal-rank M move or positive E child can be chosen to realize α within the grammar. Every α < Ξ is below the rank of some finite flat, which supplies the starting term. Admitting the single K with an ordinary child in Q′ reaches the excluded endpoint Ξ. [Domination proof](../../../lean/LogicUnity/Lanes/AstraA3/Domination.lean) · [Exact range and downward realization](../../../lean/LogicUnity/Lanes/AstraA3/Range.lean)

## The foreign row

**PROVED.** The first complete BO pair has rank exactly Ξ (`first_pair_rank`), which already exceeds the previous bound Θ·2+ω (`old_bo_bound_lt_candidate`). In general, if the prefix with n+1 pairs has rank α, the prefix with n pairs has a rank β and β+Ξ ≤ α (`pair_gain`). Hence **any rank of p_BO is at least Ξ·ω** (`bo_lower`). A shifted Q′ block over any stable prefix containing the base and having rank β has rank exactly β+Ξ (`rank_childBlock`). The first-pair rank uses an unconditional prefix-rank proof. [Relocated Q′](../../../lean/LogicUnity/Lanes/AstraA3/ChildBlock.lean) · [Pair induction](../../../lean/LogicUnity/Lanes/AstraA3/BO.lean)

For the last pair after n earlier pairs put a = 5+2n. Two M moves from `PairMoves.pair_moves` expose the shifted history. Cut immediately after its copy of (0,1,2,3,4,5)/2, now (a,…,a+5)/2. From this prefix exactly five M moves give the earlier n pairs followed by Q′ at a. The only nontrivial completion inserts a+2 into a copied odd row. Its chain is a+3, a+2, a+1. The cut is stable, and the relocated Q′ contributes β+Ξ. The skipped tail holds previous BO pairs after the foreign row. A cut supplies an inequality, so its rank contribution remains undetermined. [Five literal moves and completion](../../../lean/LogicUnity/Lanes/AstraA3/Foreign.lean)

## Independent row computation

**EXECUTED.** The bounded Python run compared 1,680 literal M outputs and 1,400 E outputs against independently constructed row lists. It varied previous roots, six captured owners, seven incoming forests, four initial marker bodies, and d = 1,…,5. For the empty owner it checked m = 0,…,4. The largest child had 140 raw rows. The run also located the shifted foreign row in the first 32 pair inputs and checked the five moves from each cut, 160 moves in total. [Script](check_rows.py) · [Counts and literal two-marker child](row-checks.json)

```bash
source ~/.local/share/python-env/bin/activate
python -B lanes/astra/A-twomarkers/check_rows.py
python -B lanes/astra/A-twomarkers/uncut_pairs.py
```

**EXECUTED.** Independently followed the full, uncut patterns with n = 1,…,32 complete pairs up to their first limit. This took 1,712 M moves. In each case the first limit occurs after exactly 3n+4 moves. With a = n(n+4), the pattern then has a+5 rows and ends in (a,…,a+5)/3 followed by (0,1,2,a+4,a+5,a+6)/3. The largest case has 1,157 rows. Dyadic inputs were compared with the actual BO expansion `blp.E`. [Uncut trace script](uncut_pairs.py) · [Counts by n](uncut-pairs.json)

**CONJECTURE.** The preceding first-limit formula holds for every n ≥ 1. A different first non-M case, move count, length, or final two rows at any n falsifies it. Its proof would need to track earlier shifted pairs through repeated copying and completion. This trace by itself gives no exact rank. The first uncut case beyond the proof of an exact pair rank is n = 2. After two M moves the root of its next block is (7,8,9,12,13)/2, while the proved independent Q′ block at address 12 starts with (0,1,2,12,13)/2. The shifted pointers are the remaining obstruction to applying `rank_childBlock` recursively. A next step is to evaluate this block with its three ancestor addresses as parameters and prove compatibility with E at its terminal leaf. The existence and exact value of the rank of p_BO remain open.

## Build and source checks

**EXECUTED, 14:15 CST on 2026-12-10.** Both targeted modules built. A separate run re-elaborated all 22 lane sources in dependency order and matched all 60 `#print axioms` results to the declarations requested in those files. Every result used only `propext`, `Classical.choice` and `Quot.sound` or subsets. The lane source check found zero `sorry`, `admit`, `native_decide`, unsafe declarations or added axioms. [Targeted build transcript](final-build.log) · [Source audit](source-audit.log) · [Audit script](verify_sources.py)

```bash
cd lean
lake build LogicUnity.Lanes.AstraA3.Sites LogicUnity.Lanes.AstraA3.BO
source ~/.local/share/python-env/bin/activate
lake env python -B ../lanes/astra/A-twomarkers/verify_sources.py
```
