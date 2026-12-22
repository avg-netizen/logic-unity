# What Logic Unity can contribute to Principia's Collatz project

22 December 2026 · Main thread · Private assessment

**Posted 22 December 2026.** The [Row 314 note on Principia](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-b8b4d209dd#n-b8b4d209dd) includes the two constructions and standalone Python checks. The [local copy](n-b8b4d209dd.md) matches the published title and body. The Lean archive remains local.

**Follow-up on the live row, 22 December.** For Principia's row work, start with the [row 314 report](row314/README.md), [short research note](row314/Share.md) and [standalone bundle](Row314.zip). These address the actual normalized comparison and its induction rank. They supersede the earlier sharing priority for that question. The most useful transfer from Logic Unity was to retain the parity of failures along a chain and then track exactly which hypotheses survive a change of rank. The rank construction also uses Principia's own bidding method. The earlier ternary-score work below is independent. No I-1 obligation was discharged by the row calculation.

**Yes. The best transfer is the method of balancing genuine orbit segments, and it has produced a concrete result.** For the shortcut Collatz map, take a ternary score with five-digit windows and weights affine in position. I checked in Lean that a price $u-v\,\mathbf1_{\rm odd}$ with $v\ge0$ is feasible above some floor exactly when $11u\ge7v$. The certificate is a list of 380 positive integer weights reusable at every floor. A second, more ambitious finding concerns finite-state ranks and summable weights. Its proof is written out and needs mathematical review.

I would send the width-five result first if attachments are possible. For a short post with no attachment, the eight-row carry example is self-contained. The other especially useful item for review is the matrix proof, since it speaks directly to a proposed positive certificate in the [Principia notes](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes). Both restrict ways to seek a proof. Neither proves Collatz. The I-1 comparison machinery provides a precise test for candidate ranks. I found no resolution of any active I-1 target in the reverse direction.

**Files for a reader outside the vault.** [Standalone bundle](TernaryWindows.zip) · [Results and replay](round17/README.md) · [Three short draft notes](Share.md). The archive contains only the `round17` folder. The I-1 imports and private assessment stay outside it. Nothing was posted, uploaded to a judge or added to the roadmap.

## What was already here

[Track C, X0021](../../../tracks/C-collatz/PROGRAMME.md) was parked on 11 December. Its target was to understand which finite descriptions can certify termination of the eleven-rule mixed binary–ternary rewrite system. The following two results have different uses.

* [C-R16](../../../tracks/C-collatz/notes/C-R16.md) and [the Lean statement](../../../lean/LogicUnity/TrackC/ProofsDim3General.lean) exclude a strict rule in real affine dimension three. The assumptions matter. The [interpretation](../../../lean/LogicUnity/TrackC/SystemT.lean) is nonnegative, the first diagonal is at least one for every symbol and all eleven rules must be oriented weakly entrywise. This is directly relevant to the rewrite route, but gives no conclusion about arbitrary ordinal ranks. The parked report leaves unrestricted real dimension four open.
* [C-R17](../../../tracks/C-collatz/notes/C-R17.md) and [C-R18](../../../tracks/C-collatz/notes/C-R18.md) separate a representation claim from an arithmetic witness. The latter does not require matrices. I reran [the certificate checker](../../astra/C-degree5/verify_positive.py). It confirms 2,692 positive weighted first-return pairs among 8,192–16,383, total multiplicity 585,266,701,539, and equality on 2,380 monomials through degree five in the 13 nonleading bits. The paths use 87,431 rewrite steps. Any sum of functions each reading at most five of those bits is a polynomial of that degree on this set. If every path decreased it strictly, its weighted total would decrease. The computed equalities forbid that.

This second argument transfers because the features can change. It needs a family of actual paths, a list of the observations a rank can use, and a positive balance for exactly those observations. A balance identifies statistics of the endpoints. It does not identify the endpoints or build a cycle. This follows the distinction in [BRIDGES, B3 and the C-R17 addendum](../../../BRIDGES.md) between how high a rank may be and how it is described.

## New work against the public questions

### The five-digit question

[Freelan v2](https://rstation.ai/problems/collatz/papers/189) exhibits a width-five certificate for starts above 64, and asks about larger floors and widths at least seven. [Principia's route](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=routes) already rules out uniform drift for affine position weights plus a bounded correction. That result suffices for their proposed $5-8e$ price. The new information is exact balance, a matching optimal price, and a method of generating witnesses for other classes.

[FiveSharp.lean](round17/FiveSharp.lean) proves both directions, with neither a lower bound nor a correction in the score definition. For $5-8e$, the weighted mean of the proposed upper bound is $5-8(7/11)=-1/11$ while the actual mean change is zero. Four low padding digits already put the entire list above 1.67 million. Additional common padding sends it above any specified floor. The matching score loses eleven per trit and adds a lookup on the leading four trits. It is unbounded below, so meeting the inequality at equality does not give a descent proof.

[Carries §8](round17/Carries.md#8-the-effect-of-a-bounded-correction-or-a-lower-bound) distinguishes the three exact cutoffs for $v>0$.

| Permitted score | Least feasible $u/v$ at width five |
| --- | ---: |
| Five-trit centred score alone | $7/11$ |
| Same class with an arbitrary bounded correction | $\log_3 2$ |
| Either class with the actual score bounded below | $1$ |

The last two are mathematical results. The first row alone is the width-five Lean equivalence. [Construction](round17/Construction.md) gives a reusable padded witness at any fixed odd width at least three. I checked the upper and lower fractions by independent integer replay through width nine. At widths seven and nine the maxima are $12/19$ and $171/271$. These general lists describe enormous numbers by repeated blocks.

### Ranks on the ternary return

[Round 17](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-17-output.md) asks for a rank decreasing on three carry transformations. [Arithmetic.lean](round17/Arithmetic.lean) proves the exact equivalence with the positive-start statement using the unshortened odd branch of [Challenge.lean](https://principia-math.com/api/collatz/file?path=Challenge.lean&raw=1). [The Lean tests](round17/RankTests.md) exclude independent head orders, show why long visible ends and the suffix carry registers cannot hide a whole interval, and give two finite weighted obstructions using individual positions. For a small check, [these eight single returns](round17/RankTests.md#eight-actual-steps-with-the-carry-visible-at-every-trit) balance even with the incoming division carry visible at each trit. The second [compact Lean example](round17/Compact.lean) reads two trits and two carry bits at once.

[Carries](round17/Carries.md) adds a stronger argument on paper. Even when each window sees the residue of the whole preceding prefix modulo any fixed $Q$, every sufficiently large length admits a positive balance at that very length. One can choose the coefficients separately by length, but their dependence on position is polynomial of fixed bounded degree. The joint end table is arbitrary. This works for both maps and includes the carries for any fixed number of successive divisions. [Windows](round17/Windows.md) separately handles prescribed steps and bounded perturbations under different hypotheses. The results leave open a rank with unrestricted use of the entire trace.

### Summable weights

For [Round 67, Theorem 9.1](https://github.com/PrincipiaMathOrg/collatz/blob/main/campaign/rounds/round-67-output.md), $P\pi\le\pi$ would force $\pi(Tn)/\pi(n)\ge1$ on every large edge. In [the current normalized route](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=routes), the analogous lower bound for the unnormalized weight tends to 1.

[Weights](round17/Weights.md) gives a mathematical argument that for a positive summable weight read by fixed finite **nonnegative** digit matrices, the liminf of this ratio is at most $2/3$. The result includes multiplicative polynomial errors in digit length, either reading direction, zero matrix entries, and any fixed odd radix for $T$. The proof uses periodic digits under repeated division, a compact semigroup of nonnegative matrices, then a choice of low binary residues inside families of equally long words. I would seek independent review of this item, especially §§2, 4 and 5. It does not address arbitrary computable weights or signed-matrix cancellation. It also does not close Track C's dimension-four problem, which concerns the opposite orientation of a different matrix quantity.

## Mutual transfer with I-1

**I-1 to Principia, checked locally.** [IBridge.lean](IBridge.lean) imports the actual [order-two compiler](../../../lean/LogicUnity/CrossRepo/CompilerUniformJump.lean) of [A-R1564](../../../tracks/A-reflection-algebra/notes/A-R1564.md). Given a candidate generator of normalized [ordinal codes](../../../lean/LogicUnity/CrossRepo/EffectiveSelfIndexedEpsilon.lean) below $\varphi(2,0)$, `checkAt` validates the current code and checks either zero at the empty word or the strict comparison with the actual return. `audit` proves that passing at all words is equivalent to well-formedness and strict descent after compilation. `compiled_visibility` imposes the hidden-interval distinction on the actual comparator. `no_sandwich` rules out a fixed ordinal head summand between two arbitrary suffix terms.

`collatz_iff_compiled` carefully marks the limit. If convergence were known, the least hitting time would supply finite labels, already below $\omega$. The equivalence does not produce such labels unconditionally. Checking one proposed assignment is useful. Existence without a construction is the original problem.

**Principia back to I-1.** [FiniteRanks](round17/FiniteRanks.md) uses the two-direction version of the matrix bound to exclude finite-state additive tuples with lexicographic order. It also excludes a finite-state transducer emitting normalized `Code` terms in the specified fully bracketed syntax with unary coefficients. This last conclusion is a mathematical corollary when combined with comparator preservation. It applies to that way of generating the input labels, without asserting that the compiler or every computable generator is finite-state.

The [actual cross-root target](../../../tracks/A-reflection-algebra/notes/A-R2422.md) needs a partial computable selector on valid tapes. Such a selector can inspect the entire tape. To transfer an obstruction one would need indistinguishable **valid tapes** requiring different answers under a restriction that really applies to the selector. The Collatz paths give neither. The same applies to [exact signed closure](../full-i1-2026-12-20/I-SIGNED-RESIDUAL.md), rank cofinality and least completed charts. I would keep the compiler test as an application and leave the [I-1 priorities](../../../ROADMAP.md) unchanged.

## Verification boundary

All 17 public Lean files and the private bridge passed locally. [Verification output](Verification.txt) records the two standalone checks, the internal client and the archive digest. The audited declarations used only subsets of the three standard axioms. The general mathematical arguments, the extension to odd bases and the representation results are written proofs for review. The executable tests cover specific instances. No claim of publication priority or independent ledger certification is made.

To rerun the private client with Logic Unity's existing Mathlib and compiler modules built, run from the project root.

~~~sh
BASE="$PWD/lanes/main/collatz-principia-2026-12-22"
cd lean
lake env python3 "$BASE/round17/check_lean.py" all --extra "$BASE/IBridge.lean"
~~~
