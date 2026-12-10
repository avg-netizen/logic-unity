# Track C. Real matrix interpretations in dimension three

**PROVED.** No upper triangular real interpretation of dimension three with first diagonal entries at least 1 can weakly orient all eleven rules and strictly orient any rule. Only the leading 3 × 3 block of the matrix of `f` needs to be upper triangular. The other six matrices may be arbitrary homogenized nonnegative real matrices. [OrbitRecurrence.lean](../../../lean/LogicUnity/Lanes/AstraC/OrbitRecurrence.lean)

**PROVED.** Let $M$ be that leading block, $s$ the sum of its three principal 2 × 2 minors, and $d=\det M$. In unrestricted dimension three, a strict rule requires **both $s<0$ and $d<0$**. LU-C-Q5′ remains open within this region, subject also to the previously known necessary conditions. A rational weak interpretation realizes both negative signs with positive access and exit at both intermediate states. All eleven rules are equalities in that example. [SuffixComparisons.lean](../../../lean/LogicUnity/Lanes/AstraC/SuffixComparisons.lean) · [NegativeBlock.lean](../../../lean/LogicUnity/Lanes/AstraC/NegativeBlock.lean)

## Four comparisons prove the triangular theorem

Let $w_k=◁ f^k t ▷$, let $V$ be the top-right entry, and put $g_k=V(w_{k+1})-V(w_k)$. These five words represent 3, 5, 9, 17, and 33. The kernel replays the following four derivations.

| Derivation | Integers | Rewrite steps | Consequence |
|---|---|---:|---|
| $w_0\to^*w_1$ | 3 → 5 | 2 | $g_0\le0$ |
| $w_2\to^*w_1$ | 9 → 5 | 24 | $g_1\ge0$ |
| $w_2\to^*w_3$ | 9 → 17 | 12 | $g_2\le0$ |
| $w_4\to^*w_3$ | 33 → 17 | 29 | $g_3>0$ if any rule is strict |

Every rule occurs on the last path. The first-entry and bottom-row assumptions propagate its strict decrease through the context of that occurrence. The shorter paths require only weak orientation.

Write $F=D_f$ and $t=\operatorname{tr}M$. The last columns of two suffix evaluations both have bottom entry 1. Their difference therefore has bottom entry zero. Prefixing another `f` multiplies its first three entries by $M$. Taking the first row of the left marker is a fixed linear functional, so the differences obey the cubic recurrence

$$g_{k+3}=t g_{k+2}-s g_{k+1}+d g_k.$$

The proof verifies the three-by-three polynomial identity directly by ring normalization. If $M$ is upper triangular, its nonnegative diagonal entries have elementary symmetric functions $t,s,d\ge0$. The first three comparisons imply $g_3\le0$, contradicting the fourth. This also covers zero or repeated diagonal entries.

The Lean names are `four_runs`, `path33mem`, `gap_cubic`, `dim3_no_strict_of_f_coefficients`, `dim3_f_upper_triangular`, and `dim3_upper_triangular_real`. The last theorem has exactly the repository's hypotheses on `MatrixInterp 3`, `IsUpperTriangular`, `WeaklyOrients`, and the first diagonal entries. [OrbitRecurrence.lean](../../../lean/LogicUnity/Lanes/AstraC/OrbitRecurrence.lean)

## Two further families for LU-C-Q5′

For fixed suffixes $x,y$, the difference $h_k=V(◁f^k x)-V(◁f^k y)$ obeys the same recurrence. In the table, the suffix for an integer $a$ is its binary expansion after the leading 1, with 0 written `f`, 1 written `t`, and ▷ appended. Each arrow is a checked word derivation.

| Suffixes $(x,y)$ | $k=0$ | $k=1$ | $k=2$ | $k=3$ | Path lengths |
|---|---|---|---|---|---|
| (209, 59) | 209 → 59 | 337 → 91 | 155 → 593 | 1105 → 283 | 19, 64, 43, 120 |
| (155, 63) | 63 → 155 | 95 → 283 | 159 → 539 | 1051 → 287 | 73, 158, 25, 226 |

The last path of each family uses all eleven rules. The first family gives $h_0\ge0,h_1\ge0,h_2\le0,h_3>0$ under strictness. This is impossible when $s\ge0,d<0$. The second gives $h_0,h_1,h_2\le0,h_3>0$, impossible when $s<0,d\ge0$. The triangular proof already excluded $s,d\ge0$ for arbitrary $M$. Together these yield `dim3_no_strict_of_minors`, `dim3_no_strict_of_determinant`, and `dim3_strict_residual`. [BinaryPaths.lean](../../../lean/LogicUnity/Lanes/AstraC/BinaryPaths.lean) · [SuffixComparisons.lean](../../../lean/LogicUnity/Lanes/AstraC/SuffixComparisons.lean)

**REFUTED.** Weak orientation and positive marker access and exit at both intermediate states would force at least one of $s,d$ to be nonnegative. For a counterexample, let all five digit matrices be block diagonal with scalar end blocks 1 and middle block $\left(\begin{smallmatrix}0&1/2\\2&0\end{smallmatrix}\right)$. Give the left marker first row $(1,2,1,0)$, middle rows zero, and the usual bottom row. The right marker has first column $e_0$, zero middle columns, and last column $(0,1,2,1)^T$. The common digit fixes the left marker on the right and the right marker on the left. All rule matrices agree with those of their reducts, and $s=d=-1$. Both intermediate states occur on positive paths from the first state to the last. Lean checks `negative_example_equal` and `negative_example`. [NegativeBlock.lean](../../../lean/LogicUnity/Lanes/AstraC/NegativeBlock.lean)

## The marker-row route

The clue from A-R29 suggested reading inequalities in every row. The related derivation ◁1▷ → ◁ff▷ → ◁f▷ → ◁▷ gives $LD_1K\ge LK$, with $L=D_◁$ and $K$ the last column of $D_▷$. In any dimension $D_1K\ge K$ suffices to exclude strictness, by appending two copies of 1 in the 31 → 283 certificate. In triangular dimension three, $L_{22}>0$ isolates coordinate 2 and gives $(D_1K)_2\ge K_2$. With both intermediate marker diagonals positive, a loss at state 1 can be paid for only by a strict gain at state 2 through $L_{12}>0$. A diagonal positive middle block of the left marker therefore excludes strictness. This argument alone leaves off-diagonal compensation and vanishing marker diagonals unresolved. The four-comparison proof covers both. Indices are zero-based. Lean names include `no_strict_of_one_column`, `one_column_last_middle`, `positive_marker_residual`, and `no_strict_of_diagonal_marker_block`. [Tri3.lean](../../../lean/LogicUnity/Lanes/AstraC/Tri3.lean)

## Exact search and the remaining obstruction

**EXECUTED.** After activating the specified Python environment, `python3 -B lanes/astra/C-triangular/orbit_orders.py` tested 33,390 parameter families, exponents 0 through 15, and up to 500 integer steps per start. Counts by maximal number of disjoint alternating intervals were 25,072, 7,587, 614, 106, and 11 for zero through four intervals. The first four-interval family was $w_k$. Breadth-first search on the eleven rules produced its four paths. The second search compared pairs of canonical binary suffixes of length at most seven at exponents 0 through 3. The two pairs above were then converted to explicit paths by resolving the auxiliary rules between each pair of dynamic steps. Regenerating `BinaryPaths.lean` with `binary_paths.py` and comparing byte for byte with `cmp` succeeded. [Orbit search](orbit_orders.py) · [Path generator](binary_paths.py)

**PROVED.** At exponents of one parity, the same suffix differences satisfy

$$h_{k+6}=(t^2-2s)h_{k+4}-(s^2-2td)h_{k+2}+d^2h_k.$$

In the residual case $s,d<0$ all three displayed coefficient magnitudes are positive. A pair of suffixes giving signs $-,+,-,+$ at $k,k+2,k+4,k+6$ would close (2) if the last comparison uses all rules. The first three signs may be weak. `difference_even_cubic` and `dim3_no_strict_of_even_comparisons` verify this implication. The existence of the four paths is the outstanding condition. [EvenComparisons.lean](../../../lean/LogicUnity/Lanes/AstraC/EvenComparisons.lean)

**EXECUTED.** `mixed_suffix_search.py` exhausted two bounded arithmetic searches. For fixed prefix value $p$, a mixed suffix has multiplier $A=2^i3^j$ and offset $0\le b<A$. Its values are $pA 2^k+b$. The program enumerated pairs of suffix parameters with both initial values within the bound, used exact ancestry on the accelerated Collatz graph through 1, and allowed equality at the first three comparisons. The count includes ordered candidates surviving the first weak comparison. Each finite ancestry table was checked to contain every integer in its specified interval.

| Prefix $p$ | Initial bound | Exponents | Desired signs up to reversing both suffixes | Ordered candidates tested | Hits |
|---:|---:|---|---|---:|---:|
| 1 | 50,000 | 0,1,2,3 | $+,−,−,+$ | 187,931,968 | 0 |
| 1 | 32,000 | 0,2,4,6 | $−,+,−,+$ | 107,381,488 | 0 |
| 2, 3, 5, 8 | 12,000 | both rows above | respective pattern | 8,951,622 / 3,887,738 / 1,456,162 / 489,405 for each spacing | 0 |

The commands for the first two rows were `python3 -B lanes/astra/C-triangular/mixed_suffix_search.py 50000 1` and `python3 -B lanes/astra/C-triangular/mixed_suffix_search.py 32000 1 --squared`. For the last row, the limit was 12000 and the prefix argument was changed as listed, with and without `--squared`. Integer reachability is a necessary condition for these comparisons of marked single numbers. These bounds leave other prefix values, exponent patterns, and sums of comparisons open. A separate floating-point linear-programming probe for sums of comparisons nominated no certificate in its tested cases. No infeasibility claim rests on that probe. [Exact search](mixed_suffix_search.py) · [Exploratory flow search](suffix_flow.py)

**CONJECTURE.** LU-C-Q5′ holds also when $s,d<0$. A falsifier is a homogenized, nonnegative real interpretation with first diagonal entries at least 1, all eleven entrywise inequalities, and a strictly positive top-right rule gap. The rational example above meets the two coefficient inequalities and has zero gap for every rule. My next search would combine several suffix differences: their sum still obeys the even-exponent recurrence, so integer flows between several endpoint words could certify each sign even when no single suffix pair does. A candidate needs exact incidence balance and kernel replay of its paths.

## Build and axiom audit

All theorem names above are in `LogicUnity.Lanes.AstraC`. From `lean/`, the following targeted build verifies the six new modules and their dependencies.

```sh
lake build LogicUnity.Lanes.AstraC.EvenComparisons LogicUnity.Lanes.AstraC.NegativeBlock
```

The build succeeded. Each file ends with `#print axioms` for its main results. The mathematical conclusions use exactly `propext`, `Classical.choice`, and `Quot.sound`. All twelve path replays are axiom-free. The checks for occurrence of every rule use at most `propext` and `Quot.sound`. The six lane sources contain no `sorry`, `admit`, added axiom, or `native_decide`.
