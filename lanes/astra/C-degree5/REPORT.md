# LU-C-C3 · degree five

**PROVED. The minimum length is 13.** There is a degree-five certificate on first returns among the integers 8192 through 16383. At every smaller positive length an explicit integer Farkas vector excludes every choice of later returns. Here length counts the bits after the leading one, as in C-R17. Lean kernel-checked `no_strict_of_bitDegree5` and its dimension-at-most-five triangular corollary with the compact weighting below. The shorter-length exclusions use exact integer arithmetic. [Lean theorem](../../../lean/LogicUnity/Lanes/AstraC5/ProofsBitMoments5.lean) · [Successful build and axiom audit](build_final.log)

Completed 10 December 2026 at 14:30 CST.

## Positive certificate

| Quantity | Verified value |
|---|---:|
| First-return pairs available at length 13 | 6,491 |
| Pairs of positive weight in the witness | 2,692 |
| Bit moments, including the empty mask | 2,380 |
| Smallest weight | 86,884 |
| Largest weight | 2,001,864,083 |
| Total weight | 585,266,701,539 |
| Total rewrite steps | 87,431 |
| Paths using all eleven rules | 431 |
| Longest single path, rewrite steps | 870 |

The shortest all-rule path takes 39 rewrites. Its five shortcut Collatz steps are `9916 → 4958 → 2479 → 3719 → 5579 → 8369`. Only its two ends lie in the length-13 shell. The verifier checks positive integer weights with gcd one, the first return of each source, the signed sum of the weights at each of the 2,380 masks, all rule positions and endpoints, and coverage of all eleven rules. The certificate SHA-256 is `31b125eceba3ff176b1dafdcfeabb0083d0e64dc7ed4d58d3558d4835a88dc96`. Every individual weight fits in a signed 32-bit integer and every moment count fits in a signed 64-bit integer. [Integer certificate](positive_k13_small.json) · [Independent verifier](verify_positive.py)

## Exact exclusion of shorter lengths

Let $\delta_e(U)$ be the source indicator minus the target indicator at monomial mask $U$. Each saved coefficient $c_S$ multiplies the Walsh character $\chi_S(x)=\prod_{i\in S}(1-2x_i)$, with bit 0 least significant. All masks $S$ have size at most five. In the original nonconstant monomial basis the Farkas coefficient is

$$y_U=(-2)^{|U|}\sum_{S\supseteq U} c_S.$$

The checker expands the coefficients and evaluates the resulting polynomial $P$ using Python integers. It traces every source to 1 and tests $P(a)>P(b)$ for every later visit $b$ to the shell. Every tested trajectory reached 1 within the explicit iteration bound. [Farkas vectors in the original monomial basis for lengths 11 and 12](farkas_monomial_k11_k12.json)

| Length | First returns | All later returns | Minimum first-return drop |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 2,097,152 |
| 2 | 3 | 5 | 1,398,100 |
| 3 | 7 | 18 | 1,048,604 |
| 4 | 13 | 36 | 1,049,862 |
| 5 | 24 | 76 | 1,048,578 |
| 6 | 50 | 203 | 1,048,582 |
| 7 | 100 | 569 | 1,048,574 |
| 8 | 213 | 1,648 | 1,048,578 |
| 9 | 428 | 3,019 | 1,048,582 |
| 10 | 884 | 4,711 | 1,048,568 |
| 11 | 1,787 | 10,339 | 1,051,178 |
| 12 | 3,569 | 15,449 | 1,048,592 |

For the C-R17 normalization ∑ₑ hₑwₑ = 1, where hₑ is the all-rule indicator, append −1 to y. The augmented column product is P(a)−P(b)−hₑ ≥ 0, and the product with the right-hand side is −1. This supplies the requested rational Farkas vector, in fact integral, for each full edge set. The files are `separator_k1.json` through `separator_k12.json`. The finite return graph uses the repository convention of stopping at 1. At length zero the word `<>` admits no rewrite. If one continues the numerical orbit around 1 and 2, the extra self-comparison at 2 admits only the empty derivation back to `<f>` and cannot supply an all-rule edge. [Length 11](separator_k11.json) · [Length 12](separator_k12.json) · [Exact verifier](verify_dual.py)

**REFUTED.** The extrapolated bound “degree D has a certificate by length 2D+2” fails at D=5, even with arbitrarily many returns per source. This sharpens the numerical calibration at lengths 11 and 12.

## Search and exact recovery

**EXECUTED.** Write A for the matrix with one column per first return and one row per nonconstant Walsh mask of size at most five. For a real coefficient vector y, form wₑ = max(1−(Aᵀy)ₑ, 0) and minimize ½∑ₑ wₑ². Its gradient is −Aw. At a stationary point with positive objective, w is a nonzero nonnegative balanced flow. A path using every rule must still be exhibited. At zero loss the potential separates all columns by a margin of at least one. Two Walsh transforms and signed endpoint counts suffice for an objective and gradient evaluation. This avoids a dense simplex tableau. The Walsh and monomial bases span exactly the same space in each degree.

Integer rounding followed by exact evaluation produced the shorter-length separators. At length 13 the residual weights nominated a support for a balanced flow. Column-pivoted QR selected a 2,379-column basis there. The procedure scaled the approximate weights by 10⁸ and rounded them, solved the basis correction over the rationals with FLINT, cleared denominators and divided out the gcd. The independent integer checks above establish the result without any assumption on convergence, conditioning, or the numerical support. [Dual search](search_dual.py) · [Positive search](search_positive.py)

**EXECUTED.** The first exact solution had 607-digit weights. Once the support was fixed, its 313 free variables made much smaller solutions possible. Partition the monomial matrix as $[B\ C]$ with $B$ an invertible 2,379-column basis. For a choice $z$ of free weights, the basic weights must be $-B^{-1}Cz$. Solving one transposed system gives an integer test on $z$ modulo a 598-digit denominator. LLL supplies a short basis for the integer vectors satisfying that congruence. Rounding the coordinates of a scaled positive solution in this basis gives new free weights. A final rational solve and a direct exact check settle all coordinates. The one-congruence test is a search aid. For the stored 32-bit weighting the remaining denominator was 2 before clearing and gcd reduction. Four, two, and one lattice blocks gave maximum weight lengths of 18, 11, and 10 digits respectively. [Initial 607-digit weighting](positive_k13.json) · [Lattice reduction](reduce_weights.py) · [One-block run](reduce_small.log)

## Structure of the return graph

**PROVED.** At length 13, **every degree-at-most-five polynomial weakly decreasing on the first returns is constant on the entire shell**. The nonconstant monomial difference matrix of the 2,692 positive edges has rank 2,379 modulo 2 by binary Gaussian elimination. A maximal minor is odd, which proves full row rank over the rationals and reals. A separate FLINT rank calculation modulo 65,521 also gave 2,379. If all its drops are nonnegative, the positive balance forces each drop to vanish. Full row rank then forces every nonconstant coefficient to vanish. More generally, a balanced rational flow can be made strictly positive on *all* 6,491 first returns. Give every missing column weight ε and cancel the resulting moment difference using the spanning support. Its rational correction is linear in ε, so a sufficiently small positive rational ε preserves strict positivity. [Exact modular rank check](verify_rank.py)

**PROVED.** The cone of moment-difference columns from all later returns equals the cone from first returns, for every degree. If a later visit follows consecutive returns v₀,…,vₛ, then δ(v₀,vₛ) = ∑ⱼ δ(vⱼ,vⱼ₊₁) at every mask. Consequently a strictly decreasing polynomial on first returns separates every possible return. For a prescribed concatenated all-rule path, exact coverage can also be retained in the converse direction. Given a balanced first-return flow positive on every segment of that path, subtract a common positive amount per traversal and assign it to the concatenation. Choose the amount at most the original weight divided by traversal multiplicity at each segment. Balance is unchanged and the resulting long edge has positive weight and uses every rule. This coverage criterion applies to the specified concatenated replay.

### A length obstruction in every degree

**PROVED (mathematical argument).** On an acyclic shell, a degree-$D$ certificate requires $k\ge\lfloor 3D/2\rfloor$. More precisely, put $r=\lfloor k/2\rfloor-2^k\pmod 3$ and let $M$ be the number of integers in $[0,k]$ outside the residue class $r$. For $D\ge M$, every nonnegative moment-balanced flow has identical full endpoint histograms. A nonzero such flow forces a directed cycle. This conclusion needs no assumption about untested Collatz trajectories.

1. Let $h(x)$ be source weight minus target weight at vertex $x$. Every shell integer divisible by 3 has no incoming return. An odd shortcut step never reaches a multiple of 3, so all predecessors of a multiple of 3 are its successive doublings, outside the shell. Hence $h\ge0$ on these vertices. Complementing each odd-indexed bit changes coordinates to $y$ with the integer represented modulo 3 by $2^k+|y|-\lfloor k/2\rfloor$. Complementation preserves degree. Thus $h$ is nonnegative on all Hamming layers $|y|\equiv r\pmod 3$ and annihilates every degree-$D$ test polynomial.
2. The polynomial $P(t)=\prod_{0\le j\le k,\ j\not\equiv r\pmod3}(t-j)$ has degree $M$. On the selected layers it is nonzero with constant sign because there are two roots between each pair of consecutive selected layers. On the Boolean cube $y_i^2=y_i$, so $P(|y|)$ is a valid degree-$M$ bit test. It therefore forces $h$ to vanish pointwise on every selected layer.
3. For completeness, a function vanishing on one class of Hamming layers modulo 3 and annihilating all tests up to degree $d_0(k)=k-\lfloor(k+1)/3\rfloor$ vanishes identically. Induct on $k$, with $k=0,1$ immediate from all point indicators. For any two coordinates, the function $g(u)=h(1,0,u)-h(0,1,u)$ vanishes on the residue class shifted down by one. It annihilates every test $p(u)$ of degree at most $d_0(k)-1$, by testing $h$ against $(y_i-y_j)p(u)$. Since $d_0(k)-1\ge d_0(k-2)$, induction gives $g=0$. All coordinate swaps therefore preserve $h$, so it is constant on each layer. At most $d_0(k)+1$ layers remain. A univariate Lagrange polynomial in $|y|$ of degree at most $d_0(k)$ isolates any one of them. The moment identity gives zero for its layer value.
4. We have $M\ge d_0(k)$, so the preceding argument gives $h=0$. A finite nonnegative flow with zero divergence and a positive edge contains a directed cycle. Finally $M\le\lceil 2(k+1)/3\rceil$, which gives the stated lower bound on $k$ for acyclic shells. The exact length-13 result is stronger at $D=5$.

The proof also constructs a rational separator on any finite acyclic shell in this degree range. On the vertices outside the selected layers, prescribe the integer height given by the longest remaining path to a sink. Step 3 shows that the evaluation matrix for degree $d_0(k)$ has full row rank when its rows index those vertices. Otherwise a nonzero left-null vector, extended by zero to the selected layers, would contradict that step. Solve over the rationals to interpolate the prescribed heights. Add a sufficiently large rational multiple of the sign-adjusted $P(|y|)$ to make every outgoing edge from a multiple of 3 drop strictly. All other edge drops already have the prescribed positive values. For example, $k=7$ has selected layers 1, 4, 7, giving $M=5$.

### A sufficient condition for raising the degree

There is also an explicit degree-raising criterion. On two slices of a new bit, suppose directed returns realize signed endpoint histograms μ and −μ respectively, with μ annihilating every monomial of degree ≤D. Their union annihilates degree ≤D+1. A mask omitting the new bit sees μ−μ. A mask containing it sees a moment of −μ of degree ≤D. An all-rule path of positive weight in either slice suffices. Producing such opposite slices for Collatz returns in every degree remains open.

**CONJECTURE (LU-C-C3 beyond this instance).** Every D admits a certificate at some length. A falsifier would be a degree with a proof excluding certificates at every length. The separators here settle finitely many lengths, and the positive result settles D=5.

## Reproduction

The positive, dual, and binary rank verifiers use Python integer arithmetic. The search uses SciPy and python-flint. To repeat the search in the activated environment, the original arguments were `search_positive.py 13 --save <lane-output.json>` with `OPENBLAS_NUM_THREADS=3`. The compact-weight reconstruction reads the archived initial certificate and uses `reduce_weights.py --groups 1 --scale-digits 7 --output <lane-output.json>` with `OPENBLAS_NUM_THREADS=1`. Numerical choices can select different exact witnesses. The commands below verify the specific stored result.

Run from the repository root. The four Python checks read the stored artifacts. The last command builds only the lane theorem and its imports.

```bash
source ~/.local/share/python-env/bin/activate
python3 -B lanes/astra/C-degree5/verify_dual.py
python3 -B lanes/astra/C-degree5/verify_positive.py
python3 -B lanes/astra/C-degree5/verify_rank.py
python3 -B lanes/astra/C-degree5/generate_lean.py --check
cd lean && lake build LogicUnity.Lanes.AstraC5.ProofsBitMoments5
```

The repository’s independent `tracks/C-collatz/code/bit_moments.py::verify` also passed on the 32-bit weighting.

The generator reads `positive_k13_small.json` and emits one data module, eight cumulative route blocks, a moment check, and the main theorem. The route blocks build in order to limit peak memory. `MomentTrie.lean` proves that a recursively checked signed endpoint histogram implies the repository's `moment` equalities. Each false mask bit adds the two histogram branches, and each true bit selects the right branch and consumes one degree. `no_strict_of_bitDegree5` applies the repository's `no_strict_of_moments` under weak orientation and first diagonal entries ≥1. The accompanying triangular theorem invokes `triangular_bitDegree` in dimension ≤5. Both final theorems report exactly `propext`, `Classical.choice`, and `Quot.sound`. All generated Lean sources reproduced byte for byte. [Generator](generate_lean.py) · [Histogram proof](../../../lean/LogicUnity/Lanes/AstraC5/MomentTrie.lean) · [Main module](../../../lean/LogicUnity/Lanes/AstraC5/ProofsBitMoments5.lean)
