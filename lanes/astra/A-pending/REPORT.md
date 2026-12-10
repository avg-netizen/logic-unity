# Pending copies in Track A

The raw ranks of whole `U5` terms are **exactly the ordinals below Λ**. Allowing one ordinary sibling after the pending copy at the terminal marker gives a term type with raw ranks **exactly the ordinals at most Λ**. Both statements are kernel-checked. Λ is the first common fixed point of an explicit countable family of normal functions, and Γ₁ < Λ. A seven-row pattern already has rank Λ. The unrestricted N/C/T/K grammar attains larger ranks.

The row rules below cover all three positions in the question. They agree with Qi's operations on all 35,389 K patterns through nine variable rows. The full dictionary has an executed check, and several fragments have unbounded raw Lean proofs. A rank theorem for arbitrary children of K remains open. The old scalar treatment assigns provably impossible ordinals to examples on which its checker returns `ok`.

## The general row dictionary

**CONJECTURE, with exhaustive finite agreement.** Use ordered forests with heads N, C, T and K(d). The integer d counts enclosing markers from the inside, beginning at zero. The converter uses the triple of the referenced unit to recover d. During a rightmost traversal, entering C saves the owner's head and the ordered items preceding that C. Entering the body of T binds the saved tree and its capture depth. The following three rules predict the literal output including the step on every row.

| Rightmost case | Operation |
|---|---|
| The last root is an ordinary leaf | Delete it, giving the successor predecessor. |
| The last child of a node H is an ordinary leaf | For E(m), replace H by $2^m$ consecutive copies of H with that leaf removed. Keep H's original head, including a K head. |
| The last row is a childless C, T or K(d) | For M, replace it by the source snapshot. C and T read their unit's source. K(d) reads the indicated enclosing binder. Lift free marker indices through the intervening binders and preserve indices bound inside the snapshot. |

The tree operation uses no row indices, `blp.M`, or `blp.E`. A K with children is visited like any other node until its head becomes terminal. This distinction matters even when the source being cloned itself has a K head. One legal input with an incorrect case, altered step, wrong output row or captured binding falsifies the dictionary. [Implementation](scoped_terms.py)

**EXECUTED.** The following bounds count rows *after* the two fixed base rows. The nine-row enumeration therefore reaches eleven raw rows. Each comparison includes both conversion round trips, the raw case, and exact raw output for every applicable m.

| Inputs | Bound and result |
|---|---|
| All 35,389 K patterns | Up to nine variable rows. M, deletion and E(0,1,2) all agreed. Of the 24,640 inputs outside U5, 12,200 were M, 10,438 limit and 2,002 successor. There were 86 inputs with an outer reference. |
| Children of all such inputs through eight variable rows | A further 5,884 inputs with multiplicity. All next-step comparisons agreed for m through 2. |
| 10,000 distinct seeded inputs | 10–30 variable rows, seed 1163. All first steps through m=3 agreed, as did the next steps through m=2 on all 13,384 outputs with multiplicity. Maximum binder distance was 1 in 2,166 inputs and 2 in 73. |
| One 13-variable-row capture witness | A copied K head moves to depth 1. Inside a marker of that same copy, one locally bound K stays at depth 0 while a free K moves to depth 2. |

The selection of exhaustive inputs uses legal insertions along the open ancestor path. The oracle is the repository's `blp.py`. E(0) is an additional diagnostic. Definition 4.10 takes the supremum over m ≥ 1. [Exhaustive results](rules-9.json) · [Stress results and capture witness](stress-30.json)

**CONJECTURE, with an executed descent measure.** Index the variable rows by their literal indices. Put $d_i=0$ on N. On C let $c=i$, and on T or K let c be its source-unit index. Put $d_i=1+d_{c-1}$. The claim is that the last value counts exactly the M steps until the first nontransient case. The source snapshot ends immediately before c. All original 35,389 K patterns and the M steps prescribed by this count agreed with the raw operation, with initial counts 0, 1, 2, 3, 4, 5 occurring 17,846, 11,725, 4,485, 1,134, 184, 15 times. A transient step failing to decrease this measure by one, or a positive measure at a limit or successor, falsifies the claim. [Certificates](certificates-9.json)

## The ordinal and its exact range

Write $V_f(a,b)=\operatorname{veblenWith}(f,a,b)$, using the Lean convention $V_f(0,b)=f(b)$. Define

$$
 f_0(s)=\omega^s,\qquad f_{n+1}(a)=V_{f_n}(a,0),\qquad
 \Lambda=\sup_{n<\omega} f_{n+1}(\omega).
$$

For the limit-forest actions let $g_0(s)=s+\omega^s$, $P(g)(s)=\mathrm{MH}(g,\omega^{\omega^s})(s)$, and $g_{n+1}=P(g_n)$. Each marker carrying its own bare K applies P to the *previous operation*. This is where evaluation at a single, fixed owner argument loses information.

**PROVED.** If f is normal, f(0)>0, every f-fixed point is an epsilon number, g is expansive and the supremum of g's finite iterates from s is the first f-fixed point above s, then the diagonal $a\mapsto V_f(a,0)$ and P(g) satisfy the same hypotheses. Indeed P(g)(s) is the least point strictly above s fixed by every $V_f(j,-)$ for $j<\omega^{\omega^s}$. In particular $g_{n+1}(0)=f_{n+1}(\omega)$. The least ordinal fixed by every $f_n$ is Λ. More generally $\sup_n g_n(s)$ is the least common fixed point strictly above s, so it sends the b-th such point to the (b+1)-st. The symbols $f_n$ and Λ give an intrinsic specification without choosing a ternary Veblen convention. [Relative calibration](../../../lean/LogicUnity/Lanes/AstraA/Relative.lean) · [Finite actions](../../../lean/LogicUnity/Lanes/AstraA/Pending.lean) · [Common fixed points](../../../lean/LogicUnity/Lanes/AstraA/LimitAction.lean)

**PROVED.** `Range.u5_raw_range` gives

$$
 (\exists x,\;\mathrm{Top5}(x)\land\mathrm{HasRankRaw}(\mathrm{pat5}(x),\alpha))
 \;\longleftrightarrow\;\alpha<\Lambda .
$$

For the upper bound, each term operation is dominated by a finite $g_n$ on larger comparison arguments above some floor $b<\Lambda$. Comparing *two* inputs propagates this estimate through both Hier and MH. For the converse, use Cantor normal form and induction on the target ordinal. An epsilon number α below Λ has a first $n+1$ for which $f_{n+1}(α)\ne α$. With $V=V_{f_n}$, take the least o with $V(o,α)\ne α$. Then $α=V(o,γ)$ for some $o,γ<α$. A prefix of n bare pending markers realizes the new base, ordinary markers realize index o, and ordinary limit rows realize the argument. This proof uses the repository theorem `LogicUnity.TrackA.Raw.raw_rank5` to pass to literal rows. [Upper bound](../../../lean/LogicUnity/Lanes/AstraA/U5Bound.lean) · [Surjectivity and exact range](../../../lean/LogicUnity/Lanes/AstraA/U5Range.lean)

**PROVED.** `TailTerm` includes every whole U5 term. Its new constructor places a unit at the child of the final root. It permits an arbitrary preceding root forest r, owner items i, unit forest l, and marker children k in their U5 placement classes. The terminal marker then contains its own K followed by one ordinary leaf. With $A_k(g)(s)=\mathrm{MH}(g,\omega^{t_5(k)+\omega^s})(s)$, its raw rank is

$$
 t_5(r)+\omega^{\omega^{\sup_{n<\omega} A_k^n(\mathrm{op}_5(l))(t_5(i))}} .
$$

For every m, `E_tail` returns the raw U5 pattern with $2^m$ copies of the truncated marker. These indices are cofinal because each operator extension strictly increases its value. `TailTerm.rank_iff` gives the rank theorem, and `tail_raw_range` gives the exact interval $[0,\Lambda]$. The new constructor has the stated terminal placement. Recursively nesting it inside an earlier argument is a separate problem. [Term, exact E rule and rank](../../../lean/LogicUnity/Lanes/AstraA/Tail.lean) · [Exact range](../../../lean/LogicUnity/Lanes/AstraA/TailRange.lean)

**PROVED.** The expression for the new constructor simplifies to **Λ for every allowed r, i, l, k**. For the lower bound, the nth iterate of the new marker dominates $g_n(0)$. Every finite iterate is a U5 approximant below Λ, which gives the reverse bound by continuity. The theorem is `raw_tail_exact`. [Saturation theorem](../../../lean/LogicUnity/Lanes/AstraA/Saturation.lean)

### Literal witnesses

In the table, a displayed pattern omits the two fixed base rows. The eight-row pattern Q is `N(0) N(3) C(3,4) T(3,4,5) K(3,4,5,6) N(6)`.

| Grade | Pattern | Raw result and Lean theorem |
|---|---|---|
| PROVED | The unit of Q followed by j bare marker–K pairs, j ≥ 1, with no final leaf | Rank $f_j(\omega)$, `raw_rank_rung`. |
| PROVED | Q | E(m) has $2^m$ such pairs for all m. Rank Λ, strictly above Γ₁. `E_sibling`, `raw_rank_sibling`, `gamma_one_lt_sibling`. |
| PROVED | n+1 successive copies of the gamma unit at the same node | Rank Γₙ for each finite n, `raw_rank_gamma_nat`. |
| PROVED | Replace Q's last N(6) with a second K on the same triple and parent | M gives Q, hence rank Λ, `raw_rank_twoCopies`. |
| PROVED | Replace Q's last N(6) with N(7), a child of K | E(1) is the two-K pattern. Every rank of this input is ≥ Λ, `child_lower`. Existence and the exact value remain open. |
| PROVED | `N(0) N(3) N(3) N(0) C(2,6)` | Exactly Λ in seven raw rows, `raw_rank_seven`. Its relocated prefix has value ω², which Λ absorbs. The earlier A-R32 seven-row Γ₀ pattern has N(0) at the third displayed position. |
| PROVED | Q followed by an ordinary forest F of new roots | Rank $\Lambda+o(F)$, `raw_beyond_sibling`. One leaf already gives Λ+1. More generally `raw_forest_suffix` adds $o(F)$ after any ranked raw prefix beginning with the base. |

[Finite Γ witnesses and Q](../../../lean/LogicUnity/Lanes/AstraA/Sibling.lean) · [Two copies and K with a child](../../../lean/LogicUnity/Lanes/AstraA/Boundary.lean) · [Seven-row witness](../../../lean/LogicUnity/Lanes/AstraA/Seven.lean) · [Ordinary suffixes](../../../lean/LogicUnity/Lanes/AstraA/ForestSuffix.lean)

**PROVED.** For the child N(7) witness the entire first fundamental sequence and the following M step now have raw formulas. Let F(d) be the same root, owner, unit and marker followed by d bare K rows on that marker. For every m, E(child,m) = F(2ᵐ). For every d ≥ 0, M on F(d+1) leaves the first d K rows in place and replaces the last one by an ordinary leaf under row 6. This is a transient case, so the two sides have the same rank whenever either has one. The theorems are `CopyChild.E_child`, `M_flat`, and `rank_flat_iff` in that module. Its `iter_heads` lemma also proves E's doubling for any consecutive string of identical fixed-prefix heads whose earlier entries precede the block. [Raw K-with-child proofs](../../../lean/LogicUnity/Lanes/AstraA/CopyChild.lean)

### A genuine outer reference

**PROVED.** Put p earlier ordinary leaf children on the outer owner and q on the inner owner. The outer unit has a marker containing an ordinary child with the inner unit. The inner unit's marker has a terminal K referring back to the *outer* triple. For every finite p,q its raw rank is

$$
 \varphi\bigl(\varphi(\omega^{\omega^p},0),0\bigr).
$$

The independence of q follows because the finite inner input lies below the first fixed point in question. The raw M step places a copy of the p leaves under the terminal node. For p=1, q=2, changing only the K triple to the inner one produces two leaves there and changes the evaluated rank of the M image to $\varphi(\varphi(\omega^{\omega^2},0),0)$. The outer formula is `OuterValue.rank_outer_leaves`; the inner comparison is an executed example. [Lean family](../../../lean/LogicUnity/Lanes/AstraA/OuterValue.lean) · [Example rows](certificates-9.json)

**PROVED.** `Outer.copied_outer` covers any intervening raw rows when the source interval is exactly rows y through c−1 and its entries lie at most at c and outside the gap (x,y), with $x<y<c<a<j$. The map sends x to the destination parent a, translates entries ≥y by j−y, and preserves entries <x. In particular an outer triple on a K source head survives copying. `Outer.rank_after_outer` promotes this Copied equation to M and rank when the ordinary source and replacement meet the stated U5 hypotheses. [Outer copying lemmas](../../../lean/LogicUnity/Lanes/AstraA/Outer.lean)

## Numerical check and counterexamples

**EXECUTED.** The numerical checker compared its notation values along independent raw operations. Successors require predecessor+1, M requires equality, and a limit requires all of E(0), E(1), E(2) to evaluate strictly increasingly below its value. Here a complete check means the parent and *all* required children evaluated. On the same 35,389 K inputs the counts were as follows.

| | Complete | Of these, previously “not evaluated” | Incomplete |
|---|---:|---:|---:|
| Inside U5 | 7,686 | 2,022 | 3,063 |
| Outside U5 | 1,013 | 315 | 23,627 |
| Total | **8,699** | **2,337** | **26,690** |

There were zero failed complete checks. On all 4,270 K-free controls through seven variable rows, the calculator produced normal forms identical to the old implementation in 4,082 cases and declined the other 188. The numerical code handles finite relative Veblen levels, common-fixed-point enumeration, and selected compositions of markers. Many U5 terms already covered by the general Lean theorem lie outside its executable normalization rules. [Numerical results](values-relative-9.json) · [Valuation](valuation.py) · [Ordinal operations](ordinals.py)

**EXECUTED.** A three-layer check started from all 3,326 K inputs through eight variable rows and used m = 0, 1, 2, 3. At the three successive layers it compared 2,525, 5,134, and 11,805 parent–child edges with both values available. All agreed. Exactly 1,169 initial patterns had every required value throughout all three layers. Available edges were also tested when a sibling value was unsupported. [Three-layer checks](deep-values-8.json)

**CONJECTURE.** Each returned numerical value is the raw rank. A raw M changing the value, a successor missing the +1, or a limit whose positive-index E values have a different supremum falsifies this. The finite inequality checks do not establish cofinality. The kernel results above are independent of the Python implementation.

**REFUTED.** Evaluating a pending copy at a frozen owner value and adding the resulting marker counts gives wrong values, including successful old checks.

| Last row after the first K of Q | Old `V4` | Old `level4.check` | Kernel result |
|---|---|---|---|
| N(6), its sibling | φ(ω²,0) | not evaluated | Λ |
| K again | φ(ω²,0) | ok | Λ |
| N(7), its child | φ(ω^ω,0) | ok | any rank ≥ Λ |

For the last row of the table even E(0), E(1), E(2) each return `ok` in the old checker. The predicted ordinals are below Γ₀. These counterexamples concern applying the scalar evaluator to unrestricted pending copies. The A-R32 theorem for its placed terms remains available. [Recorded values, verdicts and children](certificates-9.json)

## Relocation and Qi's two named patterns

**PROVED.** `Relocation.relocation` establishes LU-A-E6 for every nonempty finite ordinary forest f before the final root. Let X be the encoded rows of f, $y=3+|X|$, and $X=Y\mathbin{++}[N(a,j)]$, so $j+1=y$. Starting with the base, X, a new root y, and C(2,y), three literal M steps give the base and X followed by

$$
 N(0,y),\ N(y,y+1),\ C(y,y+1),\ \mathrm{shift}_y(Y),\ N(b,y+j),
 \qquad b=\begin{cases} y+2 & a=0,\\ y+a & a>0.\end{cases}
$$

Here N(parent,index) makes the row index explicit. The shift adds y to *every entry* of the rows of Y and retains their steps. The first full completion inserts exactly 2, the second M shifts row 2 and X, and the third restores the last row's base triple. Lean proves all intermediate case and row equalities (`first`, `second`, `third`) and checks that the final case is limit. [Relocation proof](../../../lean/LogicUnity/Lanes/AstraA/Relocation.lean)

**PROVED.** Both named patterns contain `(0,1,2,3,4,5)/2` at row 4. Every N/C/T/K variable row has length equal to its step plus three. `Named.excluded` verifies that both literal inputs violate this necessary condition. `Named.named_cases` gives limit for BO and M for INIT. For every m, `Named.E_bo` gives the first four original rows followed by $2^m$ pairs. A pair starting at i consists of $N(0,i)$ and $(2,i,i+1,i+2)/1$. The first pair starts at 5 and each subsequent pair starts two rows later. Thus the whole first fundamental sequence remains outside the grammar. **EXECUTED.** The same obstruction survives in seven consecutive inspected INIT states, and the lengths and prefixes of BO's E(0) through E(7) agree with the formula. No numerical rank for either named pattern follows here. Qi announces $r(p_{BO})=\psi(\Omega_\omega)$ and proves rank existence for INIT assuming I2. [Named proofs](../../../lean/LogicUnity/Lanes/AstraA/Named.lean) · [Qi's local source, Definition 4.10 and subsequent theorem](../../../sources/qi-notes-on-laver-tables-arxiv-2501.06733-source.tex)

## What remains and what to test next

**CONJECTURE.** A tractable next family is one marker with d successive bare K children referring to its own source. Let `It(B,α,g)` iterate an operator transformer B, starting at g, with pointwise suprema at limit stages. Set $B_0(g)(s)=\mathrm{Hier}(g,\omega^s)(s)$, and

$$
 B_{d+1}(g)(s)=\mathrm{It}(B_d,\omega^{\omega^s},g)(s).
$$

The proposed action of this marker is $B_d$. The case d=1 gives the proved P. At d=2, empty owner and initial $g_0$, it gives the proved Λ. For the N(7) child witness, E(m) gives $2^m$ copies of K under one marker. The prediction is the positive-m supremum of $\omega^{\omega^{B_{2^m}(g_0)(0)}}$. This is a testable proposal beyond the lower bound. The first outstanding test is the four-K pattern and its M image at several owner values. A different ranked M image or a failing limit-supremum equation falsifies the proposed transformer. Proving the captured-source substitution rule at arbitrary depth is the separate step needed to transfer any such valuation to every scoped term.

For the named patterns, extending the permitted step on row 4 changes what `ap` copies. The first target there is the last pair in the explicit BO sequence, with the four-row prefix retained in every subsequent raw equation. No current range theorem identifies the resulting ordinal with a ternary Veblen value or with Qi's collapsing-function notation.

## Reproduction

From the repository root, the following are the Python commands used. The JSON files above retain the counts and witnesses.

```bash
source ~/.local/share/python-env/bin/activate
python -B lanes/astra/A-pending/check_rules.py --bound 9 --mmax 2 --deep 8
python -B lanes/astra/A-pending/stress.py
python -B lanes/astra/A-pending/check_values.py --bound 9 --mmax 2
python -B lanes/astra/A-pending/certificates.py
python -B lanes/astra/A-pending/deep_values.py
```

All lane Lean identifiers above are relative to `LogicUnity.Lanes.AstraA`, except repository identifiers explicitly named otherwise. All seventeen lane modules built successfully. The combined build reports only `propext`, `Classical.choice`, and `Quot.sound` among the axioms of the printed lane theorems. Each source ends with `#print axioms`. [Verification log](verified-build.log)

```bash
cd lean
lake build LogicUnity.Lanes.AstraA.Saturation LogicUnity.Lanes.AstraA.Seven \
  LogicUnity.Lanes.AstraA.LimitAction LogicUnity.Lanes.AstraA.Relocation \
  LogicUnity.Lanes.AstraA.OuterValue LogicUnity.Lanes.AstraA.ForestSuffix \
  LogicUnity.Lanes.AstraA.Named LogicUnity.Lanes.AstraA.CopyChild
```
