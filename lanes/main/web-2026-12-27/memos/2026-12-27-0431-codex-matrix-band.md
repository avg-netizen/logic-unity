# RANK (W) — the exact matrix height, 27 December 2026

**[Lean]** `CodexMatrixDecHeight.lean`, namespace `LogicUnity.CrossRepo.CodexMatrixDec`. Checked on 27 December with `/srv/vault/projects/gemini-mcp/bin/lean -j2 CodexMatrixDecHeight.lean` in scratch. Exit 0. All eleven axiom checks report only `propext`, `Classical.choice`, and `Quot.sound`. Two unused simp argument warnings on line 194. No additional dependencies outside the project.

## Result

Write $T_h$ for the order type of standard Bashicu matrices with $h$ rows (`type (PatMat.StdLt h)`). For $h ≥ 1$ the supremum of the raw Qi ranks of all leftward matrix layouts of height $h$ is **exactly $T_h$**. In particular the supremum of `spineRank h n` over $n$ is $T_h$. The preceding band had $T_{h-1}$ on the lower side. The new lower bound saves one row of parents without increasing any parent depth, at the cost of doubling the number of columns.

The construction strengthens the pointwise bound too. If $A$ is a standard matrix at height $h$ with $m$ columns, its position in the standard order is at most the rank of the height-$h$ spine with $2m$ columns (one column suffices when $m=0$). This gives valid tapes with maximum row length $\max(6,2h+3)$ cofinal in $T_h$ for every positive height. Thus $T_h≤\mathrm{allNarrowSup}(\max(6,2h+3))$. No large-cardinal premise is needed.

## Proof

Use zero-based indices. In a parent matrix $P$ replace each column $L_j$ by two columns

$$
     B(P)_{2j} = [2p : p \in L_j],\qquad B(P)_{2j+1} = [2j].
$$

The order in the first list is unchanged. The second column is a singleton that points to the first. Leftwardness and nesting are preserved. On even columns the original paths of ancestors simply use doubled indices. Odd columns have only a parent in row zero. The bound on height is preserved whenever the bound is positive.

A first identity is exact, including the odd columns. Write $S$ for the prefix preceding $L$ and $c$ for the last parent of $L$. For every $n$,

$$B(\mathrm{expandAt}(S,L,c,n))=
\mathrm{expandAt}(B(S),2L,2c,n).$$

Indeed, at copy $i$ the shift on old even parents is doubled. The first real column in the copy retains the lower parents of $L$ shifted by $i(|S|-c)$ and the higher parents of $S_c$ unchanged. The singleton just after $S_c$ shifts by $(i+1)(|S|-c)$ in original-column units, so it points to the first new real column. All subsequent singletons in the block shift by that same amount. This is the reason for placing one singleton **after every column**.

The strict inequality to prove is that every unrestricted expansion $P'$ of a nonempty good $P$ has $\operatorname{rank}(B(P'))<\operatorname{rank}(B(P))$, using Qi ranks. Ranks of all these good matrices exist by `ranked_good_matrix` and `rank_matrix`. Proper prefixes strictly decrease rank (`Rank.lt_prefix`), calls weakly decrease it (`Rank.call`), and covers between good matrices bound it (`Rank.cover`).

* For a zero column the operation just drops the last pair.
* For $L=[c]$, drop its final singleton by a strict prefix. Call the remaining last column at a permitted index $2^{n+1}-1≥n$, then use the prefix ending after exactly $n$ blocks and the identity above.
* For a higher column, calling the final singleton at the same index leaves $B(S)$ followed by $2^{n+1}$ identical copies of $2L$. Use $n$ of them, one per round, as follows.

For clarity let $U$ be any current prefix and $M=l+[b]$ a column with at least two parents. Suppose that $U+[M]$ is good. A stack $U+[M]^{k+2}$ is good too, since the repeated columns have identical parents, all strictly inside $U$. Put $d=|U|-b$, let $V$ be the single new block obtained from $U,M,b$, and let $M'$ be $M$ shifted by $d$ at $b$. A single high call on the stack gives a matrix that covers

$$U+V+[M']^{k+1}.$$

In fact the result retains $D=[M]^{k+1}$ between $U$ and the new block and shifts all new addresses from $|U|$ on by $|D|$. The comparison map is the identity below $|U|$ and adds $|D|$ above it. The first new column has no parents at or above $|U|$. For the other columns the identity of shifts is $\mathrm{sh}(b,d+|D|)=\mathrm{sh}(|U|,|D|)\circ\mathrm{sh}(b,d)$. This is precisely `cover_insert` applied to the displayed stack. Goodness follows for the next stack from `block_step` and repetition.

Iterating this argument with `round_eq` and the call simulation `sim` gives a reachable matrix covering the $n$-block prefix followed by at least one remaining shifted copy. Pass through the cover and then take the **strict** prefix deleting those remaining copies. By the first identity that prefix is $B(P')$, complete with the singletons needed to start again. In particular no new parent row is needed in the high case.

Induction on expansion accessibility therefore bounds the full expansion rank of any good $P$ by the Qi rank of $B(P)$. For $P=\mathrm{form}(A)$, `RoadMatrixTapeTypes.rank_form` identifies the left side with the position of $A$. By `left_rank_le_spine` the right side is at most `spineRank h (2*m-1)` with natural subtraction. The spine ranks are strictly increasing, so every ordinal below $T_h$ lies strictly below one of them. The reverse inequality is `height_cofinal_upper`, and `fixed_height_exact` transfers equality to all leftward layouts. The width statement follows from `spineRank_lay`, `valid_tape`, `ok_lay`, `spine_bound` and `left_layout_width`.

## Scope

This closes the band in `DotRankLeftwardHeightBand` for every positive height. It gives a lower bound for the unrestricted width supremum. It does not bound arbitrary Qi tapes of that width, decide whether a single width is cofinal in the stable ranks, or imply that a single tape reaches the supremum over all matrix heights. The lower bound compares expansion ranks with ranks of the transformed matrices. No equality of those two ranks for an individual matrix is asserted.


## Four-column witnesses and strictness

Use the same comparison with $P=\mathrm{seed}(h+1)$, for **every** natural $h$ including zero. Its expansion rank is $T_h$ by `rank_seed`. Its paired version $[[],[0],[0,\ldots,0],[2]]$ has four columns and height $h+1$. The spine of that same height with four columns is exactly `four (h+1)`. Therefore the actual rank $r_{h+1}$ of the previously filed $4h+10$-row tape `rankWitness (h+1)` satisfies

$$T_h \le r_{h+1} < T_{h+1}.$$

The upper bound is `left_rank_below_standard_type`. The lower bound improves `RoadMatrixTapeTypes.rankWitness_type` by one level, and also applies at the bottom. In particular every adjacent pair of standard matrix types and every adjacent pair of these explicit witness ranks is strictly increasing. As a consequence a single fixed matrix height never suffices even to cover the witness family, while arbitrary valid tapes of fixed row width remain a separate question.


## The stable bound

The tape of **any** such layout is stable. In fact, in `MatrixTape.mk` the base rows and three-entry or six-entry rows are unsuitable. A suitable row at $k=1$ has no parent and has entries $[0,1,2,e+1,e+2]$ with stride 2. The test `AstraA2.Local` checks the third-from-last entry of row 2, namely 1, against the lower endpoint 1. At $k≥2$ a suitable row must have a parent $c$. Its two consecutive ranges and stride $k+1$ give endpoints $\mathrm{pos}(c)+k$ and $e$. Row $e$ is the initial row of this very band, $[0,e,e+1]$, with third-from-last entry zero. Thus the local test holds at every suitable row, with the referenced row already inside the tape. Apply `stable_of_local`.

Consequently $T_h≤\mathrm{RoadRankC.narrowSup}(\max(6,2h+3))$ for $h≥1$, strengthening the unrestricted-width inequality. Taking the supremum over $h$ by `PatMat.type_all` gives $\mathrm{type}(\mathrm{HunAll})≤\mathrm{stableSup}$, using $T_0<T_1$ for the omitted zero height.



## Lean results

* `pairs_drop` and `pairs_lower` prove the strict step and expansion-rank comparison for every good parent matrix.
* `height_exact` and `exact_layout_bound` give equality for the spine and the sharp universal bound for arbitrary leftward layouts at every positive height.
* `sharp_witness`, `strict_levels`, and `witness_strict` give the four-column bounds and both strict hierarchies.
* `width_cofinal`, `stable_tape`, `stable_width`, and `stable_all` give the valid tape witnesses, stability, the fixed-width lower bounds and the full stable lower bound. The unrestricted inequality in the first paragraph also follows by inclusion from `stable_width`.

### Axiom output

```
'LogicUnity.CrossRepo.CodexMatrixDec.pairs_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.CodexMatrixDec.pairs_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.CodexMatrixDec.height_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.CodexMatrixDec.sharp_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.CodexMatrixDec.strict_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.CodexMatrixDec.width_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.CodexMatrixDec.stable_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.CodexMatrixDec.stable_width' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.CodexMatrixDec.stable_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.CodexMatrixDec.exact_layout_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.CodexMatrixDec.witness_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
```
