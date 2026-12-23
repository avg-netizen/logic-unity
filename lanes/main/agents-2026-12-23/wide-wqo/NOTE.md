# CROSS-ROOT: structural well-quasi-orders on `OrdZ`, `OrdP` and `OrdW`

23 December 2026, Claude lane. Modules `RoadCrossRootWqo{Vemb,Vcls,Vpre,Vanti,Vpts,Vwide,Vrow}`. Everything below is [Lean] unless marked.

## 1. `OrdZ` and `OrdP` (`WqoVemb`, `WqoVcls`)

`Te.emb r s t` on terms with letters compared by `r`: `s` embeds in `ω^e + t` if `s` is a sum `x + y` (cut anywhere, `Te.app`) with `x` in `e` and `y` in `t`, or
`s = ω^e' + t'` with `e'` in `e` and `t'` in `t`; `s` embeds in `ε_f + t` if it embeds in `t`, or `s = ε_g + t'` with `r g f` and `t'` in `t`.
This is the embedding of ordered forests. `emb_refl`, `emb_trans`, `emb_wqo` (Kruskal) for every `r` with these properties; `emb_val`: monotone for the value, if `r` is
monotone on the letters that occur. The terms need not be normal.

`covP P Q p q` (`p : OrdP P`, `q : OrdP Q`): the embedding of `termP P p` in `termP Q q`, the letters (descriptions) compared by `Tr.le` of `treeW`. A Boolean.
- `covP_rank`: `covP P Q p q = true`, `HasRankRaw P x`, `HasRankRaw Q y` imply `x ≤ y`. `covP_refl`, `covP_trans`.
- `covP_wqo`: in every sequence of tapes of `OrdP` an earlier one is covered by a later one.
- `covP_ranks`: the answer depends only on the two ranks, not on tapes or proofs. `covP_equiv`: covered both ways exactly if the ranks are equal.
- `covP_base`: on `stem ++ U`, `stem ++ V` with `TreeBase U`, `TreeBase V` it is `cov U V`. So it extends the order of `tape-wqo`.
- `covPT`: together with the comparison of the rows (`rowsLe`) it is also antisymmetric, and still a well-quasi-order.
- `covZ` on `OrdZ` is the same relation (`covZ_eq`), with `covZ_rank`, `covZ_wqo`.

## 2. `OrdW` (`WqoVpts`, `WqoVwide`)

`Tm.le`, `At.has`, `At.le`, by structural recursion on the larger side. A term may go down into the index of `ε_c` and into position, coefficient and number of a point
`S_i(p,q,c)`. Letters match: seed with seed; `ε_c'` with `ε_c`, and with `S_i(p,q,c)`, if `c'` embeds in `c`; `S_i'(p',q',c')` with `S_i(p,q,c)` if `i' ≤ i` and all three parts embed.
- `Tm.le_refl`, `Tm.le_trans`, `Tm.le_wqo`, `At.le_wqo`: for all terms, normal or not.
- `mv_mono`: `S_i(p,q,c) ≤ S_j(p',q',d)` in value if `i ≤ j`, `p ≤ p'`, `q ≤ q'`, `c ≤ d` in value and `q'`, `d` lie below the second point.
- `Tm.le_val`, `At.has_val`: monotone for the value if the **larger** term is normal; the smaller one is arbitrary.
- `covW`, on `OrdW`: `covW_rank`, `covW_refl`, `covW_trans`, `covW_wqo`, `covW_ranks`, `covW_equiv`, as for `covP`.
- `emb_back`: `Te.emb` with letters compared by `At.le` is contained in it; `bare_le`: equal to it if the larger term has no epsilon numbers.

**False comparisons of the parameters.** Here `S_i(p,q) = S_i(p,q,1)` and `C` is the seed.
- `coef_free`: over every normal `b ≥ C` lies the normal point `S_0(C,b)`, with the least stage, position and number. So the coefficient may not be left out, and
  the lexicographic order of (stage, position, coefficient) is false: take `b = S_1(C,C)`.
- `pos_free`: over every normal `b ≥ C` lies the normal point `S_0(b,C)`. So the position may not be left out.
- `num_free`: over every normal `b` lies a normal point with the value `S_0(C,C,b+1)`. So the number may not be left out.
- `swap_false`: `S_0(C,a) < S_0(a,C)` for `a = S_0(C,C)`: position and coefficient may not be exchanged.
- `kind_false`: `ε_1 < S_0(C,C,1)` and `ε_0 < C`: a point is not below the epsilon number of the same number, and the seed is not below every epsilon number.
- `stage_missing`: `S_0(a,C) < S_1(C,C)` is true and `At.le` does not see it. The relation is not the largest monotone one.

## 3. How much smaller than the comparison of ranks (`WqoVanti`, `WqoVwide`)

- `mx_anti`, `anti_tapes`, `anti_tapesW`: for each `k` the `k+1` ranks `ω·i + (2k-2i)`, `i ≤ k`, are pairwise incomparable. All are below `ω²`. `k = 1`: `2, ω`. `k = 2`: `4, ω+2, ω·2`.
- `two_least`, `three_least` (and `two_leastW`, `three_leastW`): of two incomparable tapes one has a rank `≥ ω`; of three pairwise incomparable ones one has a rank `≥ ω·2`.
  By the examples both bounds are attained. "Smallest" is meant for the largest rank of the antichain; the other members are not claimed to be least.

## 4. Embeddings of rows (`WqoVpre`, `WqoVanti`, `WqoVrow`)

**On arbitrary tapes it does not go through** as asked, already below ε₀.
- `prefix_not_cov`: a tape of rank 2 is a prefix of a tape of rank ω (rank of `2 + ω`) and `covP` fails. So no relation that contains the prefixes implies `covP`.
- `prefix_forces`: a relation on tapes of `OrdP` of rank below `β` that contains the prefixes and does not separate equal ranks holds whenever `rank P ≤ rank Q`. No transitivity is assumed.

**On canonical tapes it does.** `RowEmb P Q`: a strictly increasing map `f` of rows with `Anc P i j ↔ Anc Q (f i) (f j)`; `Anc` is the transitive closure of "row `j` has marker 3 and its first
own entry points to row `i`".
- `rowEmb_iff`: for terms `s`, `t` without epsilon numbers, `RowEmb (tapeZ s) (tapeZ t) ↔ tzLe s t = true`. No normality.
- `covP_rows`: for tapes of `OrdP` of rank below ε₀, `covP P Q p q = true ↔ RowEmb (tapeZ (termP P p)) (tapeZ (termP Q q))`. The right side speaks about rows, but
  the canonical tapes are found through the reader.
- `one_way`: with `→` in place of `↔` the tape of 2 embeds in the tape of ω. So the references must be respected in both directions.
- The entry for the preceding row is not respected by `RowEmb`, and it cannot be if rows are left out.

## Not covered

- Row embeddings of canonical tapes from ε₀ on, and of tapes that are not canonical (beyond the obstruction).
- (Settled later, audit-14, `RoadCrossRootWqoVboth`: `covW` and `covP` agree on `OrdP` if the larger rank is below `ε_1` (`both_low`); at the ranks 1 and `ε_1` only `covW` holds (`onlyW`), at `ε_0` and `C` only `covP` (`onlyP`).)
- Whether these are the largest monotone relations of their kind (for `At.le`: no). No order types, no strength. Nothing about `OrdK`, `OrdC`.

## Checks

`scratch/build-summary.log`. `Vrow` is the slowest module (14 s).
