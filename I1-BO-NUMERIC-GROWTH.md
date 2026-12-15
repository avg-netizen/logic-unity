# Arc 1: p_BO, the compact limit, and gain 2 have different numerical costs

Let g(x)=x·2^x. At every positive input m, write

- b = f(p_BO,m),
- z = f(gainLimit,m), the compact limit's Qi output,
- v = f(ParamChildBlock.block,m), the explicit gain-two block's Qi output.

All three evaluations exist unconditionally by the existing raw ranks. If g^[r] means r-fold iteration, the new result is

    v ≤ z,       g^[2^m−1](z) ≤ b.

In particular z·2^z ≤ b. The number of guaranteed iterations itself grows with the input.

The roots p_BO and gainLimit nevertheless have the same raw ordinal rank. More strongly, their respective positive E children have the same rank at each index. Thus matching the entire sequence of child ranks still does not determine Qi's numerical growth at equal input. Since z>m, the discrepancy is not even bounded by a constant ratio. This is a same-input comparison, not a claim about growth modulo argument reparametrization.

If Laver's F is total, the previous dyadic cap estimate on the seven-row p_BO yields

    F(m+7) ≥ 2^b ≥ 2^(g^[2^m−1](z)) ≥ 2^(g^[2^m−1](v)).

This extracts an iterated-exponential lower bound in the compact/gain-two output at the p_BO offset. It does not identify the ordinal of p_BO with a named collapsing notation, bound F from above, or prove general_i1.

## Proof

1. The E child of p_BO at m is the paired stage k=2^m, while gainLimit takes compact(k). The existing rank comparison is not sufficient to compare these evaluations.
2. Mark erasure projects the entire numerical computation of the paired stage to bare(k+1), preserving output. The mark-stripping M is numerically neutral; all aligned successors keep their actual iteration trace.
3. The two M operations at the head of bare(k+1) expose an isolated suffix over the old U=bare(k). On the standard base the same suffix is exactly compact(k). At the larger base, every evaluation on U is at least g(g(m)): U has the first genuine successor as a prefix, and at that node the evaluator iterates g exactly 2^x times at input x. All recursive arguments remain at least the original m, so after counting the old base application once, at least 2^m−1 more iterations remain at every terminal comparison.
4. The frozen-suffix transfer moves this lower bound through the whole computation. A limit uses the same E choice at the same input, an M or deletion matches its exact call, and the successor iteration handles enlarged intermediate inputs by numerical monotonicity on the smaller stable tape. This uses literal raw accessibility of the compact suffix, not a universal rank assumption. The conclusion is the general amplification lemma: replacing the terminal base by one with output ≥W of the old base's output amplifies the final output by W, for monotone expansive W, provided the bound holds at every input at least the initial input.
5. The checked seven M rewrites taking compact(2) to the gain-two block preserve the actual numeric evaluator. Since compact(2) is a stable prefix of compact(2^m) for every m>0, v≤z.

Lean: `QiEvaluatorFrozenSuffix.amplify`, `QiEvaluatorMarkedProjection.computes_project`, `BOQiGrowth.max_iter_compact_le_F`, `BOQiGrowth.max_iter_gain_two_le_F`. The printed declarations depend only on the standard axioms. See `BOStageMatchedRanks.pointwise_child_rank_eq` and `BOGainMultiplication.bo_rank_iff_same_as_gain_limit` for the independent ordinal equalities.


## Earlier BO stage as the iterand

Write ρ_n(x)=f(Floor.bare(n),x), with positive inputs, and put k=2^m. The stronger checked bound is

    b ≥ ρ_(k−1)^[k−1](z),      F(m+7) ≥ 2^(ρ_(k−1)^[k−1](z)).

The prefix just before the last row of bare(n+1) ends in a genuine successor over bare(n). Thus ρ_(n+1)(x) ≥ ρ_n^[2^x](x). Every ρ_n majorizes the base operation g, so in the frozen-base amplification one can count the first application as g and keep k−1 applications of ρ_(k−1) at every terminal input x≥m. This uses the literal successor clause and the stable-prefix theorem, not an identification of a numerical hierarchy by ordinal labels.

For m≥2, k−1≥3, so ρ_(k−1) pointwise majorizes the gain-two block evaluator itself, not just g. Consequently b and F(m+7) have the corresponding lower bounds using k−1 iterations of the gain-two evaluator on z. Checked in `BOQiGrowthHierarchy` with standard axioms only. This still says nothing about a reverse inequality or unrestricted raw rank.

## A one-input envelope and the sharper F index

The five-row Floor.F has the same ordinal rank as p_BO, by the existing Floor.floor_bo theorem. Their numeric values are strictly interleaved:

    f(Floor.F,m) < f(p_BO,m) < f(Floor.F,m+1)       (m>0).

The same-input evaluations reduce to bare(2^m) and bare(2^m+1); the genuine successor prefix of the latter already strictly amplifies the former. With one more input, the floor instead takes bare(2^(m+1)). It contains bare(2^m+1), and the strictly larger input gives strict numeric domination by prefix/input monotonicity. The five-row floor at input m+1 therefore gives the sharpened bound F(m+6) > 2^b and the same strict earlier-stage and gain-two iteration bounds at that smaller index. Checked in `BOQiFloorEnvelope`. This sandwich is for Floor.F, not for the compact gain limit; a reverse comparison with the latter remains open.