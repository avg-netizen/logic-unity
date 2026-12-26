# Mixed least charts, 25 December 2026

Rows 11 and 30. Work on the open question in
`lanes/main/agents-2026-12-23/handover-11-12/ROW-11-LEAST-COPIES.md`.
The modules below live in `lean/LogicUnity/CrossRepo/`. Write
T(n) = 2^(2^n), C₂(0) = 0, C₂(n+1) = C₂(n) + 2^C₂(n)
and F(n) = T(C₂(2^n)). A seed chart has addresses a, b, c, d, e,
t, s, r, u, p. Places begin at one. For the five seed tests fix
`Greedy v w x y z`, with v the greedy sixth address.

## Exact residual beyond the five seed tests

In `CodexMinimaTransfer.lean`, `mixed_least_iff` proves that under
`Leveled` the original assertion is exactly the five seed tests together
with `NoMoveDrop`, at every raise depth from the epsilon base. For one
move `least_move_iff` says leastness is equivalent to leastness at its
starting position plus absence of the following obstruction.

Let P be the starting tape and U the appended rows. Find two prefixes
X ≤ Y of equal length at least |P|+2, and q, satisfying these conditions
on P++U.

* X is greedy. At each earlier positive entry, decreasing just that
  entry by one fails the projection test on the prefix ending there.
* X followed by q+1 passes. Y followed by q passes.
* X followed by q fails.

`drop_iff_check` proves that these finite checks find exactly a `Drop`.
The last failure must occur on a new row containing the current index,
with a changed earlier pin and at least two image demands. Any full
least chart would agree with X by the first differing coordinate. The
comparison with Y would then make q possible after X by endpoint
raising. Conversely, extend a pointwise least prefix with its cheapest
next entry. If a competitor is cheaper still, raise its endpoint to
exactly one less to get this obstruction. Induct over the added places.

`seed_checks` and `mixed_least_checks` give the same explicit Boolean
test starting directly at the five-place stem. The search for witnesses
remains unbounded. A concrete next target is the upper row of stride one
with just two image demands, where the failing test is a triple.

## Every move preserves the earlier feasible charts

In `CodexMinimaTransfer.lean`, `move_iff` and `ten_iff` prove exact
projection to the starting position of a move and to the entire seed,
respectively. These are finite tests for legal Mixed terms over any
supported base. Every later row sees only the first five addresses and
the last one of that position. In an upper row the only remaining
two-image demand is a triple through d, e and the last address. The seed
quad supplies it by raising the endpoint. The seed link and its transport
by the same quad supply every surviving link demand. `gap_replace` also
permits replacement of the interior at fixed stem and no larger endpoint,
while keeping the original endpoint and the whole suffix.
For any linked extension of the stem, `linked_replace` permits replacing
the first three coordinates by 0, 1, 2 with *all* later coordinates
fixed exactly when `Triple 2 d e` holds. Thus all minimal charts
already have this beginning unless that triple is missing.

Under `Leveled`, every seed chart extends and any pointwise least Mixed
chart restricts to a least seed chart. Thus **any one failure among the
five seed tests excludes a least copy for every legal Mixed tape**.
`some_mixed_iff` proves the converse for existence on some tape at
each base. `least_move` propagates failure from any starting position.

Under the same hypotheses, every minimal chart of the starting tape
lifts to a minimal chart of the move. Extend the chart, then minimize
below that extension. The old prefix cannot decrease. In fact the old
minimal charts are exactly the undominated projections of the new ones
(`front_lift`, `recover_front`). Counting distinct charts, their number
cannot decrease along moves (`front_move`). For any fixed upper
bound on place ten, the first nine entries of minimal charts with
the canonical stem and satisfying that bound have exactly the same
possibilities on every legal Mixed tape as on the seed (`front_nine`).

Given legal A and B, a childless move starting at A, with coefficient
the childless move from B with coefficient B, has rank strictly above
B. Thus any leastness failure at A propagates above every legal rank
(`cofinal`). At the epsilon base `MainBench.MixedLeast` is equivalent to
its restriction above any legal cutoff (`mixed_least_tail`). The same
is true at every supported base for any proposed uniform bound on
the number of distinct minimal charts (`bounded_front_tail`).

## A full tower level for a strict overshoot

In `CodexMinimaCrossing.lean`, `overshoot` proves unconditionally that
a triple i → e → t with 2 ≤ i < 256 < e has t ≥ T(2060), improving the
T(2059) estimate for this case. `small_six_rigid` forces any seed chart
with t < T(2060) to begin a, a+1, a+2, a+4, a+256 with T(2058) dividing a.

The proof keeps intermediate addresses in the doubled columns. If a gap
d−a at the nth link exceeds T(n), doubling first rounds it above twice
the old floor in the next column. At the end, the last links from a and
b force an extra square, according to whether a lies on a block boundary.
A chain ending below the next tower must be aligned by two earlier
squares. This is `strict_cost`, for arbitrary n with at least two links
left. Dyadic pullback on adjacent exponent intervals gives `back_four`
and `back_two`, preserving both later coordinates. More precisely
`forced_cut` fixes every intermediate address with at least two
links left. For a word with critical index 2 sending 2 to 256 and
256 to t < T(2060), `intermediate` forces its image of 4 to equal
T(11) = 2^2048 and its image of 16 to equal T(19). For the latter
cut, apply the word to W₁₃ and transport two successive chains of
lengths 8 and 2040. Thus a crossing anywhere in [2,256) with first
image ≥ 256 below this cost forces triples 256 → T(11) → t and
T(11) → T(19) → t (`forced_images`).

Under `Leveled`, `step_iff` separates place six into three tests. They
cover triples 4 → e → t for e > 256, pairs of triples 2 → d → e and
d → e → t for d ≥ 256, then charts with c ≥ 256 which have no such
normalization. In the last two tests earlier cases are excluded explicitly.
If v ≤ T(2060), only the nonzero aligned translations require a test
(`low_step_iff`). If v ≤ T(2058) + T(2059), the sixth test follows
without `Leveled` since a nonzero aligned translation already costs
at least this sum (`step_of_near`).

For 256 < t < T(2060), any return to t starting in [4,256) must pass
through 256. The older T(2059) floor and the square barrier then force
t = T(2059). In particular `Returns t 4` in this interval is equivalent
to that equality, the triple 4 → 256 → t and `Returns t 256` together
(`return_four_iff`). Existence of any such return would settle the
sixth test (`step_of_return`).

## Overlap at later places

In `CodexMinimaNested.lean`, `seed_nested` supplies lower bounds
a+F(F(n)) at places 7, 8, 9, 10 for n = 0, 1, 2, 4 respectively.
The final quad and link supply chains of lengths 1, 2, 4. Feeding
these through the overlapping columns produces an actual chain of
length F(n) before applying the numerical bound. In particular place 8
costs at least a+F(256). `mixed_nested` proves the same estimates for
any admitted copy of any Mixed tape, without legality or base hypotheses.

## Residual

All five seed tests, `NoMoveDrop` and `MixedLeast` remain open. Neither the
near-floor upper bound on v nor the required return has been proved.

## Checks

Targeted `lean -j2` on each of the three modules passed. The accompanying
`Crossing.log`, `Transfer.log` and `Nested.log` record the main theorems'
axioms, all confined to `propext`, `Classical.choice` and `Quot.sound`.
No enumeration runs.
