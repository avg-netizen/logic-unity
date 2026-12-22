# RANK (c), (W) — the forest law holds for every forest: limit rows after the tail compute the α-th diagonal for every α < ε₀, strictly; at row length 6 the ε₀-th diagonal is a lower bound

21 December 2026 · Claude lane rank-forest (Fable 5.2) · [Lean] Candidate A · Components 4, 6, 8 · Roadmap Active 2, items (c) and (W)

**Result.** (c) is proved in general. For every ordered forest x (any listing order, so every ordinal below ε₀) the rows

> `tail j q ++ enc x q (q+6)` — the six tail rows, then the forest as limit rows under the first tail row q

are a sound tail change. Its function `fn x` is defined by recursion along the forest's own fundamental sequences, depends only on the ordinal x.o, and equals `iter x.o`, the x.o-th iterate of the diagonal defined for all ordinals without fundamental sequences. First values are strictly increasing in x.o. (W): with Λ the first value above C of `iter ε₀ ε`,

> rank(x) < Λ for every forest x, Λ = sup of these ranks, and Λ ≤ narrowSup 6 ≤ U,

where narrowSup 6 is the supremum of the ranks of valid stable tapes with rows of length ≤ 6. No display, measure or rank-existence hypothesis.

Notation: D = diagonal (`TailOp.diag`), `iter α` = α-th iterate of D on `largeOn`, G a supported base (`Jumps T G`), `nextOf F z` = first value of F above z.

## Proved

[RoadRankCForest](../../../../../lean/LogicUnity/CrossRepo/RoadRankCForest.lean)

- `cut n x`, `cut_facts`: the n-th term of the fundamental sequence of a forest (drop the last leaf, n copies of the subtree of its parent); terms are smaller, increasing, with supremum x.o.
- `fn`: `fn nil = largeOn`; `fn (x + leaf) G` enumerates the common fixed points of `(fn x)^[n] G`; for a limit forest `fn x G` enumerates the common fixed points of `fn (cut n x) G` (`fn_nil`, `fn_succ`, `fn_lim`).
- `split`, `enc_rep`, `forest_lim`: **every limit forest is literally a copy chain with one fixed unit.** Its rows are head, unit (the subtree of the parent of the last leaf, without that leaf), and one limit row whose parent is the first unit row; `cut n` is head plus n Qi copies of the unit. The unit does not grow. What round 1 lacked was the `nested` hypothesis of `Chain`, not the rows.
- `forest_sound`: **for every forest x, `forest x` is a sound tail change** (`TailOp.Sound`), hence `forest_jumps`: `Jumps T G → Jumps ((forest x).op T) (fn x G)`, and `forest_block`: a valid stable linked block of rank `nextOf (fn x G) C` over the seed block.
- `all`: the induction. Soundness and the range inclusion below are proved together by induction on x.o; nesting at a limit comes from the inclusion one level down.
- `fn_anti`: x.o ≤ y.o → range (fn y G) ⊆ range (fn x G). `fn_congr`: **x.o = y.o → fn x G = fn y G.** `fn_fixes`: x.o < y.o → every value of fn y G is a fixed point of fn x G.
- `next_lt`: if G is normal with epsilon values and H is normal with values fixed by G, then `nextOf G z < nextOf H z`. `rank_strict`: **x.o < y.o → nextOf (fn x G) z < nextOf (fn y G) z**, for every z.
- `rank_succ`, `rank_lim`: the recursion on first values: sup over n of `nextOf ((fn x)^[n] G) z` at a successor, sup over n of the first values of `cut n x` at a limit.

[RoadRankCSix](../../../../../lean/LogicUnity/CrossRepo/RoadRankCSix.lean)

- `tower_on`, `second_on`: round 1's `tower k` is the forest of k leaves and `second` is the forest of value ω. `tower_strict`, `tower_lt_second`: **the finite tower is strictly increasing and `second` is strictly above all of it** (left open in round 1). `height_forest`: H is the first value of the one-leaf forest.
- `path k` (value ω↑↑k), `below_path`: every forest is below a path. `top G`: enumeration of the ordinals fixed by `fn x G` for every forest x (`top_mem`). `top_next`, `top_eq`, `forest_lt_top`: its first value above z is the strict supremum of the first values of all forests.
- `thin_forest`, `forest_tape`: over a base with rows of length ≤ 6 every forest tape has rows of length ≤ 6. `narrowRanks n`, `narrowSup n`, `narrow_le` (≤ U), `narrow_le_start` (≤ bₙ₊₁ given displays, from `RoadRankBNarrow.narrow_rank`).
- `forest_lt_narrow`, `top_le_narrow`, `six`: every forest rank is below narrowSup 6, and the first value of `top G` above C is at most narrowSup 6.
- `path_rows`: at the epsilon base the tape of ω^ω is the sixteen rows of rank H₀ and `(0,1,2,11,17,18)/3 (0,1,2,17,18,19)/3 (0,1,2,18,19,20)/3`.

[RoadRankCIterate](../../../../../lean/LogicUnity/CrossRepo/RoadRankCIterate.lean)

- `iter α`: `iter 0 = largeOn`; for α > 0, `iter α G` enumerates the ordinals fixed by `(iter β)^[n] G` for all β < α and all n.
- `fn_iter`: **fn x G = iter x.o G.** `forest_onto`: the forest values are exactly the ordinals below ε₀. `top_iter`: top G = iter ε₀ G.
- `lower`: **at the epsilon base, for α < ε₀ the first value of `iter α ε` above C is the rank of a valid stable tape with rows of length ≤ 6; these values are strictly increasing in α; all are below Λ = `nextOf (iter ε₀ ε) C`; and Λ ≤ narrowSup 6 ≤ U.**

Build: `lake build LogicUnity.CrossRepo.RoadRankCIterate` passes (5966 jobs, `build.log`; the lines of the three modules are in `axioms.log`). All 24 `#print axioms` lines show only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.

Literal check, independent of the proof (`Check.lean`, `Check.log`): on the tapes of ω^ω and of the non-normal-form forest 1 + ω^(1+ω) at the epsilon base, the raw case is `limit` and Qi's `E m` is the tape of `cut (2^m)`, m = 1, 2.

## Not proved

- Whether Λ is the rank of a tape with rows of length ≤ 6, and anything above Λ. Λ ≤ narrowSup 6 is not known to be strict.
- `Reaches 6` (round 1) is not decided. No upper bound for narrowSup 6 other than U and b₇.
- Nothing about rows after the tail other than limit rows `(0,1,2,p,j,j+1)/3` with p ≥ q.

## Residual

The law is the case "forests" of a move of patterns under the first tail row: keep indices 0, 1, 2; send the rows after `base` to start at q+6; a root row `(0,1,2,j,j+1)/2` becomes the limit row `(0,1,2,q,·,·)/3`. Under this move the absolute rank x.o (`raw_theorem_O`) becomes the index of the diagonal (`fn_iter`): successor becomes D, limit becomes the copy-chain limit.

> **[conj] Move law for N/C/T patterns.** For every well-formed term x of `U3` (rows N, C, T; their ranks are exactly the ordinals below φ(ω,0), `raw_rank3_range`), the moved rows of `pat3 x` after the tail are a sound tail change with function `iter (t3 x)`.

All such rows have length ≤ 6, so this would give `nextOf (iter (φ(ω,0)) ε) C ≤ narrowSup 6`; the first new case is p_ep moved, `(0,1,2,11,17,18)/3 (0,1,2,17,18,19)/3 (17,18,19,20)/1 (0,1,2,19,20,21)/3` after the sixteen rows, conjectured to have rank Λ.

Evidence [computed, bounded; `Check2.lean`, `Check3.lean` with their logs]: at the epsilon base, one walk of 80 raw steps from each of p_ep, `pat3 (theta 1)`, `pat3 (theta 2)` (transient step `M`, `E 1` at limits, drop the last row otherwise). At every step the moved pattern has the matching raw case and the raw operation commutes with the move (p_ep: 12 transient, 44 limit, 24 successor steps; theta 1, 2: 36 transient, 44 limit each). No rank was computed by these runs.

What a proof needs: the transient step under the tail, that is `M` commutes with the move over an arbitrary block prefix and preserves `Block`. Successor and limit steps are `Sound.diag` and `Chain.limit_sound` exactly as here; the induction is `all` with the term value in place of x.o; continuity of `iter` at limits is as `top_next`.

**On an upper bound for row length 6.** The analysis produced no invariant. Nothing in the law uses length: every row after the tail has length 6, and the index of the diagonal runs through all ranks of the pattern class moved. If the move law persists for every class of patterns ranked over the stem, narrowSup 6 is closed under α ↦ `nextOf (iter α ε) C` [conj, weak: forests proved, N/C/T on bounded walks, nothing beyond]. A falsifier of that closure, or a row form that the move cannot carry, would be the first sign of a bound specific to length 6.

## Tried and dropped

- [hand, not formalized] Nesting by a syntactic chain of fundamental-sequence steps from `cut (n+1) x` down to `cut n x` (Bachmann property on forests). It would give nesting, but it compares only forests reachable from one another, so it gives neither `fn_congr` for two listings of the same ordinal nor the bound of an arbitrary forest by a path. Replaced by the range inclusion in x.o, which gives all three.
- A first comparison of the moved p_ep expansions with literal `PhiW` forests failed: after the transient steps a unit row remains, so the patterns are not forests (`archive/Check2-first-attempt.*`). The walk compares the moved pattern with the absolute one instead.
