# Draft: realized keys, the period law, and the parent lemma

2026-12-15 · Claude subagent (Lean), Component 4 / Candidate A, follow-up to A-R1070/A-R1074.
Lean (new files only): `lean/LogicUnity/CrossRepo/AppMovingRealBlock.lean`,
`AppMovingRealBlockParent.lean`, `AppMovingRealBlockJump.lean`, `AppMovingRealBlockBigVal.lean`.
I checked each file with `lake env lean` under `timeout`, then ran `lake build` on the four modules
(9,241 jobs, success). Every printed declaration uses only `propext`, `Classical.choice` and
`Quot.sound`. There is no `sorry`, no `decide` and no `native_decide`. No existing file was edited.

## Outcome in one paragraph

`RealizedBlock` is **neither proved nor refuted**, and rank existence under total F is **not
reached**. The lane produced three things.

* **Period law for realized keys** (PROVED). The cap top of a realized state is the image, under
  the cap word, of a chart pin `g ≥ pivot`. So the cap row `2^k − d` first hits the top at column
  `2^g`, and `2^pivot ≤ 2^g ≤ d`.
* **Parent lemma** (PROVED). It is a general law about direct limits of finite orders. Any descent
  gives a descent of *jump points*. Consequently `SameCapBlock ⟺ JumpBlock ⟺ BigBlock`, where
  `BigKey` means row period `≥ 2^pivot`. That class contains every realized key. So the period
  filter is no weaker than the full block, just as the valuation filter was not (A-R1074).
* **The big-valuation block** (PROVED). `BigValBlock` is the block on keys that are both big and
  valuation-admissible. It sits between `SameCapBlock` and `RealizedBlock`, and it contains
  `HighKey`. Unlike `RealizedBlock`, it absorbs the transported-cap half. So total F plus
  `BigValBlock` alone gives raw rank existence. Whether it is strictly weaker than
  `SameCapBlock` is the exact open question left. Below it, only chart data not visible in the
  key (valuation, period) could make `RealizedBlock` weaker.

## 1. Period law  [PROVED, `AppMovingRealBlock.lean`]

* `carry_entry`: for a valid pattern with last row `(xs, ℓ)`, the entry `xs[len−1−ℓ]` is `≥ 2`
  and `xs[len−1−ℓ+ℓ] = P.length + 1`. The index is `≥ 1` by `step_fits`. Index 1 occurs only for
  three-entry rows `(a, i, i+1)/1`, where the entry is `i = P.length ≥ 2`.
* `realized_carry`: there is `g ≥ pivot` with `act(cap word, g) = cap top`. The proof uses
  `RowActs`, then `R.chart.top` and `R.aligned`. Pin 2 is the pivot (`realized_pin_two`).
* `realized_period`: `FirstHit (2^k) (eval_k w) (2^g)`, via `period_at_image` and
  `canonical_read_action`.
* `period_le_depth`: a row grows by at least one per column before it hits
  (`grows_before_hit`), so `period ≤ 2^k − row = d`.
* `realized_depth_ge`: `2^pivot ≤ d`. `realKey_not_fixed`: no realized key lies in `Fixed`. This
  strengthens `realized_escape`: every realized key escapes, not only one family.
* `BigKey H r x := Admissible ∧ ∃ g ≥ pivot, FirstHit (2^k) (2^k − d) (2^g)`.
  `realKey_bigKey` and `realKey_big_val : RealKey ⊆ BigKey ∩ ValKey`.

## 2. Parent lemma  [PROVED, `AppMovingRealBlockParent.lean`, abstract]

The setting is stages `n` with values `[0, N n)` and bonding maps `f n`. Each `f n` is strictly
increasing there, lands in `[0, N(n+1))` and fixes 0. `It` is iterated transport, and `Lt`/`Le`
are the limit order. A jump point `(s, p)` satisfies `f s (p−1) + 1 < f s p`.

* `stages_unbounded`, `fresh`: a fixed stage is finite. So beyond any index, some element of a
  descent has no representative at a given stage (transport to the common stage gives a
  descending sequence of naturals).
* `parent`: suppose `x i < x j` and `x i` has no representative at the stage of `x j`. Let
  `s + 1` be its birth stage, and let `p` be the least value at stage `s` whose transport
  exceeds `x i`. Then `(s, p)` is a jump point and `x i < (s, p) ≤ x j`. (`x i`'s representative
  lies strictly between `f s (p−1)` and `f s p`.)
* `jump_descent`: thin the descent so that each element is fresh relative to the previous one.
  Then the parents descend: `y(k+1) ≤ x(m(k+1)) < y k`. Any choice `q_k ∈ (x(m(k+1)), y_k]` would
  also descend, which is the flexibility a realized refinement would need (§4).

Only strict monotonicity is used. The lemma says that the jump points, the places where the
direct limit acquires new elements, carry all of the ill-foundedness.

## 3. Instantiation  [PROVED, `AppMovingRealBlockJump.lean`, `AppMovingRealBlockBigVal.lean`]

* `depthMap_zero`. `orb_sys`: `depthMap` along one top orbit forms such a system.
  `orb_It`: its `It` is `depthIter`.
* `jump_of_descent`: an admissible `NumLess` descent has constant top orbit, so it yields a
  `NumLess` descent of `JumpKey`s on the same rail (`rail_topIter`, `topIter_mono`).
* `sameCapBlock_iff_jumpBlock`.
* `jumpKey_bigKey`: if the period were `< 2^pivot`, then either `k < pivot` (`below_pivot_fix`)
  or `observer_adjacent_of_small_period` applies. In both cases the map steps by exactly one, so
  there is no jump. This gives `sameCapBlock_iff_bigBlock`.
* `realizedBlock_of_bigValBlock`. `period_ge_of_dvd`: `2^t ∣ row ⇒ period ≥ 2^t`, by dyadic
  projection. From it, `dyadic_bigValKey` (dyadic copies of realized caps are big valuation keys)
  and `highKey_bigValKey`.
* `capLT_realized_of_bigValBlock` and `general_rank_of_F_and_bigValBlock`: total F +
  `BigValBlock` ⇒ `∀ P, Valid P → Ranked P`.
* Note: `RealizedBlock` *alone* is not shown to suffice. `general_rank_of_realized` also needs
  the realized transported-cap half, and dyadic copies are not known to be realized.

Classes (⊆) and blocks (⇒):
`HighKey ⊆ BigValKey ⊆ BigKey`, `RealKey ⊆ BigValKey`.
`SameCapBlock ⟺ BigBlock ⟺ JumpBlock ⇒ BigValBlock ⇒ RealizedBlock ∧ HighBlock`, and
`BigValBlock ⇒` rank existence (with total F).

## 4. The blocking lemma

Write `BigValBlock ⟺? SameCapBlock` (CONJECTURE: open either way). A sufficient condition
follows from §2. Take a jump point `p`. Take an element `ℓ` born just below `p`, with no older
element between them. Then the limit interval `(ℓ, p]` must contain a big valuation key. That
interval contains `p` and every element born directly below `p` later. So it would suffice that
every jump point is either itself valuation-admissible, or eventually has big valuation-admissible
newborns directly below it. The obstruction is a jump point whose depth has "bad" valuation
`κ₁ < ν(d) < pivot`. Big period does not exclude that: only `period ≥ 2^ν(d)` and
`period ≤ d` are forced.

For `RealizedBlock` proper, the extra information is chart data. The cap top must lie in the
image of the cap word at a pin. The pins are generated row by row from `κ₀, κ₁, pivot`. A
density statement, "every jump point is eventually realized", would make `RealizedBlock`
equivalent to `SameCapBlock` and close the realized lane as no weaker. Its failure would make
`RealizedBlock` a genuinely smaller, chart-dependent target. I did not settle either way.

## Hand remarks (PAPER, not formalized)

* The paper jump law (A-R1074 draft §3) is: jump at `d` ⟺ period `> 2^pivot`. Under it, realized
  keys with `g > pivot` are exactly the realized jump points. Realized keys with `g = pivot`
  (e.g. last row `(0,1,2,i,i+1)/2`) are non-jumps.
* Period class is transport-invariant (period `2^g ↦ 2^{t(g)}`, pivot ↦ pivot). So a jump point
  should keep jumping at every later stage, which would make the interval in §4 grow forever.
  This is not in Lean.

## What this does not do

It does not prove or refute `RealizedBlock`, `BigValBlock` or `SameCapBlock`, and it does not
reach rank existence under total F. It shows that neither numeric filter known on realized keys
(valuation, A-R1074; period, here) weakens the block on its own. It also names `BigValBlock` as
the last purely numeric candidate between them, and that candidate already suffices for rank
existence.
