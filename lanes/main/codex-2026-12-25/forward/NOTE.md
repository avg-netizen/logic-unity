# WITNESSES F, 25 December 2026

**The original forward law is false under total F.** In `LogicUnity.CrossRepo.RealizeCompletion.Raised`, [CodexForwardCounter.lean](../../../../lean/LogicUnity/CrossRepo/CodexForwardCounter.lean) proves `not_universal (H : Leveled) : ¬ DyadicTests.Universal H`. Here `Leveled` is the established assumption about the finite tables. The negated law concerns the original deterministic choice and actual minimal charts, as in section 2 of [OPEN-TARGETS](../../OPEN-TARGETS.md).

* `counterexample` gives a raised tape `whole q 16 n [15]`, a genuine `Step` at `DyadicRows.index q 16`, its input in `RoadmapFront.front`, and its `forward` outside the target front.
* `failures` gives two consecutive failing heights for each power-of-two width d ≥ 16 and **every sufficiently large power-of-two base q**. The single request d−1 suffices.
* [`streak`](../../../../lean/LogicUnity/CrossRepo/CodexForwardStreak.lean) strengthens this to **2(k+1) consecutive failing heights** for every d ≥ 2^(k+4) as above. Each of the last four requests d−4 through d−1 suffices on its own. At every earlier height in range the solver passes all layouts.
* `Range.strict_failure` gives a least input and an admitted solver output. The target has a least chart that projects to this same input and is strictly smaller than the solver output. The failure concerns the solver's choice.
* The first bad height is specified by a minimum, without a practical numerical bound. Whether d = 16, n = 64 fails remains open.

## A repair on the raised family

[`Range.greatest_fit` and `Range.greatest_least`](../../../../lean/LogicUnity/CrossRepo/CodexForwardGreatest.lean) show that choosing the greatest matching numeral gives a least target chart for every allowed nonempty request list at **every** raised height. During the runs above, whenever a list contains one of the final four requests, this is the only numeral giving a minimal chart (`FirstLive.unique_good`). For d ≥ 16, `Range.ambiguous_iff` says there are at least two matching numerals exactly when a failure has occurred at or before the current height. The first height with multiple matches is therefore the first failure. This repair covers the raised family. The solver itself is unchanged.

## Why the solver picks a bad word

Use `Range q d n`. The width d and base q are powers of two, 2d ≤ n and n+1 < q. Write A = 2^q, B = 2^(q+d), R = 2^(q+2d), Z = 2^(q+n), v = 2^B − 2^A. A matching numeral x satisfies the five pins A, 2A, B, 2B, Z. The original solver takes the smallest such x.

1. **Offsets.** Say n is affordable if some finite word h has 2B < crit(h) < R and h(R) ≤ Z at level Z+1. Every matching x has seed residue v through 2B. If its residue differs from v modulo 2^R, the positive offset x−v gives just such a word. If h(R) were clipped, the row of h would have consecutive entries through column v and x could not meet its last pin. This is `Frame.offset_dvd` in [Live](../../../../lean/LogicUnity/CrossRepo/CodexForwardLive.lean). Conversely an affordable word can be adjusted to hit Z exactly and applied to the bottom solution. The new word fits all pins and its answer at i is h(2^(q+d+i)).
2. **First height.** `Affordable.cost` gives n ≥ 4d. `eventually_affordable` uses `triple_above` under total F at the fixed pair 2^(2d−8), 2^(2d). Take a sufficiently high dyadic third point 2^m, then scale by q for any sufficiently large dyadic q. This supplies a live word with critical point R/256 above 2B. Hence a first affordable n exists within the raised range.
3. **Price reduction.** Write R = 2^(a+8). Suppose h fixes R/16, has critical point below R, and h(R) is live. A return chain gives a triple R/16 → y → t with R ≤ y < t ≤ h(R). Pull it back using R/64 → R/16 → R. The resulting word u has critical point R/64, takes R/64 to y and sends R at most to t. Growth forces u(R/16) ≥ 4R. Transport R/256 → R/16 → R along u. The new word g has critical point R/256 and takes u(R/16) to u(R), so 4g(R) ≤ u(R) ≤ h(R) by growth. This is [`cut_quarter_strong`](../../../../lean/LogicUnity/CrossRepo/CodexForwardQuarter.lean), using the two scaled triples and no totality. At widths d ≥ 16, g still fixes 2B. Thus an h of this kind at n or n+1 would contradict the choice of n.
4. **Numerical order.** At the first affordable height, any matching word giving the right answer at d−1 must have full residue v modulo 2^R, by steps 1 and 3. [`column_unique`](../../../../lean/LogicUnity/CrossRepo/CodexForwardUnique.lean) then forces the numeral to be exactly 2^Z − 2^R + v. At every intermediate level it must take the upper lift, since the lower lift already attains the previous height. The known last-interval theorem makes this the **largest** matching numeral. Step 1 gives a matching word from an affordable offset. Its answer at d−1 must be too large by step 3. The solver picks a numeral at most that early, so cannot return the right answer.

For the longer runs, g in step 3 takes its own critical point at least to 4R. Transport the next aligned triple R/2^16 → R/2^8 → R along g. The new critical point is R/2^16, its image is still at least 4R, and the cost at R drops by another factor of four. Double the exponent gap again at each step, ending at a gap of 2^(k+3). [`nested_quarter`](../../../../lean/LogicUnity/CrossRepo/CodexForwardNested.lean) formalizes this descent. The resulting critical point stays above 2B for d ≥ 2^(k+4). In the resulting run `FirstLive.last_only` says any matching numeral passing **any one** of the last four requests has to be the last numeral.

## Positive cases in the raised family

In `LogicUnity.CrossRepo.RealizeCompletion.Raised`, with the existing `Range q d n`, the following bounds hold for every allowed nonempty list of requests.

| Result | Range covered |
| --- | --- |
| `four_every` | d = 4 and n < 2^2059, for all q |
| `eight_every` | d = 8 and n < 8 + 2^2059, for all q |
| `Range.pass_first_eight` | d ≥ 8, n < d + 2^2059 and largest request index < 8 |
| `Range.every_seventh_from_last` | For d ≥ 8 and n < 2d − 8 + 2^2059, passing every layout is equivalent to `Check q d n (d-7)` |

The first three statements hold for every matching word. The estimate `eight_cross` retains the initial gap in Gemini's scaled column bound, from the mixed-minima chain count. `eight_return` lets us apply it at the second pin. This resolves d = 8, n = 65 and d = 4, n = 33 even for large q. The bare width-eight triple remains undecided.

## Other checked results

* Put M = 2^(q+d+d/2). At d ≥ 4 and n = 4d, failure on some layout is equivalent both to `Triple M R Z` and to the raw table equality `value (2^(Z+1)) (2^R - 2^M) (2^R) = 2^Z` by `Range.four_iff_shifted` and `Range.four_iff_cell`. At d ≥ 8 the triple test extends through n ≤ 8d by `Range.window_iff`. At d ≥ 4 and n < 2d−8 + 2^2059, failure is equivalent to the existence of any non-tight candidate by `Range.capped_iff`. These arguments use Dot's crossing and numeral bounds and Gemini's seed residue and scaled triples.
* For arbitrary suitable rows, `RealizeCompletion.Step.forward_below_double` proves preservation when the roof at address k+2 is below X + 2^(k+m+1), where X is the initial entry and m the gap's address span. At equality, `double_failure` and `double_block` constrain the prefix, parity and possible requests. `forward_return` covers a further class with a return chain between the two gap values.
* `RealizeCompletion.Middle.output_seed` and `reply_seed` extend each admitted middle output to a gain-seed chart. `seed_least_input`, `seed_least_output` and `seed_front` reduce preservation there to a singleton solver equality given a least gain-seed chart ys. The solver must return [ys[5]]. This lane does not prove existence of that least chart or the equality.

## Checks

The Lean sources are in `lean/LogicUnity/CrossRepo/CodexForward*.lean`. [Check.lean](Check.lean) imports the lane, expands the universal quantifiers and checks the main theorems. [Check.log](Check.log) reports only `propext`, `Classical.choice` and `Quot.sound`. The combined source replay gave identical output. No table search was used.

From the project’s `lean/` directory, with the modules built, run the following in the Lake environment. The second command checks all the lane sources together without reading this lane's compiled objects.

```sh
audit=../lanes/main/codex-2026-12-25/forward
lake env lean -j2 "$audit/Check.lean"
python3 "$audit/concat.py" | lake env lean -j2 --stdin
```
