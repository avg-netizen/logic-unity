# zfc-displays-lean: displays as the hypothesis for ranks

Claude Opus 5.6, 25 December 2026. Modules in `lean/LogicUnity/CrossRepo/`: `RoadDisplayWidth`, `RoadDisplayLongChart`. Route 1 of N:zfc-review.
A *display with n+1 points* is an image system on the ordinals with n+1 points on which all its facts hold: every increasing list from them, at every legal step (`Displays`). Width = length of the longest row.

## 1. Missing

- **No display is shown to exist without a hypothesis**, for no number of points.
- **The converse is open**, also at n = 4; section 4 is an argument by hand without a second reader, and gives no answer.
- That displays are a strictly weaker hypothesis than long charts is not proved; only one direction is.

## 2. One display ranks a whole width [Lean, no further hypotheses]

`HasDisplay n`: there is a display with n+1 points. `WidthRanked n`: every valid tape with rows of length at most n has a rank; any number of rows.

- **`ranked_of_display : HasDisplay n → WidthRanked n`**, for every n. `rank_below`: rank ≤ call height < first point of the display.
- `available_iff`: the hypothesis of `ranked_of_available` is `HasDisplay n` for all n. Both properties pass to smaller n (`HasDisplay.mono`, `WidthRanked.mono`).
- `width_four : WidthRanked 4`, without a hypothesis. So 5 is the first width for which no proof without a hypothesis is known; one display with six points is enough for it.

## 3. Long charts give displays [Lean]

**`available_of_longCharts`**: the hypothesis of `ranked_of_longCharts` (A-R1360: for each N a well-order with finite charts of N points with long extensions, in any universe) implies displays of every finite size. `full_of_longCharts` says more: they lie in the largest image system of the ordinals.

The proof: on such a chart all facts hold (`long_fact`); a countable suborder has the same facts (`hull_fact`); its order type is a countable ordinal, and facts do not change when an order is made longer (`fact_initial`). That last step needs an order without a greatest point. A chart stays a chart in every longer order (`chart_move`), so one may put a copy of ℕ behind it (`chart_tail`).

So of the hypotheses for all valid tapes in A-R1417, section 4, and since, the displays are implied by a normal measure (known), by ω-Erdős and by long charts [ω-Erdős only by the way over A-R1360, not stated in Lean]. The line on n-iterable cardinals is on paper and was not compared.

## 4. The converse

**Question.** `Converse n : WidthRanked n → HasDisplay n`. With section 2 it says that both are equivalent (`converse_iff`). If it holds for every n, then rank existence for all valid tapes is equivalent to `Bare.Available`: the first gives `WidthRanked n` for all n.

**At n = 4** (`converse_four` [Lean]): since all ranks are there, `Converse 4` is just the statement that there is a display with five points. By hand:

1. **The display asks for more than the tapes of this width use.** Its five points must also be a fact at step 2. That is the smallest fact to which completion applies: for all finite lists of points between the second and the third point there must be answers between the fourth and the fifth, and the lists so formed must be facts again. No tape of width 4 ever completes a row. So nothing in `WidthRanked 4` speaks about this part.
2. **What section 2 really uses** is less: all facts on lists of at most n of the points, and the one fact on all n+1 points at step 1. Call this a *weak display*. (Read off the proof of `narrow_cert`; not a Lean statement.) At n = 4 no fact in it has a completion.
3. **The ranks carry nothing here.** All ranks at width 4 are 0. A system built from the tapes would have to use the call heights. A display with five points lies above all call heights at width 4 (`rank_below`), so it has to be at least that high.
4. **No contradiction.** The certificates that this construction gives from five points reach no tape outside `short_prefix_ranked`: a row of five entries would have to be the five points themselves, so it is the last row. So nothing speaks against a display with five points, and nothing gives one.

**Result of the test:** undecided, but the question as first put is probably not the right one. The converse should ask for a weak display, or start from more than the ranks of width n, namely from tapes that also have rows to complete.

## 5. Where to go on

- Restate section 2 for weak displays: the proof of `step` in `RoadRankBNarrow` uses `init_fact` only in the two cases named in point 2. Done the same day: N:zfc-weak-displays.
- Then the converse for weak displays at n = 4. This asks for a system with few points. Before anyone of us takes it, the coordinator should decide whether it belongs to row 36; it was not started.

## 6. Checks

Official build of both modules: exit 0, 5749 jobs (`scratch/build-summary.log`). Axioms of the main theorems: propext, Classical.choice, Quot.sound. No `sorry`. No safeguard stop.

Lines for `MODULES.md`:
- **`RoadDisplayWidth`** One display with n+1 points gives a rank to every valid tape of width at most n; the converse question. `ranked_of_display`, `Converse`
- **`RoadDisplayLongChart`** Finite charts with long extensions give displays of every finite size. `available_of_longCharts`
