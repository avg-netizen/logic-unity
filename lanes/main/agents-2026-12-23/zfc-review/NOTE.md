# zfc-review: ranks for all valid tapes without a large cardinal, state on 25 December

> *Added 25 December 2026, after this review:* D and all it reaches, and 37 of the at most 393 open five-row tapes, now have ranks by `../zfc-iblp/NOTE.md` and `../zfc-facts/NOTE.md` [Lean, but only in a private copy with the changed outside file; no second reader]. Lower bound: `../zfc-lower/NOTE.md`.

Claude Opus 5.6, 25 December 2026, from the files. No new Lean. S = (0,1,2)(0,1,2,3)(0,1,2,3,4); P = S(2,3,4,5)(2,3,4,5,6). Width = length of the longest row.

## 0. Missing, and limits of this review

- **Nothing here is a new rank or a new proof in Lean.** The full question is as open as on 17 December.
- Row 36 of `BLOCKED-OPUS56.md` (copies of diagrams, A-R1417 sections 2 and 5) was stopped while this was written. It is only cited here, like rows 3 and 31.
- The counts in section 1 come from programs (`scratch/small5.py`, on the tables of `census`, `width-five-small`, `wide-side`). "No theorem" means none found, not none possible.
- Statements marked [hand] have no second reader. Proofs of the cited theorems were not read again.
- The parts of the other lanes (`zfc-iblp`, `zfc-lower`) are not covered.

## 1. What has a rank today, with no large cardinal and no total F

All [Lean], without hypotheses:

| Tapes | Theorem |
|---|---|
| all rows but the last have length at most 4 (any number of rows, any last row); rank 0 or 1 | `short_prefix_ranked`, `rank_low` |
| at most 4 rows; ranks 0, 1, 2, 4, ω, ω^ω | `four_ranks` |
| `p_BO` and all it reaches; rank C | `bo_ranked`, `under_bo_ranked`, A-R1800 to 1819 |
| `FarA`, all tapes reached by calls from `OrdA`; the ranks are exactly the ordinals below H | `far_spec` |
| tapes with ranks H and more (with rows of length ≤ 6), so H + ε₀ ≤ U ≤ R | `RoadRankADiagonal`, `RoadRankCForest` |
| the starters S(2,3,4,5)(2,3,5,6)…; ranks at least C from the second on | `all_start_tapes_ranked` |
| the classes `Script`, `Colored`, `Packed`; clean tapes whose triples do not reuse a roof as a pin | `script_ranked`, `colored_ranked`, `packed_ranked`, `ranked_of_terminalTriples` |
| S and any list of units (valid, stable); P; its chain; five more over S(2,3,4,5); five more with five rows | `units_ranked`, `above_ranked`, `chain_ranked`, `RoadRankThreeLeft`, `RoadRankFiveRows` |
| Dot (checked): fixed ladder of headers with rank β, continued by pairs and aliases above it; rank β + α | `ladder_decorated_ranked` |
| Gemini (checked): 5 of the 23 tapes with five rows and width 6 left by `wide-side` | `GeminiRankWideSideFiveRows` |

`mstar` (rank ω), the seed (ε₀) and the Mixed tapes are in these lists or are single tapes of the same kind.

**Largest class closed under calls.** Of the classes of CROSS-ROOT with a proof of closure it is `FarA`. It does not contain the others: there are valid tapes with four rows outside `OrdA`, and P has a rank of at least C whose place is not known. The union of all lines above, with everything reached by calls, is again closed and has ranks; no single description of it is known. `OrdE` and `OrdG` are larger than `OrdA`; whether calls stay in them is open.

**Smallest tape without a theorem: five rows.** Fewest entries, then alphabetical:

    (0,1,2)(0,1,2,3)(0,1,2,3,4)(1,4,5)(2,5,6)        18 entries, width 5

It is one of 26 with 18 entries. Its run has more than 6 million rows after 264,345 calls without a limit tape (N:width-five-small); this says nothing about termination. Four rows are settled, so the number five is sharp. Of the 4032 valid tapes with five rows at most 393 are left: 145 of width 5, 234 of width 6, 14 of width 7. For width 6 and 7 the count is too high, since not every theorem was applied; for example S(2,3,4,5)(0,1,2,4,5,6)/3 is counted and has a rank (`floor_rank`).

Two kinds among them, with no tape in common:
- 73 tapes of width 5 without a row (0,1,2,x,y): if there is a rank, it is 0.
- 82 tapes of width 6 without any row of odd length ≥ 5: such tapes never complete a row; if there is a rank, it is 0 (`rank_zero_of_noSuitable`), and with n-ineffable cardinals for all n there is one (`noSuitable_ranked_zero_of_ineffable`).

So the question is open already for tapes where the rank can only be 0. **It is a question of termination, not of large ranks.**

## 2. The new methods

| Method | What it needs | Where it stops |
|---|---|---|
| Frames "pair, then rows that aim at this pair" (`unit_frame`, `tall_frame`) | a history that is sound at every nested site; rows that aim at one place; the linked copy to get from nested sites to the start (`start_of_nested`) | rows that contain the whole list of aims: D₂ = P(4,5,6,7)(4,5,6,7,8), row 31. Only over beginnings that a frame accepts; the smallest open tape above begins with S(1,4,5), and no frame of this kind has been stated for it |
| Certificates over a site (Dot: `Red`, `AnchorRich`, `dot_loose_route_frames`) | a recorded donor in the history, a rooted stack | they are steps of the induction, not ranks. For D₂ there are two, over different sites; row 14 and the whole tape are open (N:integrate-dot-2) |
| Order of the terms (`covA`, `covE`; WQO and monotone for the rank) | a reader that turns the tape into a term | useless for existence as it is: a tape that is read has a rank already. The general criterion is there: a WQO on all valid tapes such that no tape is below one it reaches by calls gives all ranks (`ranked_of_wqo_certificate`). No order that sees only the shapes of the rows can do it (`no_shape_certificate`) |
| the same, a bound [hand] | a run of calls is a bad sequence for such an order, so its maximal order type is at least every call height, so at least R ≥ H + ε₀ | trees with the gap condition and finitely many labels reach, by citation (Schütte, Simpson), only the ordinal of Π¹₁-CA₀, which is C by citation. So this form of Kruskal's theorem is too weak, already for tapes with rank above C at width 5 |
| Covering and order types of patterns (`pattern-order`, `cover-order`) | patterns of the pure relations R_N | no map from tapes with completion to such patterns is known. The canonical relation E cannot answer completion (`no_completion`, A-R1504), so a new map must not go through E |
| Names up to H | a name for each tape before its rank is known | I found no text on "two walls"; I read it as these two: programs for blocks from φ(ω+1,0) to C are missing, and H itself is the rank of a tape outside the Mixed language. As a proof of termination names stop at H at the latest, and R ≥ H + ε₀. For the smallest open tapes no named class was found that contains them |

In short: the frames are the only one of these that gave ranks to new tapes. They work tape family by tape family and have no statement that would cover a whole width.

## 3. Does anything since 17 December change A-R1417?

**Section 4, yes. Three lines to add or change:**

| Statement | Enough | Reference |
|---|---|---|
| all valid tapes ranked | **displays of every finite size**: for each k an image system on the ordinals, which may depend on k, and k+1 points on which all its facts hold | `ranked_of_available`, A-R2090, 2092 [Lean] |
| all valid tapes of width at most n, any number of rows | **one display with n+1 points** in one image system | certificate and bound on the calls: `ranked_of_display` in `RoadDisplayWidth` [Lean, added later the same day] |
| all valid tapes of width at most 4 | **nothing** | `short_prefix_ranked` [Lean] |

- The first line is the weakest hypothesis on file. A normal measure gives it [Lean, `fullFactDemand_realizable_of_normalMeasure`]. The finite charts with long extensions (A-R1360) give it too (`available_of_longCharts` in `RoadDisplayLongChart` [Lean, added later the same day, N:zfc-displays-lean]).
- It speaks only of countable things: it is equivalent to one system below a countable ordinal (`countable_iff` [Lean]). So it has the form Σ¹₂ and is absolute between L and V [hand, Shoenfield].
- I3 gives a normal measure and so all ranks (A-R1839 [Lean]). This is stronger than what was known, so no progress on this question.
- The lines on n-iterable, n-ineffable, weak Chang and weakly Mahlo cardinals stand as they are. Nothing new was found on them, nor on G35 and G38.

**Section 3, the conclusion stands, one reason is out of date.** Still no negative answer at hand. "ψ(Ω_ω) for `p_BO` if Qi's announced value is right" can go: the rank of `p_BO` is C, the height of pure R₂ [Lean, A-R1800, 1805, 1816, 1819], and C is the ordinal of Π¹₁-CA₀ by citation (Wilken). Tapes above it have ranks too, H + ε₀ ≤ R. All this is proved without extra hypotheses, so it gives no lower bound near ZFC. What follows for the strength of the statement is lane D's part.

## 4. Proposal: two routes

1. **Displays as the measure of the question.** First two short Lean modules: the line for width n, and "long charts give displays" (both done, N:zfc-displays-lean). Then the converse: do ranks for all tapes of width n give a display with n+1 points, in a system built from the tapes? If yes, rank existence and displays are the same question, for each width separately. *Test:* n = 4, where all ranks are there without hypotheses. *Early sign of failure:* no system with five points can be built from the tapes at n = 4, or it needs more than their ranks. No such system has been built so far (N:rank-b).
2. **Tapes that never complete a row** (no row of odd length ≥ 5). The class is closed under calls, every rank in it is 0, only termination is open. *Start:* rows of length 6 added to the proof of `short_prefix_ranked`; first tape (0,1,2)(0,1,2,3)(0,3,4)(0,1,2,3,4,5)/2(3,5,6). *Early sign of failure:* the first tapes run into the same replay of a whole list of aims as D₂; or the class contains copies of all tapes, so that it is no easier. Termination of all plain calls has at least the strength Γ₀ (A-R1384, 1385), so a short induction will not do for that larger class; for this one no bound was looked for.

Both lie next to row 36, whose title is broad. Not proposed for our agents: constructing displays with few points from the canonical relation T, which is the subject of that row. The coordinator decides whether route 2 counts as part of it. The two Lean modules of route 1 do not touch it.

**Where to go on:** route 1, the two modules: `RoadRankBNarrow`, `ReflectionCompletion.ranked_of_imageCert`, `SubtleLongPlay.long_fact`, `BOPathIntervalBare`.
