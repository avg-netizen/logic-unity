# CROSS-ROOT: fifteenth audit: comparison with one root, growth, map of the classes; exposition

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-audit-15`. **CROSS-ROOT itself stays open.**
Audited, as committed: 82ad64f (unstable-roots), 7e8ec7b (tame-roots), d642937 (growth-limit), 6a42d42 (class-map): LOG paragraphs, notes, claim files, module headers; stage 2c of ROADMAP.md. All statements of the ten modules were read; proofs only where named. Module headers were compared too, but are not counted.

**Result.** The table in (h) has 63 graded entries (an entry can cover several theorems): 52 match, 7 are unclear or incomplete (six points, U1 occurs twice), 1 is wrong (a citation in ROADMAP.md), 3 are overtaken. No statement is empty, no proof is in question.
Two open points of the notes are answered here [Lean]: under the hypotheses that the project already has for ranks, **five** rows are the least number for a counterexample; and the test `tameB` is **not necessary** for the comparison.
Grades: m = matches, U = unclear or incomplete, W = wrong as written, O = overtaken.

## (a) Wrong
- **W1** ROADMAP.md, stage 2c: "the condition has a primitive recursive test, `tameB_spec`". `tameB_spec` says that the test is right; that it is primitive recursive is `tameP_pr`, with `tameP_eq`. (Not changed, see (e).)

## (b) Unclear or incomplete
- **U1** The two roots with five rows "if they have a rank, which is not decided" (LOG, note, ROADMAP). True without a hypothesis. But a normal measure, and also a nontrivial rank-into-rank embedding, gives every valid tape a rank (`ranked_of_normalMeasure`, `rank_all`; the same line of ROADMAP.md says so). Hence **`least_five_measure`**, **`least_five_rank`** [Lean, new]: then five is the least number. Without a hypothesis: five or six (`six_or_five`).
- **U2** `five_not_fit : ¬ Fit (rootF c)`: `Fit` contains "ranked", so this alone would hold for a root without a rank. The content is in `five_wrong`. Now said in the note.
- **U3** growth-limit, LOG: "names with k rows" without a definition. `numU θ k` counts the names `u` with `u.ord < θ` and `rowsC u = k`: one for each ordinal below `θ` and below the height, `k` the least number of rows **in the chain cones**, not among all tapes.
- **U4** growth-limit, LOG: "a row `S t z` has at most b+1 possible labels" holds for a fixed beginning and a fixed `z` (`labels_le`).
- **U5** class-map, LOG: "only `OrdK` has tapes outside `OrdZ`": `OrdC` and `OrdA` contain `OrdK`, so have them too. Now: all those tapes are in `OrdK` and in neither of `OrdP`, `OrdW`.
- **U6** class-map, note: the numbers in the table are lengths of the given tapes, least ones only where section 3 says so. Now said at the table.
- **O1–O3** unstable-roots: eight roots "undecided" (note, LOG); at most four rows [computation], now `four_fit`; section 7. Answered by tame-roots.

## (c) The points of the task
- **`stable_needed`** is not empty: root, both names and ranks are literal, rank ω is proved. Both failures are of the *scan*; no other comparison is refuted, and `limR_compare` gives one for this root.
- **`tame_compare`**: hypotheses valid, ranked, test. It covers more than the stable roots: **`tried_unstable`** [Lean, new]: `headF`, four rows, not stable, rank 4. [computation] Of the 409 unstable tapes with five rows 401 pass the test, one of them with rank ω·4 (`scratch/tame_unst.py`, ranks guessed from four calls).
- **Is the condition exact?** `tame_iff` is exact for "finitely many unstable tapes". For the comparison it is sufficient only: **`fit_not_tame`** [Lean, new]: for every `n` a valid root with `n+6` rows and rank `n` that fails the test, while the scan is right for all its names. So the point "whether every valid ranked root that fails the test and has names defeats the scan" has the answer no.
  **`sound_compare`** [Lean, new]: it is enough that every limit tape of the cone is stable or `Keeps` (no call by rule 5 below it changes a row before the last). This contains `Tame` (`tame_sound`) and these examples. No test for it is given, and it is not shown to be necessary.
- **`five_iff`**: right with "ranked"; the six other roots are `Fit` because they have no names, if they are ranked.
- **`Tried.exact`**: for rank 0 it says that no name is accepted; for every `b` below the rank there is exactly one.
- **`growth_iff`**: `∃ a, ∀ k`, one `a` for all `k`. All sets counted are finite (`numU_fin`), so `ncard` is not 0 by convention. `growth_gap`: the lower bound only from `k = 217·868²` on. `labels_le`: the set is a set of numbers below `n+1`.
- **class-map**: the table of the note agrees with `sep` and `region_rows` in all 49 places, the diagram with `Cla.sub`. Least numbers: 6 (`tree_least`), 2, 4 (`least_out`) proved, all others marked as bounds.

## (d) Computations repeated
- The eight five-row tapes: a second program finds the same number, 8 of 4032 (`scratch/tame_unst.py`). The search over 1227 candidates with six rows: `limR` is the only one with a wrong pair at calls 0 and 1.
- Names below the rank of `pairR 1` with 3 to 13 rows: 1, 2, 4, 10, 25, 68, 186, 526, 1500, 4345, 12693, as in the note; below `pairR 0` the partition numbers. (With `walkc` of the lane.)
- The 2 tapes with five and 157 with six rows in `OrdA` and not in `OrdZ` are all in `OrdK` and not in `OrdW`, `OrdP` (counted in the output of the lane).
- Not repeated: the 59 candidates with two names; the search over the tapes with seven and eight rows; `inv2`.

## (e) ROADMAP.md, stage 2c (not changed)
- `tameB_spec` → `tameP_pr`, `tameP_eq` (W1).
- "at most two roots with five rows, if they have a rank" → add: they have one under a normal measure or a rank embedding, so five is then least (`least_five_measure`, `least_five_rank`).
- "for a valid ranked root whose cone has finitely many unstable tapes": right, but only sufficient; a weaker condition is `Sound` (`sound_compare`), and no exact one is known.
- The part on `covP_wqo`, `covW_wqo`, `rowsC_least` matches ("every rank below H": yes).

## (f) Comments in modules to change
| File `RoadCrossRoot…` | Place | Old | New |
|---|---|---|---|
| `BasesTameFive` | `five_iff` | Whether these two have a rank is not said. | …; under a normal measure they have one (`least_five_measure`). |
| `BasesTameFive` | header, `five_not_fit` | so they are not `Fit`, without a decision on their rank | add: `Fit` contains "ranked", the content is in `five_wrong` |

## (g) Exposition
New in the main text: names of one root (section 5), how many names need k rows (section 5), the diagram of the seven classes and the two embeddings (section 4), one open point (section 7). Appendix D: table of the regions, `covP` and `covW`. Appendix F: growth, least end of several tapes and `cutB`, `hydT` (one paragraph), the roots with wrong answers. Shortened: runs, section 6, open points.
Main text without tables and examples: 5094 words, before 5091 (same count). All 452 names in brackets were looked up in the sources, those of `Alexander313.Carlson` included.

## (g2) The clause "ε₀ embeds in the seed" [Lean, `RoadCrossRootWqoLow`]
`Tm.ll`, `At.hl`: the relation `Tm.le`, `At.has` with this one clause more; `covL` on `OrdW`.
- It contains `covW` (`covL_of_covW`), is reflexive and transitive, monotone for the ranks (`covL_rank`; for terms `ll_val`, if the larger one is normal) and a well-quasi-order (`covL_wqo`, which follows at once from `covW_wqo`). Both directions hold exactly for equal ranks (`covL_equiv`).
- The pair ε₀, C of `onlyP` is now covered (`covL_onlyP`). It does not imply `covP` (`covL_not_covP`).
- **`covP_covL_iff`**: `covP` implies `covL` on all of `OrdP` if and only if it does so for every pair of attained epsilon numbers (`LetterOk`).
- **Not proved here: the right side of this** (later proved: `letter_ok`, note `one-relation`). [computation] No pair fails in lists of 14, 73, 11, 19 and 34 attained descriptions, each list compared with itself (`scratch/B4.lean`, `B6.lean`; 839 pairs with `ixLe`, lists overlap). They contain points of stages 0 and 1 with position and coefficient up to depth two. A run with depth three was stopped without a result (`B3.lean`, last line).
- What a proof needs: `Tr.le` on the trees `treeW D`. The points without number are leaves there, compared by `Mixed.test` after parsing, so one has to know what the parser returns on them.

## (h) All claims
| Source | Claims, with grade |
|---|---|
| unstable-roots: LOG | A-R2022 needs valid, stable, ranked m; `stable_needed`, both failures m; 14 rows and rank 8, 15 and 7 m; `tame_iff` m; test m; `tame_compare` m; `common_compare` m; `earlier_free` m; completed ranks m; eight roots undecided O1 |
| note | two uses of stability (read in the old proof) m; not used for existence m; `limR`, `limR_call`, `rawT_rank` m; four rows [computation] O2; 1227 candidates m (59 with two names, two with a reversed pair: not repeated); `stable_or_early`, `Tame.prefix`, `unstable_infinite`, `tameB_spec`, `stable_tame` m; `free_needs_stable` m; section 6, three claims m; section 7 O3 |
| tame-roots: LOG | names and isomorphism m; `tameP_pr` m; eight tapes m; `six_free` m; `five_wrong` m; not decided U1; `least_rows`, `four_fit` m; `below_rank`, `limR_compare`, only this root m; open point answered here |
| note | `Fit.exact`, `.iso`, `.well`, `.exact_type`, `.exact_pos` m; `Tried.child`, `.stable`, `.val_stable` m; `canonical_uniform`, `limR_not_fit` m; `noFive_free`, `limit_free`, `completed_noFive` m; `five_not_fit` U2; `scan_high`, `hi_prefix`, `Clash.wrong` m; seven families, `limR_value`, `marks_not_rank` m; 99 theorems m |
| growth-limit: LOG | `growth_iff`, `growth_least` m; counted names U3; `growth_gap`, both bounds m; `labels_le` U4; `pair_count`, `pair_cover`, `zeta_count` m; only raw steps m; `no_common` m; not covered m |
| note | `pair_low`, `seed_calls`, `zeta_low`, `fast_core`, `low_core`, `many_core` m; `low_of_start` m; `CoreL.cop`, `TameL.reach`, `tame_count` m; values m; 207 declarations m |
| class-map: LOG | `class_map`, `sep_spec`, `regions`, `region_occurs`, `union_c`, `union_a`, before 16 and 24 m; least numbers m; computation U5; membership only m |
| note | diagram m; table m, meaning of the numbers U6; regions m; section 3: `diff_small`, 14 tapes, 619 and 69306 m; `leafWS`, `leafAT` m |
| ROADMAP 2c | two sentences: condition m, names m, six rows m, five rows U1 (counted above), citation W1 |

Files: `scratch/WqoFive.body`, `WqoFiveRank.body`, `WqoFit.body`, `WqoLow.body` (sources), `Ax.lean`, `tame_unst.py`, `build-summary.log`.
