# CROSS-ROOT: fourteenth audit: several tapes, number of names; the two embeddings on `OrdP`

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-audit-14`. **CROSS-ROOT itself stays open.**
Audited, as committed: 863c93b (least-play), 9fba4c7 (row-count): LOG paragraphs, notes, claim files, module headers. All statements of the 13 modules were read; proofs were not read, except those of `play_iff`, `HydT.names`.

**Result.** 77 claims: 67 match, 9 unclear or without a hypothesis, 1 wrong. No statement is empty, no proof is in question. All computed first values came out again. Texts corrected.
Grades: m = matches, U = unclear or a hypothesis missing, W = wrong as written.

## (a) Wrong
- **W1** least-play/NOTE: "for `m` tapes of rank `a = ω^e` the least value lies between `H_a(k)` and `H_a(k+l)`". For `e = 0` it is false: four tapes of rank 1 (`l = 2`) from `k = 0` end at 4, and `H_1(2) = 3`. `least_copies` has the hypothesis `a = 0` or `a` a limit. Now "`m ≤ 2^l`, `e ≥ 1`".

## (b) Unclear
- **U1** `greedy_least` is about names of ranks (`PlayG`); LOG said it of tapes. True: **`greedy_tapes`** [Lean, new, `RoadCrossRootWqoPlay`]: for finitely many tapes of the chain cones there is a play in which every step, also by rules 2 and 5, moves a tape whose rank has a greatest last part, and its final counter is the least over all plays. "Shortest" is the least counter, not the least number of steps.
- **U2** "no pair with a smaller natural sum fails" is [hand]; true. **U3** `least_upper`, `least_rows`: `a` is a limit.
- **U4** `cutB_call` in LOG: tapes in cones of roots (`Root P`), the parts add up by the natural sum, and a tape may also be taken away.
- **U5** `hydT_greatest` in LOG: one tape of the chain cones; taking away a tape of rank 0 raises the counter too.
- **U6, U7, U8** row-count/NOTE: `setup` for `m ≥ 1`; `branch_all` for `m ≥ s+1+e`; the last term of `lN_step` only for `j ≥ m+1`. **U9** "ties" are the tapes that no row can follow.

## (c) The points of the task
- **`greedy_least`, ties.** At equal last parts any order is allowed; the theorem says that one of these plays is best, `greedy_ties` that another is not (6 against 10). It gives no rule for ties.
- **Which steps raise the counter.** `PlayT 0 0`: rule 3 only, by 1. `HydT`: rule 3, and taking away a tape at rule 1. `CutB` has no counter.
- **Which tapes.** Parts 1 and 3: `Cn P u`, tapes reached from some `family epsStep m`, with a rank below the height. Part 2: `cutB_call` for `Root P`, `cutB_drop` for all ranked tapes, `IsRk.cutB` for any relation.
- **`least_total`** has no hypothesis: every finite multiset of names, every `k`. The differences `H_u(k) - k` do not cut off, since `H_u(k) ≥ k`.
- **`cutB_call`, b = 1.** Separate theorem (`cutB_call_one`), and rightly: `b^x + (1+…+b^(n-1))` at `b = 1` would be `1+n`, the rank is `1+x`. All formulas with `fB` have `2 ≤ b`; `b = 0` is not treated.
- **`hyd_between`** is for every name, `hydT_greatest` for finite ranks only; for infinite ranks `hyd` is the value of one play. The note says so.
- **Lean and computation.** The failures at `ω²+1`, `ω·9+1` and at `ω·2+2`, `ω+1` are computations, marked so in note and LOG. Repeated here with the scripts of the lane, and `ω²+2` against `ω·c+1` for all `c ≤ 25` (`scratch/fail25.py`): change between 16 and 17.
- **Empty statements.** `ncard` is 0 for infinite sets; not here: `names_fin`, `numU_fin`, `aN_fin`, `coneT_fin` show that the sets are finite. Every name has a tape in the chain cones (`cn_tapes`); roots of rank 0, ω, ω+1 are in `cutB_ex`.
- **`numC_early`** speaks of tapes with at least two rows; below that both sides are 0.

## (d) First values, repeated [computation]
- `scratch/names14.py`: a program of its own that writes down every normal term below ε₀ with its number of rows and counts them, without the multiset recursion: k = 2, …, 14: 1, 1, 2, 4, 9, 19, 42, 90, 196, 421, 908, 1942, 4159, as in `values_e0`. Below `ω^ω`: 1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, the partition numbers.
  It takes the number of rows of a term from `rowsT_cons`, `sT_rows`, `pTape_rows`.
- `scratch/raw14.py`: from the raw steps instead (step program of the lane): all tapes of the chain cones with at most 11 rows, those that a row can follow, and among them those below a given one. `tapC` and `numC` as in the note; below the tape of ε₀ 1, 1, 2, 4, 9, 19, 42, 90, 196, 421.
  `raw2.py`: 1, 1, 2, 4, 10, 23, 56, 134 occur below a tape with 9 rows, as in `values_ew`. So the correction of 22, 52, 119 is confirmed.
- Not repeated: the lists for 14 to 16 rows at all ranks; the largest name with 7 rows.

## (e) `covP` and `covW` on `OrdP` [Lean, `RoadCrossRootWqoVboth`]
They do not agree, and neither contains the other. For `p : OrdP P`, `q : OrdP Q`, with `covW` at `ordP_ordW p`, `ordP_ordW q`:
- **`both_low`**: if `Q` has a rank `y < ε_1`, then `covW P Q = covP P Q`. No condition on `P`.
- **`onlyW`**: tapes of rank 1 and `ε_1`: `covW` holds, `covP` does not. The point order may go down into the index of an epsilon number (1 embeds in the index 1), the embedding of forests treats an epsilon number as a letter. So the bound `ε_1` in `both_low` is sharp.
- **`onlyP`**: tapes of rank `ε_0` and `C`: `covP` holds (the tree of `ε_0` is a leaf below the seed), `covW` does not (the seed takes only itself).
- [computation] Among 73 attained descriptions (5 below the seed, 17 expressions with 4 indices each; `scratch/B1.lean`), compared as letters, 508 pairs have both, 402 only `covW`, and `ε_0 ≤ C` is the only pair with only `covP`. The same pair is the only one
  in a list of 260 with a second level of steps; that list has repetitions, so its counts are not given. Whether `covW` with the one more clause "`ε_0` embeds in the seed" contains `covP` on `OrdP` is open [conj].

## (f) Comments in modules to change
| File `RoadCrossRoot…` | Line | Old | New |
|---|---|---|---|
| `BasesLeast` | 10 | some play that always moves a tape whose last part is greatest is a shortest one | on names: some play that always moves a name whose last part is greatest attains the least final counter (on tapes: `greedy_tapes` in `WqoPlay`) |
| `OpsGrowCount` | 8 | `+ aN (pos c) (j-cW c)`. | `+ aN (pos c) (j-cW c)`, the last term only for `cW c ≤ j`. |

## (g) What belongs in the exposition (not changed)
- Section "Several tapes" (appendix F): the least final counter: `least_total`, `least_copies` (`a` a limit), greatest last part first (`greedy_tapes`) with the example at a tie (`greedy_ties`); open: a rule when the limit parts differ.
- The same place: at most b calls put back (`cutB_call`, `cutB_call_one`); k+1 copies (`hydT_greatest`, `hyd_between`).
- Section 5, "The number of rows": how many names have N(u) = k: `numC_fast`, `numC_low`, `numC_high`, `numC_early`; appendix F: `values_e0`, `values_ew`, `le_e0`, `le_ew`, `names_part`.
- Open points: from which rank on the growth is faster than exponential.

## (h) All claims
| Source | Claims, with grade |
|---|---|
| least-play: LOG, note, claim, headers | `play_iff`, `play_least` (tapes, over all strategies) m; `greedy_least` on names, said of tapes U1; `greedy_ties`: 6 and 10 m; `ties_tapes` m; no pair with a smaller natural sum, not marked [hand] U2; `least_lim` m; `least_fin` m; `least_tie` m; shortest tail first fails at `ω·2+2`, `ω+1`: 4123 against 1048599 m; 192 pairs, 112 triples m; failure at `ω²+1`, `ω·9+1`, holds for `c ≤ 8` m; `ω²+2`: change between `c = 16` and 17, up to 25 m; `ω²+1` and `ω·c+2` m; `least_total` m; equality at ω m; `least_copies`, every `k` m; `least_upper`, `least_rows` without "`a` a limit" U3; between `H_a(k)` and `H_a(k+l)` for every `a = ω^e` W1; greatest value m; `least_omega`, `least_omegas`, `least_two`, `least_one` m; `play_sim` m; `cutB` for any relation m; `cutB_call` in the note m; the same in LOG U4; `cutB_drop` m; `cutB_one`, `cutB_call_one` m; `fB_eq`, `fB_limit_eq` m; finite calls: `ω^x` m; `cutB_fin`, `cutB_tape` m; rules 2, 4, 5 in part 3, rule 4 not at finite ranks m; `hydra_greatest`, `hydT_greatest` in the note m; the same in LOG U5; `hydra_list` m; `hydN_bounds` m; `hydN_one`, `hydN_two` m; `hyd_between`, every name m; `hydT_play` m; examples `cutB_ex`, `hyd_ex` m; table of copies m; 45, 102, 16, 6 cases m; not covered m |
| row-count: LOG, note, claim, headers | `numC_fast` m; `numC_low` with its bound m; `numC_high`, every `k` m; `numC_many` m; order `k·log k` m; `numC_mono` m; `numC_rec`, meaning of `indN` m; `setup` without `m ≥ 1` U6; `Nx.lower`, `Nx.back` m; `branch_all` without `m ≥ s+1+e` U7; different ranks by `name_of_early` m; the raw steps of `OpsGrowStep` m; `aN`, `lN` as defined m; `aN_bag` m; `lN_step` without `j ≥ m+1` U8; `numU_bag`, `kind_a` m; `count_e0` m; `values_e0` m; `names_part`, `terms_part` m; not the rooted trees m; `le_e0`, `ge_e0` m; `cW_some`, order of the cells m; `values_ew` m; `le_ew`, `ge_ew` m; `tapC`, `numC_early` m; `numC_le_tapC`, `tapC_high` m; `tapC_five` m; list of `tapC k` m; list of `numC k` m; differences m; "ties" not explained U9; quotients m; completeness of the list a paper argument m; correction to `run-index`: 23, 56, 134 m; its largest name with 7 rows m; not covered m |

## Checks
Official build of `RoadCrossRootWqoPlay`, `RoadCrossRootWqoVboth`: 6488 jobs, EXIT 0. Five theorems audited: only `propext`, `Classical.choice`, `Quot.sound`.
