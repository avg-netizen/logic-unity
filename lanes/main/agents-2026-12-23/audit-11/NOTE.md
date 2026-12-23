# CROSS-ROOT: eleventh audit: the tape tool and the coefficients

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-audit-11`. **CROSS-ROOT itself stays open.**
Audited, as committed: c3e5ab3 (tool-4) and 458179c (coefficients): their LOG paragraphs, notes, claims, module headers, `tape-tool/{README,ANSWERS}.md`. Read: all statements of `RoadCrossRootTool`, `Tool{Run,Wide,More}`, `Ops{Rows,Coef,LogRun,Inv,CoefFun}`, the whole front end `ToolMain` and `tape.sh`.
Proofs were not read; the kernel checks them. Not looked at: new-saving, short-in-ordz, lower-bound (my own work).

**Result.** No theorem is in question. One wrong point (W1), in what the tool prints; four unclear points in texts, three faults or gaps of the program outside the theorems, two overtaken places. All corrected.
Grades as in audit-7: W = wrong as written, U = unclear or a hypothesis missing, O = overtaken, P = the program, outside the theorems.

## (a) Wrong
- **W1 Lines about the rank of a tape that was not shown to have one.** `--calls` printed "their ranks are not larger, and the rank is their supremum" (or "the same rank", "one more"), and `--sequence` can print "the rank is a successor", for every valid tape. The theorems (`call_rank`, `memberF_spec`) assume a rank,
  and it is open whether every valid tape has one. Seen on `N4` (four rows, not even in `OrdA`, `four_out`) and whenever a time limit cut off the question for the rank. `ANSWERS.md` did not have the hypothesis in these rows either.
  Now a line `note: it was not shown that the tape has a rank; …` stands before them. It is not printed if a class shows a rank, as for tapes that are only in `OrdA`.
  Two parts of these lines did not follow from `More.answer_means`: that the rank is the supremum under rule 4, and that the calls have ranks. **`calls_of_rank`** [Lean] says both, and the reply to `call` now contains it.

## (b) Unclear, in texts
- **U1** The end of a run, "the counter ends at k + j", was proved only for ranked tapes, but is printed for all. **`Stops.counter`** [Lean] has it for every tape; it is now part of `answer_means`.
- **U2** `ANSWERS.md`, comparison with `--further`: the names can be those of the canonical tapes; the step from there to the two tapes needs that these have the same ranks (`canon_spec`, `canonW_made`).
- **U3** README: the 2097170 steps are from the theorem `run_tapWW` (it gives 2097173 for the end from 3), not from a run. The tool had no answer after 6 minutes.
- **U4** coefficients, LOG and note: `run` is the counter at the end, not the number of steps; `prefix_least` is about a prefix of the root that has a rank; `prefix_floor` is for equal ranks only; `slow_lt_coef` was not named, and `run_lt_rows` is from |P| − 2 on.
  In the claim (not changed): "run bounds for every tape" needs a chain cone and a rank other than 0.

## (c) The program, outside the theorems
- **P1** White space between digits was dropped: `(0,1 2,3)` was read as `(0,12,3)`, and `--write 1 2` as 12. The line `tape:` or `read as:` showed it. Now an error.
- **P2** After a time limit `tape.sh` starts the program again, which asks the earlier questions again, with the clock. If one that had been answered then took too long, later lines could stand under the wrong heading (`first`, `second`). Found by reading, not seen in a run. Such questions are now asked without the clock.
- **P3** In a batch file a space ends a tape, and options that do not belong to a question are ignored: not changed, now in the README.

## (d) The points to look at hardest
- **"no"**: every class line with "no" comes from `look_small`, `look_outside`, `wide_no`, `inK_no`, `inP_no`, `inW_no`, `inA_no`; each says that the tape is not in the class, for every tape and every depth. The exit code 2 is given only after such an answer: for one tape after `OrdA: no`, for sum, product, power after `OrdW: no`.
- **A search cut off**: the reply `more` states nothing, and a question ended by the clock or the memory gives "not decided". No path was found from there to a "no".
- **`--sequence` outside the chain cones**: right as printed for ranked tapes: the entry is `seqT`; `shiftT` has 3, 5 where `fs` has 2, 4. At a limit only "not larger than the rank" is part of the reply; that the entries come above every smaller ordinal is `member_sup`, for every ranked tape.
- **`--run`**: both answers hold on every tape, ranked or not (`runL_some`, `runL_none`).
- **coefficients**: the hypotheses can hold together: `wit_run` (`scratch/Wit.lean`, [Lean], not in the library): for every i a tape of rank ω^ω in the chain cone i, with the names that `run_log_all` and `run_log_inf` ask for. The bounds of `coef_rows` are not empty: `coef_sharp`, `hgt_sharp`, `leastN_met`.
  Which steps count: `run_log_all`, `run_log_inf`, `run_log_mathlib` all (`runK 1 1`); `run_lt_rows`, `tower_rows` rule 3 only (`runK 0 0`). The texts say so.

## (e) Overtaken
- **O1** EXPOSITION: the line in section 4 that `tape.sh` does not ask about `OrdW` had already been taken out in 4ac5177. The line in section 7 on the four-row tape still ended at `OrdP`; it now goes up to `OrdA`, with `four_out`.
- **O2** EXPOSITION, appendix F: "for the way back no program is given" and the unknown constant K in the table of runs. Replaced by `noteN_iff`, `noteK_iff` and `run_log_all`, `run_log_inf`; for finite e the better bounds of 194af89 (`run_index`, `run_index_all`, `run_index_low`; statements read, that lane is not audited here); new part "Rows and coefficients" (`coef_rows`, `rows_least`, `rows_met`, `rows_out`, `out_cone`).
- Left, since the main text was to stay: the last point of section 7 gives the least length for ranks ω^v only; `rows_least` has it for all ranks below ε_(ω^ω).

## (f) Checks
- Every example of the README was run with the old program and gave what is printed there, except the number in U3. Inputs that the tests did not have: `scratch/batch-a.txt`, output `batch-a.after.log` (two rows, limits of 1 s, a tape cut by a space, tapes outside all classes); invalid tapes, tapes without the stem and one-row tapes by hand: `valid: no`, exit code 1, with each option tried.
- Build, tests, round trip, axioms: see `scratch/build-summary.log`. Names in backticks in the six texts: all declared.
- Computations of the coefficients lane: its logs were compared with the note (1225, 1195, 1225, 2, 2, 11), not run again; the numbers 1244 and 1214 of `d1.py` have no log.
