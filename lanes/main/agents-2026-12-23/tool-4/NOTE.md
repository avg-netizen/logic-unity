# The tape tool: `OrdW`, `OrdA`, calls, sequences, runs

Usage: `../tape-tool/README.md`. Statement and theorem for each answer: `../tape-tool/ANSWERS.md` (new; it was a table in the README). Modules: `RoadCrossRootToolRun`, `RoadCrossRootToolWide`,
`RoadCrossRootToolMore` (new), `RoadCrossRootToolMain` (changed). `RoadCrossRootTool` and `RoadCrossRootToolTerm` are unchanged: `WqoYall` imports `OpsNew`, which imports `RoadCrossRootTool`, so the new questions are on top of it.

- **`More.answer_means`** [Lean]: `∀ q, (answer q).Means q`, for the old requests (`.old q`) and the new ones: `inW`, `inA`, `canonW`, `opW`, `orderW`, `joint`, `writeW`, `call`, `chain`, `member`, `run`.
- **`OrdW`** (`ToolWide`): `inW_yes`, `inW_no`, `inW_halts`; every term `s : WT` has `WT.made`: a tape in `OrdW` with this rank, or no tape of `OrdW` has it. `Ty` are typed terms with any `ε_x` and any point `S_n(p,q,c)`,
  `p`, `q` epsilon numbers from `C` on; `Ty.nt_val`: the normal term has the value of the typed one (`mkO_spec` for the points).
- **`OrdA`**: yes or no (`inA_yes`, `inA_no`, `inA_halts`). A search for names (`pickN` with the table `tabS`) was tried on `newT`, which has a name (`newT_named`): no answer in 60 s, and none for the budget 2 alone in 90 s
  while two other runs were going. It was taken out again. So the tool gives nothing about the rank of a tape that is only in `OrdA`.
- **Term against name.** `--further` names the canonical tape of the term if it is in `OrdK`, and then compares names (this ends). If it is not, `cmpJ` is asked, with the table `tabS`. Its case for a term and a name goes through all tapes
  by their number; it has given no answer in the tests (`wideP` against `epsT`, 60 s).
- **Calls, sequences, runs** (`ToolRun`): `call_rank` and, since audit-11, `calls_of_rank` (all calls of a ranked tape have ranks, and under rule 4 the rank is their supremum); `memberF_spec` (`seqT`, `coneSeq` at limits for a `Root P`, `fs` in the chain cones), `memberF_halts`, `member_sup`; `inChain_iff`; `runL_some`, `runL_none` for every tape,
  `Stops.counter` (since audit-11: the counter ends at `k+j`, on every tape), `runL_steps`, `runL_more` for ranked ones, `runL_hardy` in the chain cones; `run_len`: a run of `j` steps starts from at most `j+2` rows. All steps count (`stepsK 1 1`).
- **Slow**: ranks of the calls of `wideP`. Call 0 has 19 rows; `OrdZ: no` 13 s, `OrdK` not decided in 60 s. For ranks inside other questions `OrdP` is not asked, since `OrdW` contains it.
- **Not proved**: text in and out, clock, memory limit, exit codes. `tests/roundtrip.sh` types each printed rank again.
- **Tests**: the 59 old cases are unchanged and pass; 37 are new (`tape-tool/tests/cases.txt`), each with the source of its answer. `scratch/all.sh` runs the audit, the cases and the round trip.

`scratch/`: `ToolAudit4.lean` (audit), `Reach4.lean` (which of the slow definitions the program reaches: `descT` and `valP`; the paths that `r5.lean` prints go through `cmpJ` and `cmpC`), `Dump4.lean` (writes the new test tapes), `n1.lean` (times of the name search).
