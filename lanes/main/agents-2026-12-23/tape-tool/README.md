# tape.sh: questions about a tape, answered by the programs proved in Lean

    ./tape.sh '(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,3,4,5)/3'        one tape
    ./tape.sh @tests/mix.txt @tests/let.txt                       compare two tapes; @FILE reads a tape from a file
    options: --limit SECONDS (per question, default 60)   --times (ms per question)   --cover (two tapes: the covering `cov`)
    tests/run.sh [name...]                                        the test cases; table of the last run in scratch/tests.log

Notation: rows in order, entries separated by commas; spaces and line breaks are ignored. The step of a row is written `/k`. It can be left out
where the length of the row fixes it (odd length, or 4 entries). A row with 6, 8, … entries allows two steps, so the tool asks for it and does
not assume one. Exit codes: 0 answered, 1 not valid or not readable, 2 outside both classes, 3 not decided.

The tool needs the compiled library (`lean/.lake/build`, module `LogicUnity.CrossRepo.RoadCrossRootTool`). It runs in the Lean
interpreter; loading takes about 4 s for each call.

## What each answer means, and the theorem behind it

The module `RoadCrossRootTool` (namespace `…RoadCrossRoot.Calc.Gen.Tool`) has a function `answer : Request → Reply`, and `Reply.Means`, the
statement behind a reply. **`answer_means : ∀ q, (answer q).Means q`.** The single statements:

| printed | statement | theorem | rests on |
|---|---|---|---|
| `valid: yes` / `no` | `Valid P` / `¬ Valid P` | `look_invalid` | `valid_iff_syntax` |
| `recursive class: yes` | `TreeIn P`: the stem and the rows of a described tree | `look_base` | `descT_iff`, `descT_class` |
| `recursive class: no` | `¬ TreeIn P` | `look_small`, `look_outside` | `noteFor_sound`, `descT_class` |
| `rank: …` in the class | `HasRankRaw P D.rank`, `D` the description | `look_base` | `descT_sound` |
| `rank: …   (below e_0)` | `HasRankRaw P n.repr`, `n.repr < ε₀` | `look_small` | `noteFor_sound` |
| `canonical tape: …` | `canonF P = some Q`; `Q` is valid, in the class, and has the same rank | `look_base` | `canonF_sound` |
| `larger class: yes`, `rank: …` | `OrdL P` and `HasRankRaw P t.val` | `wide_yes` | `askF_in`, `askF_sound` |
| `larger class: no` | `¬ OrdL P`, hence `¬ OrdZ P` | `wide_no` | `askF_ordL`, `OrdZ.toL` |
| `comparison: less / equal / greater` | both ranks exist, and `x < y` / `x = y` / `y < x` | `order_lt`, `order_eq`, `order_gt` | `Ot.cmp_spec` |
| `first covered by second: yes / no` | the value of `cov` on the rows after the stem | `answer_means`, case `cover` | `cov_eq`; `cov_rank`: yes gives `≤` |
| `not decided within the limit` | nothing about the tape | | |

Two tapes of the recursive class have the same rank exactly when the printed canonical tapes are the same (`same_canon`, from `canonF_iff`).

**Not proved in Lean:** reading the input text, writing tapes and ordinals as text, and the clock (`Tape.lean`). The first line of the output is the
tape as it was read. All theorems use at most propext, Classical.choice, Quot.sound (`scratch/ToolAudit.log`).

## How a rank is written

`w` is ω, `e_x` is ε_x, `C` is `coreBound`. `S_n(p, q, c)` is the value of the expression `.move n p q c`, that is
`sectionAfter (stage F n) p q c` with `F a = ε_a`. Sums are in normal form; `x*3` is `x + x + x`.

## What the tool cannot tell

- **Tapes without a rank.** The tool never says that a tape has no rank. `larger class: no` says only that the tape is outside `OrdL`. Without a
  rank the search may not end; on valid tapes with a rank it does (`wide_halts`), without a computed bound.
- **Tapes outside the classes.** There is no rank and no comparison for them, also where a theorem gives the rank (`epsT`, `innT` in
  `RoadCrossRootLeafOut`). The class `OrdK` of `joint-ordz/NOTE.md`, which contains `OrdZ`, is not used.
- **Slow "no" answers.** The exact reader tries everything before it says no. `C_cut` (7 rows) takes 0.1 s, `ptr` (13 rows) 8 to 9 s; `sum`, `abs`
  (15 rows), `epsT`, `innT` (18 rows) were not finished in 40 s. So `C < C + ε₀²`, checked in Lean (`sum_between`), is not found here: the
  reader has to refuse the tape as a leaf before the search can split it. If the first question runs out of time, the larger class is not
  tried, since it begins with the same reader.
- A question that runs out of time keeps computing until the program ends; with two tapes the second is then slower.

## Test run of 23 December 2026

26 cases, 0 failed, 252 s. One run on the shared machine; about 4 to 6 s of each wall time is loading. The questions of a case are in the order
asked: class and larger class of the first tape, the same for the second, comparison, covering. Not every case has all of them.

| case | result | wall s | questions, ms |
|---|---|---|---|
| base | pass | 5.6 | 2 |
| notvalid-row | pass | 5.6 | - |
| notvalid-step | pass | 5.8 | - |
| step-missing | pass | 5.6 | - |
| three | pass | 5.7 | 2 |
| omega | pass | 5.7 | 2 |
| omega-omega | pass | 5.4 | 4 |
| eps0 | pass | 7.0 | 18 |
| C | pass | 6.4 | 8 |
| C-cut | pass | 8.0 | 117 1117 |
| T3 | pass | 6.4 | 1 7 |
| T4 | pass | 6.8 | 1 378 |
| N4 | pass | 6.1 | 4 2 |
| low | pass | 5.8 | 5 |
| over | pass | 7.1 | 867 |
| lit-eps0 | pass | 4.5 | 6 1 1 |
| eps0-C | pass | 5.0 | 8 2 1 |
| mix-let | pass | 9.8 | 314 4373 1 3 4 |
| mix-rowOne | pass | 5.8 | 318 32 1 3 1 |
| three-pos | pass | 8.0 | 464 1267 1 |
| three-let | pass | 10.6 | 465 3471 1 |
| out-bet | pass | 29.2 | 13643 9283 1 |
| let-nest | pass | 37.1 | 4523 27224 1 |
| C-ptr | pass | 26.0 | 7 8633 11590 1 |
| C-sum | pass | 11.9 | 8 5025 (limit reached) |
| innT | pass | 10.3 | 5025 (limit reached) |

In `C-sum` and `innT` the expected outcome is that the limit of 5 s is reached and nothing false is printed.

## Another reader

`def reader : Reader := ⟨descT, fun _ => rfl⟩` in `RoadCrossRootTool.lean` is the only place that names the exact reader. Put
`⟨newReader, proof that newReader U = descT U⟩` there and rebuild that module. The class question and the search `askR` both use it
(`askR_eq`: `askR r k = askF k` for every such reader); no theorem and no line of `Tape.lean` changes.

## Files

`Tape.lean` (front end), `tape.sh` (starts it with `lake env lean --run`), `tests/cases.txt` (cases, expected lines, source of each answer), `tests/run.sh`,
`tests/*.txt` (tapes, written by `scratch/Dump.lean` from the definitions in the modules), `scratch/Tool.lean` (source of the module).
