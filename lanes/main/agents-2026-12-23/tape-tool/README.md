# tape.sh: questions about a tape, answered by the programs proved in Lean

    ./tape.sh '(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,3,4,5)/3'        one tape
    ./tape.sh @tests/mix.txt @tests/let.txt                       compare two tapes; @FILE reads a tape from a file
    ./tape.sh --batch FILE                                        one question in each line, with its options; the program is loaded once
    options: --limit SECONDS (per question, default 60)   --times (ms per question)   --cover (two tapes: the covering `cov`)
             --both (prints the tape of the older writer `canonF` too)
    tests/run.sh [name...]                                        the test cases; the last run is in scratch/tests.log

Notation: rows in order, entries separated by commas; spaces and line breaks are ignored in files. The step of a row is written `/k`. It can be
left out where the length of the row fixes it (odd length, or 4 entries). A row with 6, 8, … entries allows two steps, so the tool asks for it
and does not assume one.

Exit codes: 0 every question that was asked has an answer, with a rank, a name or a comparison; 1 a tape is not valid or not readable; 2 a tape is
outside all classes (for two tapes the other one may be undecided); 3 something was not decided within the limit, also a covering question.
A batch returns the largest code.

The tool needs the compiled library (`lean/.lake/build`, module `LogicUnity.CrossRepo.RoadCrossRootToolMain`). It runs in the Lean interpreter.
Loading takes about 3 to 4 s for each call; nearly all of this is reading the compiled files of the library and mathlib.

## The classes

- **Recursive class** (`TreeIn`): the stem and the rows of a tree with a description.
- **`OrdZ`**, the joint class: the closure of the recursive class, the assembled blocks and the valid clear tapes under isolated sums, ω-pointers and unary
  calls backwards. The search `askF` reads a term for the rank. (`OrdL`, the class in the theorems about `askF`, is the same class: `ordL_iff`.)
- **`OrdK`**: larger than `OrdZ`; it also has the chain cones and all assembled terms. The rank is given by a name: the number of a chain and a way of
  cuts and calls from its root. A term is not computed there. Asked only if `OrdZ` gave no yes.

## What each answer means, and the theorem behind it

The module `RoadCrossRootTool` (namespace `…RoadCrossRoot.Calc.Gen.Tool`) has a function `answer : Request → Reply`, and `Reply.Means`, the
statement behind a reply. **`answer_means : ∀ q, (answer q).Means q`.** The single statements:

| printed | statement | theorem | rests on |
|---|---|---|---|
| `valid: yes` / `no` | `Valid P` / `¬ Valid P` | `answer_means`, `look_invalid` | `valid_iff_syntax` |
| `recursive class: yes` | `TreeIn P` | `look_base` | `descT_iff`, `descT_class` |
| `recursive class: no` | `¬ TreeIn P` | `look_small`, `look_outside` | `noteFor_sound`, `descT_class` |
| `rank: …` in the class | `HasRankRaw P D.rank`, `D` the description | `look_base` | `descT_sound` |
| `rank: …   (below e_0)` | `HasRankRaw P n.repr`, `n.repr < ε₀` | `look_small` | `noteFor_sound` |
| `shortest tape: …` | `canonS P = some S`; `S` is valid, in the class, has the same rank, and no tape **of the class** of this rank has fewer rows | `look_short` | `canonS_sound`, `canonS_shortest` |
| `tape of canonF: …` (`--both`) | `canonF P = some Q`; `Q` is valid, in the class, and has the same rank; in general not shortest | `look_base` | `canonF_sound` |
| `class OrdZ: yes`, `rank: …` | `OrdZ P` and `HasRankRaw P t.val` | `wide_yes` | `askF_in`, `askF_sound`, `ordL_iff` |
| `class OrdZ: no` | `¬ OrdZ P` | `wide_no` | `askF_ordL`, `OrdZ.toL` |
| `class OrdK: yes` / `no` | `OrdK P` / `¬ OrdK P` | `inK_yes`, `inK_no` | `askB_in`, `askB_cls`, `cls_iff` |
| `name of the rank: …` | the rank `x` exists and `denotesE epsStep i x`; asked only for tapes of `OrdK` | `name_sound`, `Named.sound` | `nameJ_sound`, `OrdK.low` |
| `comparison: less / equal / greater` | both ranks exist, and `x < y` / `x = y` / `y < x` | from terms `order_lt`, `order_eq`, `order_gt`; from names `names_lt`, `names_eq`, `names_gt` | `Ot.cmp_spec`; `cmpE_spec` |
| `first covered by second: yes / no` | the value of `cov` on the rows after the stem | `answer_means`, case `cover` | `cov_eq`; `cov_rank`: yes gives `≤` |
| `not decided within the limit` | nothing about the tape | | |

If both tapes have a term, the terms are compared; if one of them is only in `OrdK`, two names are compared. Two tapes of the recursive class have the
same rank exactly when the printed shortest tapes are the same (`same_short`, from `canonS_iff`; for `canonF` it is `same_canon`). `--cover` is answered for two tapes
of the recursive class only; outside it `cov` is false.

**Not proved in Lean:** reading the input text, writing tapes, ordinals and names as text, and the clock (`RoadCrossRootToolMain`). The line `tape:` shows
the tape as it was read. All theorems use at most propext, Classical.choice, Quot.sound (`scratch/ToolAudit.log`).

## How a rank is written

`w` is ω, `e_x` is ε_x, `C` is `coreBound`. `S_n(p, q, c)` is the value of the expression `.move n p q c`, that is
`sectionAfter (stage F n) p q c` with `F a = ε_a`. Sums are in normal form; `x*3` is `x + x + x`.

## What the tool cannot tell

- **Tapes without a rank.** The tool never says that a tape has no rank. `class OrdK: no` says only that the tape is outside `OrdK`. Without a
  rank the two searches may not end; on valid tapes with a rank they do (`wide_halts`, `inK_halts`), without a computed bound.
- **Tapes outside the classes.** There is no rank and no comparison for them, also where a theorem gives the rank (`innT` in `RoadCrossRootLeafOut`).
- **Shorter tapes outside the class.** `shortest tape` compares tapes of the recursive class only. Outside it some tapes of the same rank are shorter
  (`half_nat`, `seed_shorter`; note `../shortest-beyond/NOTE.md`).
- **Long tapes.** A "no" takes 0.03 to 1 s up to 18 rows, but 3 s for the first 33 rows of `mix` and 19 s for the first 48, and the larger classes ask the same again for
  parts and images: for the 33 rows `OrdZ` took 36 s and `OrdK` was not decided in 60 s. For a "yes", `nest` (129 rows) took 22 s and `big` (173 rows) had no answer in 60 s.
  The bound on the calls of the reader (`readD_calls`) is not a bound on time.
- A question that runs out of time keeps computing until the program ends, so the next questions are slower.

## Test run of 23 December 2026, after the fast reader

32 cases, 0 failed, 157 s. One run on the shared machine; about 3 s of each wall time is loading. The questions of a case are in the order asked: for each tape the
recursive class, `OrdZ`, `OrdK`, as far as needed; then names, comparison, covering. The last column is the wall time of the same case with the reader `descT` (commit 61623da);
its case `innT` asked with a limit of 5 s and got no answer, and `C-sum` neither.

| case | result | wall s | questions, ms | before, wall s |
|---|---|---|---|---|
| base | pass | 4.2 | 1 | 5.6 |
| notvalid-row | pass | 3.4 | - | 5.6 |
| notvalid-step | pass | 3.8 | - | 5.8 |
| step-missing | pass | 3.5 | - | 5.6 |
| three | pass | 4.5 | 1 | 5.7 |
| omega | pass | 3.6 | 2 | 5.7 |
| omega-omega | pass | 3.6 | 1 | 5.4 |
| eps0 | pass | 3.7 | 7 | 7.0 |
| T3 | pass | 3.9 | 1 7 | 6.4 |
| T4 | pass | 3.3 | 1 277 | 6.8 |
| low | pass | 3.0 | 8 | 5.8 |
| over | pass | 3.4 | 114 | 7.1 |
| lit-eps0 | pass | 3.6 | 7 3 1 | 4.5 |
| eps0-C | pass | 3.5 | 7 1 1 | 5.0 |
| mix-let | pass | 4.8 | 114 1867 2 1 1 | 9.8 |
| mix-rowOne | pass | 3.7 | 115 32 1 4 3 | 5.8 |
| three-pos | pass | 5.2 | 364 1316 1 | 8.0 |
| three-let | pass | 6.9 | 364 3021 1 | 10.6 |
| out-bet | pass | 5.2 | 816 815 1 | 29.2 |
| C | pass | 3.6 | 4 | 6.4 |
| small | pass | 2.9 | 63 | - |
| C-cut | pass | 3.0 | 32 314 1 15 | 8.0 |
| N4 | pass | 2.6 | 1 1 2 | 6.1 |
| C-sum | pass | 3.0 | 3 164 164 1 | 11.9 (limit) |
| sum-ptr | pass | 3.5 | 163 163 113 264 2 | - |
| C-ptr | pass | 3.4 | 3 113 214 2 | 26.0 |
| abs-C | pass | 3.2 | 32 32 1 1 | - |
| epsT | pass | 5.7 | 915 1116 3 214 | - |
| sum-epsT | pass | 6.3 | 164 164 966 1165 4 31 214 2 | - |
| innT | pass | 6.5 | 614 564 1467 | 10.3 (limit) |
| let-nest | pass | 27.3 | 1818 21959 1 | 37.1 |
| limit | pass | 8.9 | 2017 2017 2017 (limit reached) | - |

In `limit` the expected outcome is that the limit of 2 s is reached and no answer is printed. In `sum-epsT` the name printed for `sum` is the one of the theorem `sum_is`.

## Another reader

`def reader : Reader := ⟨fastD, fastD_eq⟩` in `RoadCrossRootTool.lean` is the only place that names the exact reader. Now it is `fastD`: first the class test on the normal form
with the budget 60 (`clQ 60`, right when it says yes: `clQ_tree`), then the reader with a memory `readD` (`readD_eq`). The first is quicker for "yes", the second for "no".
Put `⟨newReader, proof that newReader U = descT U⟩` there and rebuild; all classes use it (`leafR_eq`, `askR_eq`, `gapR_eq`, `leafKR_eq`), and no theorem changes.
`scratch/Reach.log`: the program reaches none of `descT`, `treeT`, `treeF`, `canonF`, `canonS`, `cov`, `askF`, `leafK`; they occur in proofs only.

## Files

`Tape.lean` (starts the front end), `tape.sh` (finds the search path with `lake env`, keeps it in `~/.cache/logic-unity-tape-path`, and runs `lean --run`), `tests/cases.txt` (cases,
expected lines, source of each answer), `tests/run.sh`, `tests/*.txt` (tapes, written by `scratch/dump.sh` from the definitions in the modules), `scratch/Tool.lean`,
`scratch/ToolMain.lean` (sources of the two modules).
