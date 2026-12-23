# tape.sh: questions about a tape, answered by the programs proved in Lean

    ./tape.sh '(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,3,4,5)/3'        one tape: class, rank or name, shortest and canonical tape
    ./tape.sh @tests/mix.txt @tests/let.txt                       compare two tapes; @FILE reads a tape from a file
    ./tape.sh --cover TAPE TAPE                                   compare, and ask the covering `cov` both ways
    ./tape.sh --sum TAPE TAPE     --product     --power           a tape for the sum, product or power of the two ranks
    ./tape.sh --write 'S_0(C, C, w) + e_(w + 1) + 7'              a tape for a typed rank
    ./tape.sh --batch FILE                                        one question in each line, with its options
    options: --limit SECONDS (per question; default: no limit)   --times (ms per question)   --memory GB (per question, default 6; not inside a batch file)
    tests/run.sh [name...]                                        the test cases; the last run is in scratch/tests.log
    tests/roundtrip.sh [name...]                                  types each printed rank again and compares the tapes; scratch/roundtrip.log

Notation: rows in order, entries separated by commas; spaces and line breaks are ignored in files. The step of a row is written `/k`. It can be
left out where the length of the row fixes it (odd length, or 4 entries). A row with 6, 8, … entries allows two steps, so the tool asks for it
and does not assume one.

Exit codes:

- 0: a rank, a name, a comparison or a written tape was printed. A class question before it can still be undecided; its line says so.
- 1: a tape is not valid, or the input is not readable.
- 2: a tape is outside all classes (for two tapes the other one may be undecided), or has no term for `--sum`, `--product`, `--power`.
- 3: something was not decided within the limits and no rank, name, comparison or written tape was printed, or a covering question was not decided,
  or one rank has only a term and the other only a name.

A batch returns the largest code.

The tool needs the compiled library (`lean/.lake/build`, module `LogicUnity.CrossRepo.RoadCrossRootToolMain`). It runs in the Lean interpreter.
Loading takes about 3 s for each call; nearly all of this is reading the compiled files of the library and mathlib.

**Time and memory.** Without `--limit` a question runs until it is answered or you stop the program with Ctrl-C. On a tape without a rank it may never end. The questions run in a process of
their own. If a question passes `--limit` or the memory, `tape.sh` ends that process and a new one goes on with the next question; the ended question counts as not decided.

## The classes

- **Recursive class** (`TreeIn`): the stem and the rows of a tree with a description.
- **`OrdZ`**, the joint class: the closure of the recursive class, the assembled blocks and the valid clear tapes under isolated sums, ω-pointers and unary
  calls backwards. The search `askF` reads a term for the rank. (`OrdL`, the class in the theorems about `askF`, is the same class: `ordL_iff`.)
- **`OrdK`**: larger than `OrdZ`; it also has the chain cones and all assembled terms. The rank is given by a name: the number of a chain and a way of
  cuts and calls from its root. A term is not computed there. Asked only if `OrdZ` gave no yes.
- **`OrdP`**: larger than `OrdZ` in another direction: its leaves are also products, powers and `ready` of blocks. The rank is given by a term. Neither of `OrdP`, `OrdK` contains
  the other (`ordP_ordK`). Asked last, only if `OrdK` gave no yes, or if a term is needed for a sum, product or power. **This search can take long.**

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
| `class OrdZ: yes`, `rank: …` | `OrdZ P` and `HasRankRaw P t.val` | `wide_yes` | `askF_in`, `askF_sound`, `ordL_iff` |
| `class OrdZ: no` | `¬ OrdZ P` | `wide_no` | `askF_ordL`, `OrdZ.toL` |
| `class OrdK: yes` / `no` | `OrdK P` / `¬ OrdK P` | `inK_yes`, `inK_no` | `askB_in`, `askB_cls`, `cls_iff` |
| `class OrdP: yes`, `rank: …` | `OrdP P` and `HasRankRaw P s.val` | `inP_yes` | `clsP_iff`, `valP_sound` |
| `class OrdP: no` | `¬ OrdP P` | `inP_no` | `askB_cls`, `clsP_iff` |
| `canonical tape: …` | for a tape with a term: valid, in `OrdP`, the same rank; it is `canonP`, and `canonZ` if the tape is in `OrdZ` | `canon_spec`; in the recursive class it is the value of `canonF`: `canon_base` | `tapeZ_rank`, `canonZ_iff`, `canonP_iff` |
| `name of the rank: …` | the rank `x` exists and `denotesE epsStep i x`; asked only for tapes of `OrdK` | `name_sound`, `Named.sound` | `nameJ_sound`, `OrdK.low` |
| `comparison: less / equal / greater` | both ranks exist, and `x < y` / `x = y` / `y < x` | from terms `order_lt`, `order_eq`, `order_gt`; from names `names_lt`, `names_eq`, `names_gt` | `Te.cmp_spec`; `cmpE_spec` |
| `rank of the sum`, `tape of the sum`; product, power | for two tapes with a term and ranks `x`, `y`: the tape is valid and has the rank `x + y`, `x * y`, `x ^ y` | `Op.spec` | `Te.add_spec`, `Te.mulT_spec`, `Te.opowT_spec`, `tapeZ_rank` |
| `rank of the term`, `tape of the term` | the tape is valid and its rank is the value of the term `read as` | `write_spec` | `tapeZ_rank` |
| `in OrdZ: yes` / `no; …`, `in OrdP: …` | the written tape is in the class / no tape of the class has this rank | part `Made` of the two theorems above | `tape_rankIn`; `tapeZ_iffP`, `all_iff` |
| `first covered by second: yes / no` | the value of `cov` on the rows after the stem | `answer_means`, case `cover` | `cov_eq`; `cov_rank`: yes gives `≤` |
| `not decided within …` | nothing about the tape | | |

If both tapes have a term, the terms are compared; if one of them is only in `OrdK`, two names are compared. A tape that is only in `OrdP` has no name, so it is not compared with one that is
only in `OrdK`. `--cover` is answered for two tapes of the recursive class only; outside it `cov` is false.

**Canonical and shortest.** Two tapes of `OrdZ`, or two tapes of `OrdP`, have the same rank exactly when their canonical tapes are the same (`canonZ_iff`, `canonP_iff`). The canonical tape is not always
the shortest (`four_short`: rank 4, canonical 6 rows, another tape has 5). In the recursive class the shortest tape of the class is printed as well; two tapes of the class have the same
rank exactly when these are the same (`same_short`).

**Not proved in Lean:** reading the input text (tapes and terms), writing tapes, ordinals and names as text, the clock and the memory limit (`RoadCrossRootToolMain`, `tape.sh`, and
`epsIx`, `moveIx`, `mkIx`, `cnfT` in `RoadCrossRootToolTerm`). So the lines `tape:` and `read as:` show the input as it was read: compare them with what you typed.
All theorems use at most propext, Classical.choice, Quot.sound (`scratch/ToolAudit.log`).

## How a rank is written and read

`w` is ω, `e_x` is ε_x, `C` is `coreBound`. `S_n(p, q, c)` is the value of the expression `.move n p q c`, that is
`sectionAfter (stage F n) p q c` with `F a = ε_a`. Sums are in normal form; `x*3` is `x + x + x`.

`--write` takes numbers up to 5000, `w`, `C`, `e_x`, `S_n(p, q, c)`, and `+`, `*`, `^` with brackets, in any order; the sum is brought to normal form. `e_x` and `S_n(…)` themselves are accepted only
in the normal form in which the tool prints them; otherwise the answer is `cannot read the term`.

## What the tool cannot tell

- **Tapes without a rank.** The tool never says that a tape has no rank. A `no` says only that the tape is outside that class. Without a
  rank the searches for `OrdZ`, `OrdK`, `OrdP` may not end; on valid tapes with a rank they do (`wide_halts`, `inK_halts`, `inP_halts`), without a computed bound.
- **Tapes outside the classes.** There is no rank and no comparison for them, also where a theorem gives the rank (`innT` in `RoadCrossRootLeafOut`).
- **Shorter tapes outside the class.** `shortest tape` compares tapes of the recursive class only. For some ranks a shorter tape exists (`half_nat`, `seed_shorter`), and it is outside
  the class (`half_not_class`, `short_not_class`, from `canonS_shortest`).
- **Long tapes.** A class question takes up to 2.4 s on the tapes of the table with up to 94 rows (the slowest is `rowLet`, 85 rows); the longest tapes, `nest` (129 rows) and `big` (173 rows), take 1.3 to 2.5 s and 8 s for their "yes". The first 33 and
  48 rows of `mix` are outside all classes; the four "no" take 0.04 to 0.6 s each (`../tool-3/scratch/long.log`; at c93b0c8 the 33 rows were not decided in 60 s). These are single tapes [computation].
  There is no bound on the time or the depth of the searches for `OrdZ`, `OrdK`, `OrdP`; the bounds on the reader (`tbsOf_calls`, `litAll_calls`) are on calls, not on time.
- **Large powers.** `--write 5000^5000` passes 6 GB and gets no answer.

## Test run of 23 December 2026, 50 cases

50 cases, 0 failed, 228 s. One run on the shared machine; about 3 s of each wall time is loading. The questions of a case are in the order asked: for each tape the
recursive class, shortest tape, `OrdZ`, `OrdK`, `OrdP`, canonical tape, as far as needed; then names, comparison, covering, or the written tape. The last column is the wall time of the same case at commit c93b0c8 (fewer questions).

| case | result | wall s | questions, ms | before, wall s |
|---|---|---|---|---|
| base | pass | 2.5 | 0 0 | 4.2 |
| notvalid-row | pass | 2.5 | - | 3.4 |
| notvalid-step | pass | 2.4 | - | 3.8 |
| step-missing | pass | 2.3 | - | 3.5 |
| three | pass | 2.4 | 1 0 | 4.5 |
| omega | pass | 2.4 | 0 1 | 3.6 |
| omega-omega | pass | 2.4 | 0 1 | 3.6 |
| eps0 | pass | 2.5 | 3 1 | 3.7 |
| T3 | pass | 2.3 | 1 2 0 | 3.9 |
| T4 | pass | 2.8 | 0 264 1 | 3.3 |
| low | pass | 2.5 | 4 0 | 3.0 |
| over | pass | 2.6 | 68 0 | 3.4 |
| lit-eps0 | pass | 2.5 | 3 0 1 0 0 | 3.6 |
| eps0-C | pass | 2.5 | 4 0 1 0 0 | 3.5 |
| mix-let | pass | 3.7 | 65 1 1098 1 0 1 1 | 4.8 |
| mix-rowOne | pass | 2.6 | 65 0 17 0 0 1 1 | 3.7 |
| three-pos | pass | 3.4 | 345 1 558 2 0 | 5.2 |
| three-let | pass | 5.3 | 353 1 2374 1 0 | 6.9 |
| out-bet | pass | 3.5 | 492 0 457 1 1 | 5.2 |
| C | pass | 2.4 | 1 0 | 3.6 |
| small | pass | 2.6 | 38 0 | 2.9 |
| C-cut | pass | 2.7 | 11 112 1 10 | 3.0 |
| N4 | pass | 2.3 | 1 0 1 0 | 2.6 |
| C-sum | pass | 2.5 | 1 0 8 14 0 0 | 3.0 |
| sum-ptr | pass | 2.6 | 10 14 1 8 25 1 0 | 3.5 |
| C-ptr | pass | 2.6 | 1 0 8 25 0 0 | 3.4 |
| abs-C | pass | 2.6 | 7 7 0 1 0 0 | 3.2 |
| epsT | pass | 3.3 | 197 359 1 194 | 5.7 |
| sum-epsT | pass | 3.3 | 11 16 1 193 355 2 16 194 1 | 6.3 |
| innT | pass | 2.8 | 33 35 96 37 | 6.5 |
| let-nest | pass | 4.9 | 1110 1 1286 2 0 | 27.3 |
| limit | pass | 16.7 | (limit reached) | 8.9 |
| big | pass | 11.1 | 8403 1 | - |
| canon-four | pass | 3.6 | 4 2 0 | - |
| sum-C | pass | 3.7 | 4 0 1 0 0 | - |
| prod-fin | pass | 3.7 | 1 0 1 0 0 | - |
| prod-C | pass | 3.7 | 2 0 0 1 0 | - |
| power | pass | 3.8 | 1 0 1 0 0 | - |
| power-C | pass | 3.8 | 2 1 1 0 1 | - |
| op-out | pass | 6.9 | 1 0 391 750 2 748 | - |
| write | pass | 4.7 | 2 | - |
| write-out | pass | 4.8 | 2 | - |
| write-bad | pass | 4.8 | - | - |
| write-form | pass | 4.5 | 3 | - |
| memory | pass | 40.7 | (limit reached) | - |
| batch | pass | 4.4 | 1 4 0 | - |
| mixP | pass | 4.4 | 16 22 38 64 1 | - |
| mixP-C | pass | 4.8 | 16 23 38 64 1 1 0 1 | - |
| mixP-epsT | pass | 5.3 | 12 13 24 62 0 389 707 2 | - |
| square | pass | 4.8 | 16 23 38 63 0 11 23 39 61 1 1 | - |

In `limit` (`--limit 1`) and `memory` the expected outcome is that no answer is printed. All other cases run without a limit of time.

## Another reader

`def reader : Reader := ⟨fastD, fastD_eq⟩` in `RoadCrossRootTool.lean` is the only place that names the exact reader. `fastD` is `rdB`, the reader over tables from `RoadCrossRootWqoTrb` (`rdB_eq`).
Put `⟨newReader, proof that newReader U = descT U⟩` there and rebuild; all classes use it (`leafR_eq`, `askR_eq`, `gapR_eq`, `leafKR_eq`, `leafPR_eq`, `valPR_eq`), and no theorem changes.
`scratch/Reach.log`: the program reaches none of `descT`, `treeT`, `treeF`, `canonF`, `canonS`, `cov`, `askF`, `leafK`, `leafP`, `valP`; they occur in proofs only.

## Files

Modules: `RoadCrossRootToolTerm` (normal terms, typed terms), `RoadCrossRootTool` (questions, answers, theorems), `RoadCrossRootToolMain` (front end, no theorems).
`Tape.lean` (starts the front end), `tape.sh` (finds the search path with `lake env`, keeps it in `~/.cache/logic-unity-tape-path`, runs `lean --run`, has the clock), `tests/cases.txt` (cases,
expected lines, source of each answer), `tests/run.sh`, `tests/roundtrip.sh`, `tests/*.txt` (tapes, written by `scratch/dump.sh` from the definitions in the modules), `scratch/ToolTerm.lean`, `scratch/Tool.lean`,
`scratch/ToolMain.lean` (sources of the three modules).
