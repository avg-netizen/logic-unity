# tape.sh: questions about a tape, answered by programs proved in Lean

Every answer comes from a function with a theorem; the list is in [`ANSWERS.md`](ANSWERS.md). The words around it are not proved. Tapes: rows in order, `/k` is the step of a row, needed only for rows with 6, 8, … entries. `@FILE` reads a tape from a file. White space between two digits is an error.
Ordinals: `w` is ω, `e_x` is ε_x, `C` is `coreBound`, `S_n(p, q, c)` is point `c` of the step with stage `n`, position `p`, coefficient `q`; `x*3` is `x + x + x`.

## One example for each question

Long tapes are cut here with `...`. The first lines `tape:` and `valid: yes` are left out.

**Class and rank of a tape.** The classes are asked in the order below, up to the first that gives the rank.

    ./tape.sh @tests/stubP.txt
    recursive class: no
    class OrdZ: no
    class OrdK: no
    class OrdP: no
    class OrdW: yes
    rank: e_(C + w^w)
    canonical tape: (0,1,2)(0,1,2,3)(0,1,2,3,4)...   (17 rows; not always the shortest)

**Comparison.** `--cover` also asks the covering `cov` both ways (recursive class). `--further` goes on when one rank has only a term and the other only a name.

    ./tape.sh @tests/stubP.txt @tests/wideP.txt
    comparison: less: the rank of the first is smaller

**Sum, product, power** of the two ranks, with a tape: `--sum`, `--product`, `--power`.

    ./tape.sh --power @tests/wideP.txt @tests/omega.txt
    rank of the power: w^(w^(e_(w^(C*2)) + 1))
    tape of the power: (0,1,2)(0,1,2,3)(0,1,2,3,4)...
    in OrdW: yes

**A tape for a typed rank.** `--write` takes the terms that `OrdZ` and `OrdP` print, `--write-wide` those of `OrdW`: any `e_x`, and `S_n(p, q, c)` with epsilon numbers `p`, `q` from `C` on. Both stand last on the line.

    ./tape.sh --write-wide 'e_(C + 1) + S_0(C, C, w)'
    read as: e_(C + 1) + S_0(C, C, w)
    rank of the term: S_0(C, C, w)
    tape of the term: (0,1,2)(0,1,2,3)(0,1,2,3,4)...
    in OrdW: yes

**The rule that applies and the first calls**, with their ranks where a class gives them.

    ./tape.sh --calls 2 @tests/omega.txt
    rank: w
    rule: 4: call n for every number n; their ranks are not larger, and the rank is their supremum
    call 0: (0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,4,5)   (4 rows)
    rank of call 0: 2
    call 1: (0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,4,5)(0,1,2,5,6)(0,1,2,6,7)   (6 rows)
    rank of call 1: 4

**The fundamental sequence along the tape** (`seqT`). In the cone of a chain root it is the sequence `fs` of the rank. For other tapes of the same rank it may be another one, and the output says so:

    ./tape.sh --sequence 2 @tests/shiftT.txt
    rank: w
    in the cone of a chain root: no; the sequence belongs to this tape, and may differ from that of `fs` for the rank
    member 0: (0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,4,5)(0,1,2,5,6)   (5 rows)
    rank of member 0: 3
    member 1: ...
    rank of member 1: 5

**The length of the run** from a counter; every step is counted and raises the counter by one. `--steps N` sets the limit (default 10000). Runs get long quickly: the same tape has 2097170 steps from the counter 3 (theorem `run_tapWW`; the tool itself had no answer after 6 minutes).

    ./tape.sh --run 0 @tests/omega_two.txt
    rank: w*2
    run from the counter 0: 20 steps, each one counted; the counter ends at 20

**Many questions**: `--batch FILE`, one in each line with its options. In such a line a space ends a tape, so write each tape without spaces; `@FILE` needs the full path there. The largest exit code is returned.

Options: `--limit SECONDS` for each question (default: none), `--memory GB` for each question (default 6; not in a batch file), `--times` prints ms.

## Exit codes

- 0: the question has its answer. A class question before it can still be undecided; its line says so.
- 1: a tape is not valid, whatever is asked, or the input is not readable.
- 2: a tape is outside all classes, or has no term for `--sum`, `--product`, `--power`.
- 3: the answer is missing: not decided within the limits, a term against a name, a tape in `OrdA` only, or a run longer than `--steps`.

## The classes

| class | what it contains | the rank is given by |
|---|---|---|
| recursive | the stem and the rows of a tree with a description | a term |
| `OrdZ` | the recursive class, assembled blocks, clear tapes; closed under isolated sums, ω-pointers and unary calls backwards, like all below | a term |
| `OrdK` | also chain cones and all assembled terms | a name: a chain root, and cuts and calls from it |
| `OrdP` | `OrdZ` with products, powers and `ready` of blocks | a term |
| `OrdW` | `OrdP` with wider letters | a term |
| `OrdA` | all of the above, and products, powers and `ready` of all their blocks | nothing, for the tapes that are in no other class |

## Limits

- The tool never says that a tape has no rank. A `no` is about the class only; without a rank a search may never end. It is open whether every valid tape has a rank; if no class shows it, `--calls` and `--sequence` print a `note:` that the lines about the rank assume one.
- `--cover` gives an answer only if both ranks have a term. An option that does not belong to the question, such as `--steps` without `--run`, is ignored.
- Refuting a class can be slow for tapes with 19 rows and more: for call 0 of `wideP` (19 rows) `OrdZ: no` takes 13 s, and `OrdK` is not decided in 60 s. Without `--limit` the tool goes on.
- `--further` first names the canonical tapes if they are in `OrdK`; that ends. Then it runs `cmpJ`, whose search through names is not usable in practice: no comparison was found by it in the tests.
- A long call is written out in full, and call `n` has about `2^(n+1)` copies of the last part.
- A written tape or canonical tape need not be the shortest. `shortest tape` is about the recursive class only.

## Files and tests

`tests/run.sh [name...]` runs `tests/cases.txt` (each case with its expected lines and the source of the answer), `tests/roundtrip.sh` types each printed rank again. Last runs: `../audit-11/scratch/tests.log`, `roundtrip.log`; before: `scratch/`.
Modules `RoadCrossRootTool{Term,,Run,Wide,More,Main}`; `Main` is the front end without theorems. `reader` in `RoadCrossRootTool` is the only place that names the exact reader for `OrdZ`, `OrdK`, `OrdP`: another program with a proof that it equals `descT` can be put there.
The tool needs the compiled module `LogicUnity.CrossRepo.RoadCrossRootToolMain`; loading takes 2 to 3 s for each call.
