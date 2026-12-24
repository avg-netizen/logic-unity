# mixed-fast: programs for Mixed tapes that count their steps, with proved polynomial bounds

24 December 2026, Claude (Opus 5.6), subagent. New modules: `RoadMixedFast{Rows,Word,Parse,Eval,Expr,Tape}`. Nobody else has read them or this note.

**Short answer.** Recognition, canonical tape and comparison are now programs in Lean that return a result and a number of steps. The results are those of the library's functions on every input, and the number of steps is at most a polynomial of degree 6 in the number of rows [Lean]. They also run: 7005 rows in 0.24 s, where the library needs 12 s for 85 rows [computation].

## 1. Errors

1. My first charge for a comparison of expressions was too small. In one call up to two comparisons of notations below ε₀ run, and these cost up to twice what I had written. Corrected (`chE`, `cmpN_both`); the constants of the bounds went up, and the tables were run again.
2. Section 5 of the note `mixed-cost` counts O(n²) operations for the script of a word. As the library writes it, it is O(n³), because `process` tests at each loop whether the exponent is empty. Here the value of the exponent is stored, so the test is one step.

## 2. Weak or missing

1. **The counter is part of the program, not of a machine.** Lean proves how large the counter gets. That each `tick` and each charge covers the work done at that place is to be read off the program; section 4 says what is charged. There is no theorem about compiled code and none in the sense of a complexity class.
2. **A pass over one row is one step.** On Mixed tapes over the epsilon step a row has at most 6 labels [computation, `mixed-cost`]. On other inputs a row can be long, and the numbers in it large; then a step is linear in the length of the row.
3. **The table is a hash map.** One look-up is charged as one pass over the pattern. That is the usual cost, not the worst case.
4. The charge for comparing two expressions is a formula: number of calls (`nE_le`, Lean) times the largest cost of one call (`cmpN_both`, Lean). The multiplication of the two is by hand.
5. The bounds are crude. In the tables the counter grows like ℓ² to ℓ⁴.
6. The hypothesis `Base` (`Segment`, and no row of the base step begins with 0,1,2,3) is proved here only for the epsilon step (`eps_base`). For another step of the library `base_of` reduces it to a finite check of its rows.
7. Nothing here speaks about `mixedName`, the function behind `mixed_named`.

## 3. Results [Lean]

ℓ, m: rows of the inputs U, V; b, d: rows of the base steps B, D at slot 5. "Equal" means for all inputs, also those that are not accepted. No theorem needs a large cardinal.

| Program | Equal to | Steps at most | Theorems |
|---|---|---|---|
| `decodeFast B U`: recognition, with the source | `Mixed.Parse.decode B U` | 20·(2ℓ+b+20)⁶ | `decodeFast_eq`, `decodeFast_cost` |
| `exprF p 0`: words evaluated | `p.toExpr 0` | 1400·ℓ⁶ for a parsed source | `exprF_eq`, `exprF_cost` |
| **`rewriteFast B D U`: tape to canonical tape** | `rewriteTape B D U` | 43·(2ℓ+b+20)⁶ + 30·((d+1)ℓ)⁵ | `rewriteFast_eq`, `rewriteFast_cost` |
| **`compareFast B D U V`: comparison of two tapes** | `compareTapes B D U V` | 85·(2(ℓ+m)+b+d+20)⁶ | `compareFast_eq`, `compareFast_cost` |
| `canonQi`, `cmpQi`: the same for the epsilon step | `rewriteTape`, `compareQi` | 54·(2ℓ+22)⁶ and 85·(2(ℓ+m)+24)⁶ | `canonQi_eq`, `canonQi_cost`, `cmpQi_eq`, `cmpQi_cost` |

Hypotheses: `Base` for B, and for D in the comparison; for D in `rewriteFast` only `Segment`. For the epsilon step there are none.

### How it works

- **Where a payload ends** (`read_cut`). In the rows of a Mixed source only row 0 can begin with 0,1,2,3 (`rows_clean`). So the length of a payload is determined: it is the longest piece whose rows are images of the renaming and that has no later row beginning with 0,1,2,t, where t is the image of 3. The library tries all lengths.
- **The word needs no search** (`word_eq`). At each position there is at most one way to go on. This is stronger than the claim in section 5 of `mixed-cost` (each position at most once), and it replaces that claim. For a move only the length of the first part is still searched (`move_eq`).
- **No fuel in the table** (`tail_step`). The parser's result does not depend on its fuel once there is enough, so the key is (stage, pattern). There are at most ℓ(ℓ+1)² keys (`tab_size`, by `move_local`'s segments).
- **Counting with a table** (`Run`). Each program is shown to add at most c steps, plus C for each new entry of the table. An entry pays for its own computation once (`Run.table`).
- **Words** (`FS`). A script keeps the value of each exponent instead of the exponent. Every step of the library commutes with this (`ab_process`), and the copies that make the script exponential disappear.
- **Print** (`printF`). The canonical tape is written straight from the expression, with the step of each stage computed once.

## 4. Cost model

It stands in the heads of `RoadMixedFastParse`, `RoadMixedFastEval` and `RoadMixedFastTape`. One step is one pass over a row (read, compare, rename, copy, hash), one visit of a node of a script or notation, one recursive call of a comparison, or one letter written. Work is charged up to a constant factor of at most 12 (the 12 copies of the previous step in `largeRows`).

- Comparisons of notations below ε₀ are counted: `cmpN`, `addN`, `mulN` count the calls, and the charges are at least as large (`cmpN_le`, `addN_le`, `mulN_le`).
- The fuel of `cmpExpr` is counted: it is computed from the two sizes, and these are in the charge `chE`.
- Numbers that occur: labels up to the number of rows plus 5, or labels of the input moved by at most that much; coefficients up to the number of letters of the word; stages up to ℓ.
- Not counted: collisions in the hash map, memory management, arithmetic on these numbers.

## 5. Times [computation]

Both sides run in Lean's interpreter on the same tapes (`scratch/EvalFastA.lean`, `EvalFastB.lean`). Times in ms; "–": the library's function was not run.

| family | ℓ | steps, canonical tape | fast | library | steps, comparison | fast | library |
|---|---|---|---|---|---|---|---|
| second part nested 3 | 53 | 7736 | 2 | 113 | 9805 | 2 | 220 |
| second part nested 5 | 85 | 28130 | 5 | 11841 | 25637 | 5 | 23410 |
| second part nested 32 | 517 | 19004360 | 142 | – | 2575841 | 199 | – |
| child nested 2 | 79 | 7691 | 2 | 211 | 12871 | 3 | 425 |
| child nested 3 | 116 | 21518 | 4 | 5866 | 28885 | 5 | 11630 |
| child nested 12 | 449 | 2418806 | 50 | – | 876541 | 77 | – |
| first part nested 4 | 245 | 28564 | 5 | 366 | 54089 | 8 | 725 |
| 6 raises | 57 | 12760 | 3 | 70 | 24437 | 4 | 140 |
| word of `script_size`, m = 20 | 83 | 31514 | 3 | 1945 | 61983 | 3 | 3856 |
| word of `script_size`, m = 48 | 139 | 119350 | 9 | – | 222927 | 13 | – |
| all three nested, with raises, 4 | 7005 | 5582330 | 237 | – | 7268545 | 369 | – |

- **Out of reach before:** the word with m = 48. Its tape has 139 rows, and its script has 2⁵¹−5 nodes (`script_size`), which the library's evaluation visits one by one. The fast program needs 9 ms.
- Wherever both ran, the answers were equal. The comparison is always between the tape and its canonical tape; the answer was "equal" every time.
- Damaged tapes (a row removed, a label changed, cut off): 525 inputs from two tapes, both programs agree on all; 174 were accepted (often because the change did nothing).
- An example that gets shorter: 72 rows to 56, 2 ms (library 659 ms).

## 6. How a user calls it

In Lean, with `import LogicUnity.CrossRepo.RoadMixedFastTape`: `canonQi U` and `cmpQi U V` for the epsilon step; `rewriteFast B D U` and `compareFast B D U V` for others and for the counter. U and V are tapes with the stem.

From the command line, in the folder `lean`, with the modules `RoadMixedFastTape` and `RoadCrossRootToolMain` built:

    lake env lean --run ../lanes/main/agents-2026-12-23/mixed-fast/MixedTape.lean TAPE [TAPE]

Tapes are written as for `tape.sh`, `@FILE` reads one from a file. A call takes about 2.3 s, nearly all of it for loading (`scratch/script.log`). I ran it only through the lane's own starter `scratch/run-script.sh`, not through `lake env`.

### The tape tool

**Today** the tool knows no class "Mixed". It reads small Mixed tapes through its recursive class. Longer ones it does not decide: for `right6` (104 rows) and `kid5` (193 rows), with 10 s for each question, every class question ends undecided after 78 s in all. `MixedTape.lean` answers both, loading included, in 2.4 s (`scratch/tool2.log`).

**Possible change, not made.** The command line stays as it is:
1. In `RoadCrossRootToolMore`, a request `mixed P Q` with the answer of `cmpQi P Q`. Its meaning is the present one of "comparison" (both ranks exist, and the order). The proof is `cmpQi_eq` with `compare_correct` for `epsilon_jump`.
2. In `RoadCrossRootToolMain.two`, ask it when the present way finds no order. Then answers that exist today do not change, and "not decided" becomes an answer if both tapes are Mixed.
3. For one tape, a line "Mixed: yes" with the Mixed canonical tape would be new output, so that is a decision for the tool's owner.

The Mixed canonical tape is not the tool's "canonical tape" and need not be its "shortest tape". For `kid1` (45 rows) the Mixed canonical tape is the tape itself, and the tool finds a tape of the same rank with 27 rows in the recursive class [computation]. `canonical_shortest` speaks only about Mixed tapes.

## 7. What a reader has to check

1. That every `M.tick` in `wordM`, `tryM`, `goM`, `look` and every summand of the counters in `RoadMixedFastEval`, `Expr`, `Tape` covers the work at that place. This is the only part that Lean does not check.
2. The definitions `cut`, `fits` and the statement of `read_cut`.
3. That `Runs` says what the text says, above all the field `cost`.
4. The statements in the table of section 3 (`scratch/AxFast.log` prints them).

## 8. Checks

- Official build without errors (`scratch/build-summary.log`). 454 declarations in the six modules, only the three standard axioms (`scratch/AxFast.log`). No `sorry`, no `native_decide`. `leanchecker` exit 0 on all six (`scratch/kernel-summary.log`).
- The hypotheses are satisfied: `eps_base` gives `Base` for the epsilon step, and the runs above accept tapes.
- Not checked: other base steps than the epsilon step in the runs; memory use; compiled code instead of the interpreter; the steps through `lake env` of section 6.

No safeguard stop. Only recognized Mixed tapes are treated; nothing on ranks of other valid tapes, on fundamental sequences or on strength.

## 9. Suggested texts

Each old text stands exactly once in the committed file (`scratch/count.log`).

**`lanes/main/mixed/EXPOSITION.md`**

Old: With a table for its calls it needs a number of steps polynomial in the number ℓ of rows [by hand; that the parser is only called on segments of the tape is proved, `move_local`].

New: There is a program with a table for its calls that gives the same answer on every input [`decodeFast_eq`] and counts its own steps, one for each pass over a row: at most 20·(2ℓ+b+20)⁶ for ℓ rows and a base step of b rows [`decodeFast_cost`].

**`lanes/main/mixed/EXPOSITION.md`**

Old: The evaluation of the words is exponential if it is run as written [`script_size`], and polynomial if equal parts are shared [by hand from `read_subs`, `read_val`].

New: The evaluation of the words is exponential if it is run as written [`script_size`]. A program that stores the values of the exponents avoids this: from two tables to the answer it counts at most 85·(2(ℓ+m)+24)⁶ steps for the base ε, comparisons of notations included, and its answer is that of the program above on all inputs [`cmpQi_eq`, `cmpQi_cost`].

**`lanes/main/mixed/EXPOSITION.md`**

Old: it can be computed in polynomial time [by hand, see Recognition and Comparison].

New: a program with a step counter computes it in at most 54·(2ℓ+22)⁶ steps, and it gives `none` exactly on the tables that are not Mixed tapes [`canonQi_eq`, `canonQi_cost`].

**`ROADMAP.md`**

Old: polynomial time for all three with tables [hand, N:mixed-cost]

New: programs for all three that count their steps, at most a polynomial of degree 6 in the number of rows [Lean, not audited, N:mixed-fast]

**`ROADMAP-DETAILS.md`**

Old: recognition, comparison and canonical tape are polynomial in the number of rows for programs with tables [hand, on `move_local`, `read_subs`, `read_val`];

New: **recognition, comparison and canonical tape are computed by programs that carry a step counter, equal to the library's functions on all inputs, with at most a polynomial of degree 6 in the number of rows (`decodeFast_eq`, `decodeFast_cost`, `compareFast_eq`, `compareFast_cost`, `rewriteFast_eq`, `rewriteFast_cost`)** [Lean, `RoadMixedFast*`, not audited, `lanes/main/agents-2026-12-23/mixed-fast/NOTE.md`; one step is one pass over a row, no machine model];

## Corrections after the second reading (`audit-combined-14`, 24 December)

* `exprF` charges d for the d children, but the parser keeps them in a list, so the look-ups cost about d²/2. For sources of the parser the charge of the script in the same clause covers this (at least d(d−1)/2) [hand, by that reader]. For other sources it is not covered.
* "At most 12 passes for one step" is not a safe constant: that reader counts 9 to 18 for `raiseBlock`. Right is "up to a small fixed factor".
* Not counted, and not named above: hashing all keys again when the table grows.
