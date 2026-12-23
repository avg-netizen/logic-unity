# CROSS-ROOT: fifth audit of claims against the Lean statements

23 December 2026, Claude (Opus 5.6), subagent. Claim `2026-12-23-0450-claude-opus56-audit-5`. Reading and checking only; no audited text and no Lean module was edited.
Audited, as committed: `2dee967` (product-class), `ba09354` (tree-bound), `e5a7be4` (OpsTab), `1cb9dd2` (UniqFar), `203a12a` and `3900360` (tape tool, Main in three files).
Texts: LOG.md lines 38 to 46, `cross-root/README.md` (what changed since `b055398`), the notes and claim files of product-class, product-table, tree-bound, exposition, tool-3, and `tape-tool/README.md`.
`EXPOSITION.md` was left out as asked. Line numbers are those at `3900360`. **CROSS-ROOT itself stays open.**

## Result

- **92 claims: 72 match, 12 unclear, 8 wrong** (7 points; W5 stands in two texts). They are four sentences about the tape tool's behaviour, one about its answers in the LOG, one about names, and one label of a run. No main theorem is misstated.
- **`answer_means` covers what the tool prints**, with one gap: for `--cover` it needs `look_base` as well (U6). No printed answer about a tape is without a theorem.
- "Decidable", "exactly the ranks", "for every tape", "closed under": all have the theorem they need, with the hypotheses given in the text, except "the least set" (U1), where two small facts had no theorem; they are proved in `scratch/Facts5.lean`.
- **Axioms**: every constant of the 17 audited modules, only `propext`, `Classical.choice`, `Quot.sound` (`scratch/Axioms5.log`).
- 5 sentences are overtaken by later commits (section c).

## (a) Wrong

**W1. tape-tool/README.md:20; the same in `usage`, ToolMain:421**
- Text: `1: a tape is not valid, or the input is not readable.`
- Replace by: `1: a tape is not valid (without --sum, --product, --power), or the input is not readable.` and in the line for 2: `or a tape has no term for --sum, --product, --power (also if it is not valid)`.
- Reason: `two` returns `max 2 (missing a b)`. Run: `tape.sh --sum '(0,1,2)(0,1,2,3)(0,1,2,3,5)' @tests/omega.txt` prints `valid: no` and returns 2. (Or change the program: return `missing a b` if it is 1.)

**W2. tape-tool/README.md:19 and 22; the same in `usage`**
- Text: `0: a rank, a name, a comparison or a written tape was printed.` and `3: something was not decided within the limits and no rank, name, comparison or written tape was printed, ...`
- Replace by: `0: for one tape a rank or a name was printed, for two tapes the comparison or the written tape, for --write the written tape.` and `3: something was not decided within the limits, and what code 0 asks for was not printed, or a covering question was not decided, or one rank has only a term and the other only a name.`
- Reason: for two tapes the rank of one of them does not give 0. Runs: `tape.sh --limit 1 @tests/omega.txt @tests/big.txt` prints `rank: w` and returns 3; `tape.sh @tests/omega.txt @tests/N4.txt` prints `rank: w` and returns 2.

**W3. tape-tool/README.md:86-87**
- Text: `e_x and S_n(…) themselves are accepted only in the normal form in which the tool prints them; otherwise the answer is cannot read the term.`
- Replace by: `The arguments of e_x and S_n(…) are brought to normal form first. Then e_x is accepted if x is below ε₀ or is the index of a well-formed description (first summand at least C, no finite summand), and S_n(p, q, c) if p and q are single expressions and the whole is a well-formed expression; otherwise the answer is cannot read the term. The line "read as" shows the form that was taken.`
- Reason: `epsIx`, `moveIx` get `a.nt.t`, the normal term. Runs: `e_(1 + w)` is read as `e_w`, `e_(3 + 4)` as `e_7`, `S_0(C, C, 1 + w)` as `S_0(C, C, w)`, `e_C` as `C`; `e_(1 + e_0)` is refused.

**W4. LOG.md:46**
- Text: `each time with the answer whether the written tape lies in OrdZ or OrdP.`
- Replace by: `the last two with the answer whether the written tape lies in OrdZ, and if not, whether it lies in OrdP.`
- Reason: `canon` in ToolMain prints the canonical tape only; `written` asks `OrdP` only after a no for `OrdZ`. (The reply has both answers in all cases, `Made`; they are not printed.)

**W5. tape-tool/README.md:70 and tool-3/NOTE.md:9**
- Text: `A tape that is only in OrdP has no name` / `The tapes that are only in OrdP have no name`
- Replace by: `The tool computes no name for a tape that is only in OrdP`
- Reason: names belong to ranks. `mixP` is only in `OrdP`, its rank is C, and C has a name at the epsilon base (`mixP_named` in `scratch/Facts5.lean`). By `ordK_ranks` (ca5bf5c) every rank of `OrdP` is a rank of `OrdK`, so has a name.

**W6. tape-tool/README.md:104**
- Text: `The questions of a case are in the order asked: for each tape the recursive class, shortest tape, OrdZ, ...`
- Replace by: `... for each tape the recursive class (with the shortest tape), OrdZ, ...`
- Reason: `look` answers both in one question; the line `shortest tape` has no time. So case `C`, `1 0`, is class and canonical tape.

**W7. product-table/NOTE.md:10 (and the label in `scratch/M3.lean`)** [computation]
- Text: `9 ms on 20 rows of (seed^2)^(seed^2)`
- Replace by: `9 ms on 20 rows of (seed^2)^(seed^seed)`
- Reason: the tape is `layer 1 (product factorRows factorRows) (layer 1 factorRows factorRows)`, and `layer 1` is the power (`ReadsP.power`).

## (b) Unclear

**U1. LOG.md:40, product-class/NOTE.md:21, header of OpsClass**: `the least set with 0, ω and the attained epsilon numbers closed under sum and power (rankP_least)`
- `rankP_least` proves only that every such set contains the ranks. That the ranks are such a set is `RankP.add`, `RankP.pow`, `rankP_eps`, and for 0 and ω there was no theorem. True: `rankP_is_least` in `scratch/Facts5.lean` states all of it.
- Replace the citation by `(rankP_least; RankP.add, RankP.pow, rankP_eps; 0 and ω: rankP_zero, rankP_omega in audit-5/scratch/Facts5.lean)`, or add `rankP_is_least` to a new module and cite it.

**U2. LOG.md:40**: `the separating tape has the rank of the seed [computation]`
- "The seed" is `RankWidth.seed` of rank ε₀ two paragraphs before (LOG.md:38). Here it is the block `factorRows` of rank C. Replace by `the separating tape has the rank C = coreBound, like stem ++ factorRows`.
- The grade can be [Lean]: `mixP_rank : HasRankRaw mixP coreBound` in `scratch/Facts5.lean`. The same in product-class/NOTE.md, section 4, where `R8.lean` is cited.

**U3. LOG.md:42**: `and with the calls inside these tests at most 216*(rows+3)^10 (litAll_calls)`
- `litAll U` is no counter of the run. It is the sum of `litCost` (the calls in `expoP`, plus one) over the entries of the two final tables. Add: `(a sum over the two final tables; that each entry is computed once is read off the program)`. tree-bound/NOTE.md and `Main.reader_tables` say it right. This is point A9 of the fourth audit again.

**U4. LOG.md:44, header of OpsTab**: `with at most 600*(rows+3)^13 calls, those inside the leaf readings included (expY_calls ...)`
- As U3: `YT.all` is the counter of the reader plus the sum of `leafICost` over the final table, and `leafICost` counts the calls of the literal tests (`expoP`, `litAll`), not the other work of `rdB`. Replace by `its own calls together with the literal-test calls in one leaf reading for each table entry are at most 600*(rows+3)^13`.

**U5. LOG.md:42** `the amount program visits every part of a word once for each base (Co.ev_eq)`; **tree-bound/NOTE.md:9-10** `one visit of every part of C`, `with one such table for each letter`
- `Co.ev_eq` and `letE_eq` state equal results only. The number of visits is read off the program, and holds for the records that `Co.ev` builds: their fields `a`, `f` are functions, and in the case `.mk` both `r.a` and `r.f` are applied, which walk the sums below again (the costly values are kept in `Thunk`). In `letE` the field `cls` makes a new table at each use (`sxD`).
- Replace by `builds one record for every part of a word and each base (read off the program), with equal results (Co.ev_eq)`, and `one table in each reading of a letter or closing`.

**U6. tape-tool/README.md:67**: covering, theorem `answer_means`, case `cover`
- That case speaks of tapes `U`, `V` with `descT U = some D`, `descT V = some E`. `Look.Means` does not contain `descT (P.drop 3) = some D` for the printed tape; `look_base` does. Write `answer_means`, case `cover`, with `look_base`. Better: add this part to `Look.Means`; then the sentence "`answer_means` proves every reply" needs no second theorem.

**U7. tape-tool/README.md:77-78**: not proved: `epsIx`, `moveIx`, `mkIx`, `cnfT`
- `noteT`, `nfNote`, `digT`, `exprT` have no theorem either; `mkIx` is used in the proved reader of `OrdP` and is right there (`descIR_eq`). Replace by `epsIx, moveIx and the functions they use (noteT, nfNote, digT, cnfT, exprT)`.

**U8. tape-tool/README.md:91-92, docstring of `deepen`**: the searches end on valid ranked tapes (`wide_halts`, `inK_halts`, `inP_halts`)
- True for these three. The search for a name (`Tool.name`) has no such theorem; the text does not say so. `nameOf_spec` is about the budget search with `clauseK`, not with `clauseT reader`. Add: `That the search for a name ends on OrdK is not proved for the tool's version.` The docstring of `deepen` still speaks of two searches and lacks `inP_halts`.

**U9. cross-root/README.md:27, docstring of `Main.reader_tables`**: `rdB`: `the quickest so far`
- Measured, not proved, and in a docstring of a Lean theorem without a grade. Add `[computation: on the tapes of tool-3/scratch/probe1.log, probe2.log]`.

**U10. tool-3/NOTE.md:13**: `A6, A11 in Main`
- A11 is the docstring of `ops_canon`, OpsArith:277. It still reads `The results depend only on the canonical tapes, and are canonical where they lie in OrdZ`. Main has no such sentence. Replace by `A6 in Main; A11 (OpsArith:277) is not corrected`.

**U11. claim file of product-table**: `Nothing proved under this claim.`
- The addendum two lines later says the opposite. Replace by `Proved: the block reader with a table (RoadCrossRootOpsTab). Not done: the search on whole tapes.`

**U12. tape-tool/README.md:30, `usage`**: `Without --limit a question runs until it is answered or you stop the program with Ctrl-C.`
- Also without `--limit` it ends at the default memory of 6 GB (case `memory`). Add `or passes the memory (default 6 GB)`.

## (c) Overtaken by later commits (right for their date)

| place | sentence | state now |
|---|---|---|
| LOG:38; exposition/NOTE.md, last lines | not covered: whether the short tapes lie in `OrdZ`; no Lean statement for the 5-row tape of rank ε₀ in `OrdZ` | 8eb4eb0: `seed_joint`, `eps_joint`, `joint_gap` |
| LOG:40; notes and claim of product-class | not known whether `OrdP` has a rank that `OrdK` has not; a class containing both | ca5bf5c: `ordK_ranks` (no such rank), `OrdC` |
| LOG:42; tree-bound/NOTE.md, section 2 | two walks inside a literal test have no known polynomial bound | bfacc94: `navC_steps`, `dloopC_steps`, `totalW_calls` |
| LOG:46; tool-3/NOTE.md | `rowE` is declared twice, so Main and `SameRank`/`SameLex` cannot be imported together (also true of `SameTwo`, `SameShort`) | 6dccdb5: renamed to `rowOrd` |
| cross-root/README.md | the page as a guide to the modules | lacks `OpsTab` (e5a7be4), `UniqBack`, `Fast{Shape,Shift,Tape,Move,Cone,Walk}`, `Ops{Cone,Unique,Names,Meet,New}` |

## (d) All claims

Grades: m match, U unclear, W wrong. Modules as in cross-root/README.md.

| # | text | claim | theorem | grade |
|---|---|---|---|---|
| 1 | LOG:38 | shorter tapes of rank ε_f, f < ω^ω, are outside the class; no hypothesis of validity | `short_not_class` | m |
| 2 | LOG:38 | for m > 0 a valid stable tape of rank ε_(2m), 2m+7 rows, outside the class | `half_not_class` | m |
| 3 | LOG:38 | `RankWidth.seed`, rank ε₀, 5 rows, is outside | `seed_not_class`, `seed_shorter` | m |
| 4 | LOG:38 | `short_outside` spoke of the cones only | `short_outside` | m |
| 5 | LOG:38 | with `Jumps T F`, `Nf t`, `val t < ε_(ω^ω)` every `family T n` reaches the in-place block; so the bound of `family_least` is attained (its rank: `pTape_block`) | `least_reached`, `family_least` | m |
| 6 | LOG:40 | `OrdP` contains `OrdZ`; its leaves | `OrdZ.toP`, `OrdP.block`, `BlkM` | m |
| 7 | LOG:40 | block reader sound on every tape, answers exactly on `BlkM` | `expP_reads`, `expQ_iff` | m |
| 8 | LOG:40 | on valid ranked tapes the search ends and decides | `ordP_ends`, `decOrdP` | m |
| 9 | LOG:40 | the ranks are exactly the values of normal terms (over well-formed descriptions) with attained descriptions | `ordP_ranks`, `otP_ranks` | m |
| 10 | LOG:40 | least set | `rankP_least` | U1 |
| 11 | LOG:40 | comparison | `cmpP_spec` | m |
| 12 | LOG:40 | canonical tape: in the class, same rank, unique, idempotent, equal to `canonZ` on `OrdZ` | `canonP_in`, `_rank`, `_iff`, `_idem`, `_old` | m |
| 13 | LOG:40 | x+y, x·y, x^y without a condition | `sumP_spec`, `mulP_spec`, `powrP_spec` | m |
| 14 | LOG:40 | `OrdP`, `OrdK` incomparable as sets of tapes | `ordP_ordK` | m |
| 15 | LOG:40 | `JointInput WideZ` not inside `OrdP` | `joint_not_ordP` | m |
| 16 | LOG:40 | rank of the separating tape | - | U2 |
| 17 | LOG:42 | `treeB`: described tree with these rows, exactly on the class, description `readD U` | `treeB_spec`, `treeB_iff`, `treeB_desc` | m |
| 18 | LOG:42 | at most 4*(rows+1)^3 literal tests, every tape (the counter `tk`) | `tbsOf_calls` | m |
| 19 | LOG:42 | with the calls inside | `litAll_calls` | U3 |
| 20 | LOG:42 | the builder calls no literal test, marked as read off the text | `bldT` | m |
| 21 | LOG:42 | exponents of products by position | `sxD_eq` | m |
| 22 | LOG:42 | every part once | `Co.ev_eq` | U5 |
| 23 | LOG:42 | the four tools, no hypothesis | `rdB_eq`, `cmpB_eq`, `covB_eq`, `canonB_eq` | m |
| 24 | LOG:42 | times [computation]; they agree with the table of the NOTE | - | m |
| 25 | LOG:44 | `expY U = expQ U` for every tape | `expY_eq` | m |
| 26 | LOG:44 | bound on calls | `expY_calls` | U4 |
| 27 | LOG:44 | the slow part was `descT` [computation]; log `M1.log`, three tapes | - | m |
| 28 | LOG:46 | canonical tape: `canonP`, and `canonZ` on `OrdZ`; not always the shortest | `canon_spec`, `four_short` | m |
| 29 | LOG:46 | sum, product, power; typed rank | `Op.spec`, `write_spec` | m |
| 30 | LOG:46 | each time with the class | - | W4 |
| 31 | LOG:46 | `OrdP` after `OrdK`; yes, no, end of the search | `inP_yes`, `inP_no`, `inP_halts` | m |
| 32 | LOG:46 | every reply has its statement; `more` states nothing | `answer_means` | m |
| 33 | LOG:46 | reader `rdB`; no limit by default; `--limit`, `--memory` | `fastD_eq` | m |
| 34 | LOG:46 | 52 theorems in three files (26, 17, 9), counted | - | m |
| 35 | LOG:46 | 50 cases, 0 failed; 30 ranks typed again [computation]; repeated, section e | - | m |
| 36 | LOG:46 | not proved: text and clock; no comparison between "only `OrdP`" and "only `OrdK`" | - | m |
| 37 | product-class NOTE 1 | `BlkM` closed under `product`, `layer 1`, `ready`; the last two for a non-empty block; `ready` gives x^x | `BlkM`, `ReadsP.self` | m |
| 38 | product-class NOTE 1 | `BlkM` decidable, no hypothesis on ranks | `decBlkM` | m |
| 39 | product-class NOTE 2 | `valP` right on every tape, answers at every large depth on the class | `valP_sound`, `OrdP.found` | m |
| 40 | product-class NOTE 2 | `tapeZ t` is in `OrdP` exactly if `AllAtt t`, for normal t; `allB` decides it | `tapeZ_iffP`, `allB_iff` | m |
| 41 | product-class NOTE 3 | `readR`; the results are their own canonical tapes | `readR_iff`, `readR_eq`, `opsP_canon` | m |
| 42 | product-class NOTE 4 | `mixP` has 9 rows; not in `OrdK` by a kernel run (`decide +kernel`) | `mixP_out` | m |
| 43 | product-class NOTE 4 | `epsT`, `selfT 0` outside; the rank of `epsT` is no rank of `OrdP` | `index_outP`, `epsT_outP`, `selfT_outP` | m |
| 44 | product-class NOTE 4 | ranks below the height; more ranks than `OrdZ` | `rankP_height`, `ordZ_lt_ordP` | m |
| 45 | product-class NOTE 4 | products in place in `OrdK` through the chain cones [computation]; repeated: `endpointQ` true, `gapT` false | - | m |
| 46 | product-class claim | incomparable; what is not known; not covered | as 14, 15 | m |
| 47 | product-table NOTE | from every right table the answer is `expQ U`, and the table stays right | `blkY_spec` | m |
| 48 | product-table NOTE | order of the tests; `rdB` for trees | `roundY`, `leafI` | m |
| 49 | product-table NOTE | times on 10 rows [computation], `M1.log`, `M3.log` | - | m |
| 50 | product-table NOTE | the 20-row tape | - | W7 |
| 51 | product-table claim | what was proved | `expY_eq`, `expY_calls` | U11 |
| 52 | tree-bound NOTE 1 | a level with both tables is `lev`, for all tests | `levE_eq` | m |
| 53 | tree-bound NOTE 2 | `litAll` is the sum of `litCost` over both tables; the counter is read off the program | `litAll` | m |
| 54 | tree-bound NOTE 3 | `inB` decides the class | `inB_iff` | m |
| 55 | tree-bound NOTE 4 | the table: rows, tests, all calls of 9 tapes [computation]; repeated, all 9 equal | - | m |
| 56 | tree-bound NOTE | `treeB = treeOf` is not claimed | - | m |
| 57 | tree-bound claim | the bounds and equal results | as 17, 18, 21, 23 | m |
| 58 | exposition NOTE | the four theorems of `UniqFar` | as 1 to 5 | m |
| 59 | exposition claim | the same | as 1 to 5 | m |
| 60 | tool-3 NOTE | `valPR reader = valP` | `valPR_eq` | m |
| 61 | tool-3 NOTE | tapes only in `OrdP` have no name | `mixP_named` (new) | W5 |
| 62 | tool-3 NOTE | points of the fourth audit | - | U10 |
| 63 | tool-3 NOTE | `slot4` twice does no harm: both are theorems with the same statement, and Main loads | - | m |
| 64 | tool-3 claim | every reply has a theorem; 50 cases | as 32, 35 | m |
| 65 | cross-root README | what Main imports and what not: of the modules named on the page only `Ops{Block,Class,Closed,Place,Ex}` are missing (import lines followed) | - | m |
| 66 | cross-root README | shorter tapes outside the class | `shorter_outside`, `family_eps` | m |
| 67 | cross-root README | the quickest reader | `reader_tables` | U9 |
| 68 | cross-root README | the tree of a tape | `tree_of_tape` | m |
| 69 | cross-root README | ranks of `OrdZ`, tape for every term, canonical tape | `ordZ_rank_set`, `term_written`, `canonZ_sound`, `canonZ_unique` | m |
| 70 | cross-root README | arithmetic on `OrdZ`: tapes for all pairs; the sum stays, product and power not always | `arithmetic`, `arithmetic_in`, `ordZ_lt_ordP` | m |
| 71 | cross-root README | `OrdP`: "closed" means that some tape of the class has the rank | as 6, 13, 14 | m |
| 72 | tool README | exit code 1 | - | W1 |
| 73 | tool README | exit codes 0 and 3 | - | W2 |
| 74 | tool README | time and memory | - | U12 |
| 75 | tool README | the four classes, and the order of the questions | `ordP_ordK`, `ordL_iff` | m |
| 76 | tool README | valid; recursive class yes, no; rank | `look_invalid`, `look_base`, `look_small`, `look_outside` | m |
| 77 | tool README | shortest tape, least among tapes of the class | `look_short` | m |
| 78 | tool README | `OrdZ`, `OrdK`, `OrdP`: yes, no, rank | `wide_yes`, `wide_no`, `inK_yes`, `inK_no`, `inP_yes`, `inP_no` | m |
| 79 | tool README | canonical tape; in the recursive class the value of `canonF` | `canon_spec`, `canon_base` | m |
| 80 | tool README | name of the rank, for tapes of `OrdK` | `name_sound`, `Named.sound` | m |
| 81 | tool README | comparison from terms and from names | `order_lt`, `_eq`, `_gt`, `names_lt`, `_eq`, `_gt` | m |
| 82 | tool README | sum, product, power, typed term, and "no tape of the class has this rank" | `Op.spec`, `write_spec`, `Made` | m |
| 83 | tool README | covering | `answer_means` with `look_base` | U6 |
| 84 | tool README | tapes only in `OrdP` have no name | - | W5 |
| 85 | tool README | canonical and shortest: equal ranks, equal tapes | `canonZ_iff`, `canonP_iff`, `same_short`, `four_short` | m |
| 86 | tool README | what is not proved | - | U7 |
| 87 | tool README | `S_n(p, q, c)` and `e_x` as values | `Expr.val`, `Desc.rank`, `pureD_rank` | m |
| 88 | tool README | what `--write` accepts | `epsIx`, `moveIx` | W3 |
| 89 | tool README | end of the searches | `wide_halts`, `inK_halts`, `inP_halts` | U8 |
| 90 | tool README | long tapes: rows and times agree with `tests.log`, `long.log` [computation] | - | m |
| 91 | tool README | order of the questions in the table | - | W6 |
| 92 | tool README | one place for the reader; `Reach.log` | `leafR_eq`, `askR_eq`, `gapR_eq`, `leafKR_eq`, `leafPR_eq`, `valPR_eq` | m |

## (e) What was run

- `scratch/Axioms5.lean` (log): axioms of every constant in the 17 modules, read from the official build, then `#print axioms` of 49 main theorems.
- `scratch/Facts5.lean` (log): `rankP_zero`, `rankP_omega`, `rankP_is_least`, `mixP_rank`, `mixP_named`; EXIT 0, the three allowed axioms. Not in the library.
- `scratch/Probe5.lean` (log): numbers of rows, tests and calls for the table of tree-bound, and the place of three products in `OrdK`. Times were about twice those of the NOTE, on a busier machine.
- `tests/run.sh`: 50 cases, 0 failed, 276 s. `tests/roundtrip.sh`: 30 ranks, 0 different (`scratch/tool-tests.log`). The runs named in W1 to W3 were made with the committed `tape.sh`.

## Not checked

- Proofs were not read; the compiled modules and the axiom lists stand for them. Definitions read: those of the audited modules, `Att`, `InZ`, `RankIn`, `Desc.rank`, `Desc.Ok`, `Expr.val`, `powerLimit`.
- The 40 older theorems of Main and the rows of `cross-root/README.md` that did not change since `b055398` rest on the earlier audits.
- Times in milliseconds and the runs R3 to R7 of product-class were compared with their logs or not at all, not repeated. The sentence of product-class on `RestK` was not looked into (blocked list).
- The work after `3900360` was read only for section c.

Corrections made on 23 December: `../audit-5-fixes/NOTE.md`.
