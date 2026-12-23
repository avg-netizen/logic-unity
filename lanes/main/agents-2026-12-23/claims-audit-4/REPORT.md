# CROSS-ROOT: fourth audit of claims against the Lean statements

23 December 2026, Claude (Opus 5.6), subagent. Claim `2026-12-23-0410-claude-opus56-claims-audit-4`. Reading and checking only, no new mathematics. No other note and no Lean module
was edited. Audited, each in its committed version: `187459a` (renames), `8121bc2` (shortest-beyond), `c93b0c8` (tool-2, Main with 40 theorems), `bda8af1` (tree-reader), `5fdb5db` (class-ops),
`b055398` (expo-table); LOG.md and `cross-root/README.md` as of `b055398`; the corrections of the third audit in `a185a21` and `c93b0c8`.

## Result

- **92 claims** (a claim is one statement of a text with its theorem or theorems): **79 match, 13 are wrong or unclear** (section a). Three are wrong (A1 to A3: an exit code, a sentence about imports, a
  time), ten are unclear (A4 to A13). No cited theorem is missing. None of the entries makes a main result false; A5, A6, A8, A9 say more than the cited theorem states.
- **7 sentences are overtaken** (section b).
- **The strongest claims are not true for a trivial reason** (section c). The short tapes of `half_nat` are valid, stable and have the rank; the module proves "outside every chain cone" only. That they are also
  outside the recursive class is true: proved in `scratch/Sat4.lean`.
- **The corrections of the third audit are in place and right**, except that the exit code 0 has a second case (A1) (section d).
- **The tape tool:** no printed answer about a tape lacks a theorem (section e). **`187459a` changed names only** (section f).
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound` (section f).


## (a) Wrong and unclear claims

`Module:line` is the line in `lean/LogicUnity/CrossRepo/RoadCrossRoot<Module>.lean`.

**A1, wrong** (`larger` ToolMain:161, `run` ToolMain:277, `usage` ToolMain:255)
- Text (tape-tool/README.md:14, at `c93b0c8`): Exit codes: 0 every question that was asked has an answer, with a rank, a name or a comparison;
- Replace by: Exit codes: 0 a rank, a name or a comparison was printed (a class question before it can still be undecided; its line says so);
- Reason: `larger` goes on to `OrdK` when `OrdZ` was not decided, and `larger` is also called when the recursive class was not decided; a later yes gives the code 0. Run: `tape.sh --limit 1 --times @epsT.txt` prints `class OrdZ: not decided within the limit of 1 s`, then `class OrdK: yes`, a name, and returns 0. The same fault is in `usage` ("0 all questions asked were answered, with a rank, a name or a comparison"). The words for code 3, "something was not decided within the limit", need "and no rank, name or comparison was printed, or a covering question was not decided". The covering part of A3 of the third audit is repaired.

**A2, wrong** (`shortest_in_class` Main:70, `family_least` UniqNear:86, `half_nat` UniqHalf:148)
- Text (lanes/main/cross-root/README.md:3, at `b055398`):

```
it imports the modules listed here together and
restates 40 of their theorems
```

- Replace by:

```
it imports the modules listed here together, except `UniqNear`, `UniqHalf` and the tool, and
restates 40 of their theorems
```

- Reason: By the import lines at `c93b0c8` (all imports followed), Main reaches every module named on the page but these two; the row that names them was added in the same commit. Importing them too is possible: `Axioms4.lean` does it.

**A3, wrong** (`look_outside` Tool:272)
- Text (tape-tool/README.md:70, at `c93b0c8`): A "no" takes 0.03 to 1 s up to 18 rows
- Replace by: A "no" takes 1 ms to 1 s up to 18 rows
- Reason: [computation] In the table of the same page and in `tests.log` the first question of `T3`, `T4`, `N4` (all "no") took 1 ms.

**A4, unclear** (`again_rank` UniqHalf:71)
- Text (lanes/main/cross-root/LOG.md:28, at `b055398`): one row can replace the second of two equal adjacent sections at the end of a valid stable tape without changing the rank (`again_rank`)
- Replace by: if a valid stable tape `H ++ B` with at least two rows in `H` and a non-empty `B` is followed by a second copy of `B` with its labels shifted by `|B|`, one row can replace the copy, and the rank stays the same (`again_rank`)
- Reason: The copy is `liftAt (|H|+1) |B| B`, not `B` itself, and the theorem assumes `Valid (H++B)`, `Stable (H++B)`, `2 ≤ |H|`, `0 < |B|`. The tape that must be valid and stable is the one without the copy. The NOTE has all this.

**A5, unclear** (`family_eps` UniqNear:95, `family_least` UniqNear:86, `place_class` UniqNear:61)
- Text (lanes/main/cross-root/LOG.md:28, at `b055398`): So the class length is least in these cones at every `ε_f`, `f < ω^ω` (`family_eps`).
- Replace by: So at every `ε_f`, `f < ω^ω`, no tape in these cones is shorter than the tape of the class (`family_eps`).
- Reason: `family_eps` and `family_least` are lower bounds. That the bound is reached in the cone is not in any statement, only inside the proof of `cone_floor`. It is true: `least_reached` in `scratch/Sat4.lean` proves that `stem ++ pTape t` itself is reached from `family T n`. The NOTE ("is shortest among all tapes", "the class length is this minimum") and the docstring of `family_least` have the same form; with `least_reached` added to UniqNear all of them would be right as they stand. Whether the tape `tapeS (.low f)` lies in the cone is not stated and not checked.

**A6, unclear** (`half_nat` UniqHalf:148, `seed_shorter` UniqHalf:171, `short_outside` UniqHalf:186, `canonS_shortest` UniqSrc:127)
- Text (lanes/main/cross-root/README.md:26, at `b055398`): `UniqHalf` (`half_nat`, `seed_shorter`): yes, for some ranks.
- Replace by: `UniqHalf` (`half_nat`, `seed_shorter`), with `canonS_shortest`: yes, for some ranks. A tape of the class cannot be shorter than the value of `canonS`.
- Reason: No theorem of UniqHalf says that the short tapes are outside the recursive class; `short_outside` says only that no `family T n` reaches them. It is true: `short_not_class` in `scratch/Sat4.lean` proves `¬ TreeIn P` for every tape `P` of rank `ε_f`, `f < ω^ω`, with fewer rows than `stem ++ tapeS (.low f)`; `half_not_class`, `seed_not_class` are the two cases. Best repair: add `short_not_class` to UniqHalf and cite it here, in the LOG paragraph of 03:05, in the NOTE, in the README of the tool and in the docstring of `shortest_in_class`.

**A7, unclear** (`family_least` UniqNear:86, `family_eps` UniqNear:95)
- Text (lanes/main/cross-root/README.md:26, at `b055398`): `UniqNear` (`family_least`): not inside the cones of the chains, for ranks `ω^(val t)` with `val t < ε_(ω^ω)`.
- Replace by: `UniqNear` (`family_eps`): not inside the cones of the chains, for ranks `ε_f`, `f < ω^ω`.
- Reason: `family_least` compares with the in-place block `stem ++ pTape t`, not with a tape of the class. The comparison with the class is `family_eps`. For the other ranks `ω^(val t)` the class has no tape, since all its ranks are epsilon numbers.

**A8, unclear** (`treeOf_calls` WqoMkt:289, `botT` WqoClass:34, `lev` WqoClass:37)
- Text (lanes/main/cross-root/LOG.md:32, at `b055398`): On every tape the table needs at most `2*(rows+1)^3` levels, with one call of the literal test in each (`treeOf_calls`)
- Replace by: On every tape the table needs at most `2*(rows+1)^3` levels (`treeOf_calls`); each level calls the literal test once [hand, by the definition of `lev`]
- Reason: The theorem bounds the counter of `tabOf`, which `fill` raises by one for each level. That a level calls the literal test once is read off `lev` and `botT`; no counter for these calls exists. It is right by reading. The stage that builds the tree calls the literal test again, once for each counted node ([hand] in the NOTE); the LOG does not say so. The NOTE and the docstring of `treeOf_calls` also give the second half without a grade.

**A9, unclear** (`totalE_calls` FastAll:342, `totalE` FastAll:326, `leafCost` FastAll:323)
- Text (lanes/main/cross-root/LOG.md:36, at `b055398`): and all its calls, those of the leaf readings included, are at most `508805*(rows+3)^21` (`totalE_calls`)
- Replace by: and its own calls together with the calls of `expo` in one leaf reading for each entry of the tables of tapes and blocks are at most `508805*(rows+3)^21` (`totalE_calls`); that the program reads a leaf once for each entry is read off the text [hand]
- Reason: `totalE U` is not a counter of the run. It is `Mem.tk` plus, afterwards, `leafCost` summed over the two final tables. The NOTE says this; the LOG and the docstring ("a polynomial bound on all calls") do not. `describe`, `srcG`, `pureAlt`, the navigator and the loops are not counted.

**A10, unclear** (`Look` Tool:152, `larger` ToolMain:161, `look_small` Tool:213)
- Text (lanes/main/cross-root/LOG.md:30, at `b055398`): and after a "no" or a time limit asks `OrdZ` (rank as a term) and then `OrdK` (rank as a name, `name_sound`)
- Replace by: and after a "no" or a time limit asks `OrdZ` (rank as a term) and then `OrdK` (rank as a name, `name_sound`), except for tapes that `noteFor` reads, whose rank below ε₀ it prints at once
- Reason: For `Look.small` the tool prints `recursive class: no` and the rank, and asks no further class (cases `base`, `three`, `omega`).

**A11, unclear** (`ops_canon` OpsArith:278)
- Text (lean/LogicUnity/CrossRepo/RoadCrossRootOpsArith.lean:277, at `5fdb5db`): /-- The results depend only on the canonical tapes, and are canonical where they lie in `OrdZ`. -/
- Replace by: /-- The results are their own canonical tapes where they lie in `OrdZ`. -/
- Reason: The first half is true (the results are written from the terms of the ranks) but not in the statement. The NOTE has the right form.

**A12, unclear** (`mul_rank_iff` OpsArith:288, `Ix` OpsTerm:40, `vl` OpsTerm:80)
- Text (class-ops/NOTE.md:15, at `5fdb5db`): ε·ε and ε·ω^ω are not ranks of `OrdZ` for an epsilon number ε ≥ `powerLimit`, although they are values of terms.
- Replace by: ε·ε and ε·ω^ω are not ranks of `OrdZ` for an epsilon number ε ≥ `powerLimit`; if ε is the rank of a well-formed description, they are values of terms.
- Reason: The letters of the terms are well-formed descriptions, so an epsilon number that is no `D.rank` has no term.

**A13, unclear** (`gap_unbounded` UniqHalf:177)
- Text (shortest-beyond/NOTE.md:38, at `8121bc2`): - `gen_t3.txt`: 6 rows over the stem: 216 read, 35338 not.
- Replace by: - `gen_t3.txt`: tapes with 6 rows that extend the stem: 216 read, 35338 not.
- Reason: [computation] The program takes 3 rows after the 3 rows of the stem; "over the stem" can be read as 6 more rows.

## (b) Sentences overtaken by later commits

Each was right for its date.

| # | place | sentence | state now |
|---|---|---|---|
| S1 | LOG 01:54 | has two statements (`ordZ_decided`, `ordK_decided`) that only say that the programs `decRankedZ` and `decOrdK` exist | Right for `eede9dd`. Since `c93b0c8` Main has 40 theorems and statements about the searches instead; the paragraph of 03:20 says so. |
| S2 | LOG 01:54 | Not imported: modules not committed at that time (`Tool`, `Fast*`). | Main imports `Fast*` since `c93b0c8`; still not `Tool`, `UniqNear`, `UniqHalf`, `Ops*`, `WqoMkw`, `WqoAsk`, `WqoMkt`, `FastExpo`, `FastLeafs`, `FastAll`. |
| S3 | LOG 02:35 | and its part `expo` doubles about every 6 rows on repeated copies of `mixT` [computation] | The cause was `rootFor` (paragraph of `b055398`). A note at this sentence would help. |
| S4 | LOG 02:35 | Open: `expo` with a table; a quick choice of a tree on positive tapes. | Both done: `expoT` (`b055398`) and `treeOf` (`bda8af1`). |
| S5 | LOG 02:39 | Not covered: a bound on the work, feasible exact tests for literal leaves and small blocks. | `treeOf_calls` bounds the levels; `smM0`, `lfM0` are exact and faster in all runs of the NOTE of tree-reader. A bound on the work is still missing. |
| S6 | NOTE of tree-reader, section 3 | one call of `leafQ` or `smallQ` runs `expo`, which is the target of another agent. | `leafE`, `blockE` are equal to them with a bound on calls (`expoP_calls`); `treeOf` itself still uses `leafQ`, `smallQ`. |
| S7 | cross-root/README, recursive class | `FastRead` (`readD`, `readD_eq`), with a bound on its calls, not on its time (`readD_calls`) | Add `FastAll` (`readD'`). The page also lacks `treeOf` (WqoMkt) and, for the joint class, `canonZ`, `ordZ_ranks` and the arithmetic (Ops). |

## (c) The definitions behind the strongest claims

`Sat4.lean` is `scratch/Sat4.lean`; it compiles against the official build, with the three allowed axioms.

**`ordZ_ranks`** (OpsTape). `Ix` is a description `D` with `D.Ok`. A term of `Te Ix` is a sum of ω^e and `D.rank`; `Nz` is the normal form (exponents do not increase), `vl` the value.
`Dig x`: `x < powerLimit` (= ε_(ω^ω)), or `x = D.rank + n` with `D.Ok`, `Att D`, `n` a natural number. `InZ t`: every exponent has `Dig`; for a letter `D` this is `Att D` (`dig_rank`).
- Not circular: `InZ` and `Dig` do not mention tapes or `OrdZ`. `Att` is a condition on the description itself (UniqTree:56: `f < ω^ω` or `f` a limit for `.low f`, a condition on the word for `.idx`), and `inzB` computes it.
- Not trivial: some ranks of valid tapes are in the set and some are not (`ranks_both` in Sat4, from `square_leaves`).
- The LOG sentence is right. "Every exponent" includes the exponent `D.rank` of a letter `D`, since ω^(D.rank) = D.rank.

**`canonZ_iff`** (OpsCanon). `canonZ P p` does **not** depend on the proof: `canonZ P p = canonZ P p'` holds by `rfl` (`canon_proof` in Sat4), because `OrdZ P` is a proposition. The proof is used only to show that the search
`readF` ends. So `canonZ` is a function on the tapes of the class, and "exactly if the ranks are equal" is about tapes. The dependence on `P` is only through the rank, by `canonZ_iff` itself.

**`mulZ_iff`, `square_out`** (OpsArith). `RankIn z` is `∃ R, OrdZ R ∧ HasRankRaw R z`. The direction "product tape in `OrdZ`, so the rank occurs" is immediate from `mulZ_rank`; the other one has content: if any tape of `OrdZ` has the rank,
the written one lies in `OrdZ`. The second part (`inzB` of the product term) makes it decidable.
- Both sides occur: `mul_rank_low` gives products inside; `square_out` says that for a rank `x ≥ powerLimit` of `OrdZ` the rank x·x does not occur. This is about the rank, so no tape at all of `OrdZ` has it, not only not the written one.
  `square_leaves` has an instance: the tape is valid, has the rank x·x, and is not in `OrdZ`.

**`half_nat`, `short_outside`** (UniqHalf).
- The shorter tape: `half_nat` gives, for `m > 0`, a `P` with `Valid P`, `Stable P`, `HasRankRaw P (ε_(2m))`, `stem` as a prefix and `P.length = 2m+7`. All four are in the statement. The second part is an equation for the length of
  `stem ++ tapeS (.low 2m)`, `4m+6`. For `m = 1` this is 9 against 10.
- "Outside": `short_outside` proves `¬ Reaches (family T n) P` for every `T` with `Jumps T F` and every `n`, that is, **outside every chain cone only**. No theorem of the two modules says `¬ TreeIn P`.
- It is true and short: `short_not_class` in Sat4 (`canonS_shortest`, applied to `stem ++ tapeS (.low f)`, which is its own value of `canonS`), with `half_not_class` for the tapes of `half_nat` and `seed_not_class` for the seed. See A6.
- Whether these tapes lie in `OrdZ` or `OrdK` is not stated, and I did not check it.
- `family_least`, `family_eps` are lower bounds; `least_reached` in Sat4 shows that the bound of `family_least` is reached in the cone (A5).

**`treeOf_calls`** (WqoMkt). The number is the second part of `tabOf smM0 lfM0 U`, the table that `treeOf U` uses (`treeQt`). `fill` raises it by one when a tape is not yet in the table.
- Counted: levels, that is, tapes read. By the definition of `lev` each has one call of `lfM0` [hand].
- Not counted: look-ups that find an answer; the small-block test `smM0`, in `asks` and inside a level; the computation of `nfT`, `asks`, `rowN`; `srcG`; the work inside `lfM0`; the whole second stage, which builds the tree and calls the literal
  test again in each node. `treeOf_cnt` bounds the nodes of the result, without marked letters and steps of closing rows; that the builder makes one call for each counted node is [hand].

**`totalE_calls`** (FastAll). `totalE U = tk + Σ leafCost`, the sum over the entries of the table of tapes and of the table of blocks after the run of `readD' U` (`runE`). `leafCost X` is the counter of `expoP X` plus 1.
- Counted: the questions to the five tables, as in `readD_calls`; in a leaf the calls of `expo` with its table, and those inside a path leaf (`pathF`) for the second `expo` on digit blocks.
- It is computed after the run, not by it. That the run reads a leaf once for each entry is [hand]; I read `memo`, `smM`, `readM` and agree. It can count too much: `leafE` does not call `expo` where `describe` answers.
- Not counted: `describe`, `srcG`, `pureAlt`; the steps of `navQ` and `dloop`, for which only an exponential bound is known; `rootG`, `famF`; all loops over rows, slots, letters and cuts; comparing keys. The LOG says that polynomial time is not proved.

## (d) The corrections of the third audit

| # | where now | state |
|---|---|---|
| A1 | LOG 01:54 (25 theorems and two statements); Main states the searches (`ordZ_search_ends`, `_yes`, `_no`, `ordK_search_ends`, `_right`); header "every proof only applies the theorems named in it, in most cases one"; README | in place, right |
| A2 | `ToolMain`: `valid` is a request to `Tool.answer` | in place, right |
| A3 | tool README and `usage`; a covering question without an answer now gives 3 | the reported case is repaired; a second case remains (A1 above) |
| A4 | NOTE of fast-reader (`a185a21`): factors 1.9, 2.6 and 3.6 | in place, right |
| A5 | Main, heading of section 3; docstring of `nameP_compared` | in place, right |
| A6 | Main, header; `cross-root/README.md`, section "The joint class" | in place, right (compared with the constructors of `OrdZ`, TreeOrd:139) |
| A7 | LOG 02:39: "canonical word `C` with `C.Ok j`" | in place, right |
| A8 | `deepen` in `ToolMain`: "at every larger depth" | in place, right |
| A9 | tool README: section "The classes"; `¬ OrdZ P` | in place, right |
| A10 | `covering` in `ToolMain` | in place, right |
| A11 | tool README and `cases.txt` name `sum_is`, `sum_between` as sources of the expected answer only | in place, right |
| S1 to S3, S5 to S7 | LOG 01:49, 01:50, 02:35; NOTE of shortest-tape; README rows and table of names | in place, right |
| S4 | the time without a common import (`f7229bb` to `187459a`) is not mentioned in LOG 01:54 | the sentence is true again; nothing needed |

## (e) The tape tool

- Every answer printed after a request is a case of `Reply.Means` (table in section g). The lines `tape:`, "not decided", "answered for two tapes …" say nothing about the rank and are right for the code.
- `name` answers only for tapes of `OrdK` in `Reply.Means`; the front end asks it only after a term was found or `OrdK` was answered yes, so `Named` holds.
- `scratch/Reach.log` of the tool follows the values of definitions, but the bodies of `partial` definitions (`deepen`, `termS`, `exprS`, `readTape`, `readRow`, `opts`) are kept elsewhere and were missed. `scratch/Reach4.lean` follows them too:
  3866 constants in place of 3515, and the same answer: `descT`, `treeT`, `treeF`, `canonF`, `canonS`, `cov`, `askF`, `leafK` are not reached.
- The functions that write tapes and ordinals are those of `61623da`, which I compared by hand in the third audit; the only new one is `nameS` (number of the chain, then the calls and cuts). Not proved, as the README says. The phrase "every printed answer has a theorem" in
  `cross-root/README.md` is meant without the text of ordinals.
- The run table of the README agrees with `tests.log` in all 32 cases, and its last column with the log of `61623da`. I ran the tool once (A1).

## (f) Axioms, sources, names

- `scratch/Axioms4.lean` (written by `names4.py`, run with `checklib.sh` on the official build) imports the 16 new or changed modules, UniqMix, FastUse and six older ones with cited definitions together. All their 2768 declarations were followed through all constants they
  use (51034 constants): the only axioms reached are `propext`, `Classical.choice`, `Quot.sound`. No module declares an axiom. `#print axioms` for 251 names: nothing else. `Sat4.lean`: the same three.
- `sorry`, `native_decide`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern` do not occur in the 18 sources (`scratch/sources.log`; the hits there are the words "partial order" in a docstring of Main and six `partial def` in ToolMain, which has no
  theorems). The sources in the working tree are those of the commits, and all `.olean` files are newer.
- `187459a`: `scratch/renames4.py` applies `LowR` to `ScrLow` in UniqMix and `cmpR`, `cmpR_eq` to `cmpFast`, `cmpFast_eq` in FastUse, word by word, to the old text and gets the committed text exactly, white space included.
- `scratch/cited4.py`: every Lean name in back quotes in the new paragraphs, the README, the six texts and the three modules is declared in the committed sources, except the names that the texts themselves call old (`cmpR_eq`, `ordZ_decided`, `ordK_decided`), `coreBound`,
  which is declared in its own library, and words that are no names.


## (g) Claims that match the Lean statement

| text, commit | claim | statement |
|---|---|---|
| LOG 03:05, NOTE, 8121bc2, 8121bc2 | for `f < ω^ω` the in-place block and `tapeS (.low f)` have the same length `cD (.low f)` | `place_len` UniqNear:55, `place_class` UniqNear:61 |
|  | they can be different tapes (`f = 0`) | `place_other` UniqNear:66 |
|  | every tape of rank `ω^(val t)` reached from `family T n` has at least the rows of `stem ++ pTape t`; no hypothesis that it is a block | `cone_floor` UniqNear:70, `family_least` UniqNear:86 |
|  | at `ε_(2m)`, `m > 0`: a valid stable tape with `2m+7` rows, the class needs `4m+6` | `half_nat` UniqHalf:148 |
|  | last digit `(X, 2m)`: `m(2+|X|)-1` rows fewer | `half_tape` UniqHalf:102 |
|  | the saving has no bound | `gap_unbounded` UniqHalf:177 |
|  | at `ε₀`: 5 rows against 6 | `seed_shorter` UniqHalf:171 |
|  | such tapes are reached from no `family T n` (for every `T` with `Jumps T F`) | `short_outside` UniqHalf:186, `seed_outside` UniqHalf:190 |
| LOG 03:14, NOTE, bda8af1, bda8af1 | `treeOf` answers exactly on the class | `treeOf_iff` WqoMkt:285 |
|  | the tree has the rows `U` and the description that `readD U` gives; no hypotheses | `treeOf_spec` WqoMkt:280, `treeOf_desc` WqoMkt:261 |
|  | for a described tree `s`, `treeOf s.rows` is a tree with the same rows and description | `treeOf_rows` WqoMkt:478 |
|  | `cl` with the fast tests equals `readD` | `cl_readD` WqoMkt:240 |
|  | the word of an amount as data | `amW` WqoMkw:422 |
|  | at most `2*(rows+1)^3` levels, on every tape (for the calls see A8) | `treeOf_calls` WqoMkt:289, `tabOf` WqoAsk:408, `fill_calls` WqoAsk:411 |
|  | at most as many nodes as rows, marked letters and steps of closing rows not counted | `treeOf_cnt` WqoMkt:472, `Tr.cnt` WqoMkt:331 |
|  | `ownB`: well-quasi-order on the class, transitive | `ownB_wqo` WqoMkt:510, `ownB_trans` WqoMkt:502, `ownB_tapes` WqoMkt:498 |
|  | a level depends only on the tapes of `asks`, which are shorter and stand in `U` | `lev_congr` WqoAsk:176, `asks_in` WqoAsk:251 |
|  | `treeR`: the same builder over the memory of `readD` | `treeR_desc` WqoMkt:320, `treeR_isSome` WqoMkt:323 |
| LOG 03:17, NOTE, 5fdb5db, 5fdb5db | the ranks of `OrdZ` are the values of the normal terms with `InZ` | `ordZ_ranks` OpsTape:248, `InZ` OpsTerm:177, `Dig` OpsTerm:135, `dig_rank` OpsTerm:160 |
|  | for a term `t : Ot` in normal form: `t.val` is such a rank iff `InZ (toTe t h)` | `ot_ranks` OpsTape:257 |
|  | `inzB` decides this on a normal term; `attB` decides `Att` | `inzB_iff` OpsCanon:223, `attB_iff` OpsCanon:124 |
|  | `tapeZ t` is valid with the value as its rank, for every term | `tapeZ_rank` OpsTape:85 |
|  | for a normal term it lies in `OrdZ` exactly if the rank occurs there | `tapeZ_iff` OpsTape:244, `inz_iff` OpsTape:236 |
|  | `tapeO` for terms `Ot` | `tapeO_rank` OpsCanon:325, `tapeO_iff` OpsCanon:330, `tapeO_inj` OpsCanon:337 |
|  | `canonZ`: in `OrdZ`, same rank, equal exactly for equal ranks, idempotent | `canonZ_in` OpsCanon:290, `canonZ_rank` OpsCanon:294, `canonZ_iff` OpsCanon:300, `canonZ_idem` OpsCanon:316 |
|  | `canonE` answers iff `OrdZ P` | `canonE_class` OpsCanon:283 |
|  | `plusZ`, `mulZ`, `powZ`: valid tapes of rank x+y, x·y, x^y for all pairs | `plusZ_rank` OpsArith:225, `mulZ_rank` OpsArith:240, `powZ_rank` OpsArith:250 |
|  | the sum stays in `OrdZ` | `plusZ_in` OpsArith:234 |
|  | product and power lie in `OrdZ` iff the rank occurs there, iff `inzB` says yes | `mulZ_iff` OpsArith:266, `powZ_iff` OpsArith:272 |
|  | a result in `OrdZ` is its own canonical tape | `ops_canon` OpsArith:278 |
|  | x·y occurs iff x < `powerLimit` or each exponent e of y is finite or a+e = e | `mul_rank_iff` OpsArith:288 |
|  | two sufficient cases for the product | `mul_rank_low` OpsArith:297, `mul_rank_fin` OpsArith:303 |
|  | for x ≥ `powerLimit`, x^y occurs iff y is 0, 1 or the rank of an attained description above x | `pow_rank_big` OpsArith:343 |
|  | x, y < `powerLimit`: x^y occurs; x ≥ `powerLimit`: x·x does not | `pow_rank_low` OpsArith:335, `square_out` OpsArith:414, `square_leaves` OpsEx:78 |
|  | not of least length: rank 4 with 5 rows against 6, rank ω^ω with 4 against 5 | `four_short` OpsEx:42, `power_short` OpsEx:60 |
| LOG 03:20, NOTE, b055398, b055398 | `readD' U = descT U` for every tape | `readD'_eq` FastAll:320 |
|  | `expo` with a table is `expo`; the depth does not matter above the number of rows | `expoT_eq` FastExpo:276, `expo_fuel` FastExpo:80 |
|  | `expoT` makes at most `2*(rows+1)^3*(8*(rows+1)+C)+1` calls if a leaf costs at most `C` | `expoT_calls` FastExpo:283 |
|  | the path leaf: equal to `pathQ`, at most `17*(rows+3)^4+1` calls | `pathF_eq` FastLeafs:128, `pathF_calls` FastLeafs:144 |
|  | digit blocks have fewer rows than the tape | `dloop_short` FastLeafs:59 |
|  | the leaf readers equal `leafQ`, `smallQ`; at most `53*(rows+3)^7` calls | `leafE_eq` FastLeafs:194, `blockE_eq` FastLeafs:199, `expoP_calls` FastLeafs:169 |
|  | the bound `508805*(rows+3)^21` for `totalE` (for its meaning see A9) | `totalE_calls` FastAll:342 |
| LOG 03:20, README of the tool, NOTE of tool-2, c93b0c8, c93b0c8 | `fastD` equals `descT`; `clQ 60` is right when it says yes | `fastD_eq` Tool:61, `clQ_tree` WqoClass:409 |
|  | `valid: yes / no`, now from `Tool.answer` | `answer_means` Tool:507, `look_invalid` Tool:204 |
|  | `recursive class: yes`, `rank` | `look_base` Tool:229 |
|  | `recursive class: no`; `rank: … (below e_0)` | `look_small` Tool:213, `look_outside` Tool:272 |
|  | `shortest tape`: valid, in the class, same rank, shortest **in the class** | `look_short` Tool:256 |
|  | `tape of canonF` (`--both`) | `look_base` Tool:229 |
|  | `class OrdZ: yes / no`, `rank` | `wide_yes` Tool:284, `wide_no` Tool:289 |
|  | `class OrdK: yes / no` | `inK_yes` Tool:302, `inK_no` Tool:307 |
|  | `name of the rank`; asked only for tapes of `OrdK` | `name_sound` Tool:320, `Named.sound` Tool:406, `Found.ordK` Tool:386 |
|  | `comparison` from terms | `order_lt` Tool:358, `order_eq` Tool:363, `order_gt` Tool:371 |
|  | `comparison` from names | `names_spec` Tool:411, `names_lt` Tool:418, `names_eq` Tool:423, `names_gt` Tool:431 |
|  | `first covered by second`: the value of `cov`; yes gives `≤`; outside the class `cov` is false | `answer_means` Tool:507, `cov` WqoTape:45, `cov_rank` WqoTape:88 |
|  | equal ranks exactly for equal shortest tapes, and for equal tapes of `canonF` | `same_short` Tool:381, `same_canon` Tool:376 |
|  | on valid ranked tapes both searches end | `wide_halts` Tool:294, `inK_halts` Tool:312 |
|  | any reader equal to `descT` can be put in | `askR_eq` Tool:93, `leafR_eq` Tool:79, `gapR_eq` Tool:112, `leafKR_eq` Tool:119 |
|  | every reply has its statement | `answer_means` Tool:507 |
|  | `innT`: outside `OrdZ`, with a known rank | `innT_outside` LeafOut:377 |
| `RoadCrossRootMain`, all 40 docstrings, c93b0c8 | decision, meaning, comparison on the class | `class_decided` Main:43, `class_rank` Main:46, `class_compared` Main:49 |
|  | canonical form | `canonical_total` Main:53, `canonical_sound` Main:56, `canonical_unique` Main:59 |
|  | shortest tape: where, what | `shortest_total` Main:63, `shortest_sound` Main:66 |
|  | shortest tape: least length in the class (for "some are shorter" outside see A6) | `shortest_in_class` Main:70 |
|  | `readD` is `descT` | `reader_same` Main:74 |
|  | bound on its calls, not on its time; one leaf reading is one call | `reader_calls` Main:78 |
|  | well-quasi-order; covering respects ranks | `class_wqo` Main:82, `cover_rank` Main:85 |
|  | finer order: well-quasi-order, and a partial order on the class | `finer_wqo` Main:90, `finer_order` Main:94 |
|  | unique reading of words and trees | `words_unique` Main:100, `trees_unique` Main:105 |
|  | one normal form for all trees of a tape | `trees_share_form` Main:108 |
|  | markers are forced (all hypotheses named) | `markers_forced` Main:114 |
|  | the amount depends on the rows only, if both words have one | `amount_unique` Main:121 |
|  | the rows are read back; needed constructors | `normal_form_rows` Main:126, `constructors_needed` Main:131 |
|  | search for `OrdZ`: ends on valid ranked tapes; yes and no are right on every tape | `ordZ_search_ends` Main:144, `ordZ_search_yes` Main:147, `ordZ_search_no` Main:151 |
|  | search for `OrdK`: the same | `ordK_search_ends` Main:162, `ordK_search_right` Main:165 |
|  | comparison and names on `OrdZ`, `OrdK`; inclusion | `ordZ_compared` Main:154, `ordK_compared` Main:174, `ordK_named` Main:171, `ordZ_in_ordK` Main:158 |
|  | `nameB`, `nameN`, `nameP`: right whenever they answer | `nameB_right` Main:191, `nameN_right` Main:200, `nameP_right` Main:210 |
|  | they settle on their classes; no budget is computed | `nameB_answers` Main:195, `nameN_answers` Main:205, `nameP_answers` Main:215 |
|  | comparison by names: same `T`, same `Ss` | `nameP_compared` Main:221 |
|  | ω^x on names; every composite input has a name | `omega_power_named` Main:227, `composite_has_name` Main:231 |

## (h) Not checked

- Proofs were not read; the compiled modules and the axiom lists stand for them.
- Measurements and searches ([computation]) were not repeated, except the one run for A1; [hand] and [conj] statements were not judged, except that I read `lev`, `memo`, `smM`, `readM` for section c. I compared numbers with the saved logs where there are any:
  the tool cases, `long.log`, the searches of shortest-beyond, the 4032 tapes and the two short ones of class-ops, the times of expo-table for 80 and 110 rows and for the twelve short tapes agree. These logs are in the folders, but most of them are not committed.
  No saved log was found for the run table of tree-reader, for the navigator steps of expo-table (`FastWalk.log` has one line), for its times at 32, 45 and 60 rows, and for `letT` in the NOTE of tool-2.
- The headings of three LOG paragraphs (03:05, 03:20 for the tool, 03:17) are a few minutes later than their commits (03:00, 03:13, 03:15), and the paragraphs are not in order of time. Not counted as errors.
- `cross-root/README.md`: I checked the rows and sentences that changed since `ac07cf8`. The other rows rest on the earlier audits.
- Whether the short tapes of `half_nat` lie in `OrdZ` or `OrdK`, and whether `tapeS (.low f)` lies in a chain cone.
- The uncommitted work of the other lanes was not read. Nothing was done on the targets of `lanes/main/BLOCKED-OPUS56.md`.
