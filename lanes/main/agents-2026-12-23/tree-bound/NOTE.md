# CROSS-ROOT: tables by position, and a bound on all literal tests of the tree program (23 December 2026)

Modules `RoadCrossRootWqo{Sxd,Ev,Tb,Mk2,Trb}` (additive; nothing else changed). Everything is [Lean] unless marked.
**CROSS-ROOT itself stays open.** This is about the recursive class (`TreeBase`) only. "Literal tests" are the test for small blocks (`smE`, `blockE` at the computed budget)
and the test for literal leaves (`lfE`, `leafE` at the computed budget).

## 1. Tables by position, equal results
- `sxL S X` (`WqoSxd`): the answers of `sx` for the ends of a placed block, one entry for each position; a position that is no cut gets no answer. **`sxD_eq`**: `sxD S X = sx S X`, for every test `S`.
  **`letE_eq`**: `letE g = letG g`, the readings of letters and closings, with one such table in each reading.
- `Co.ev K Λ D C j` (`WqoEv`): one record for every part of `C` (read off the program; the functions in a record can be applied more than once). **`Co.ev_eq`**: it gives `Co.top`, `Co.am`, `Co.ds`, `Co.fl`, for all readings `K`, `Λ` and every base. The values are kept in
  the record of each part, not in a separate table with keys. **`levE_eq`**: a level with both is `lev`, for all tests.

## 2. The bound (`WqoTb`, `WqoTrb`)
`tbsOf U` holds three tables: small blocks, leaves, tapes. Only its filling calls the two literal tests, once for a tape that is not in the table. No hypotheses in the following; every tape, in the class or not.
- **`tbsOf_calls`**: `(tbsOf U).tk ≤ 4*(U.length+1)^3`. `tk` is the counter that the filling raises at each call of either test.
- **`litAll_calls`**: `litAll U ≤ 216*(U.length+3)^10`: the sum of `litCost` over both tables, that is the calls inside `expoP` and one for the test.
- `treeB : Pat → Option Tr`. **`treeB_spec`**: `treeB U = some s → s.rows = U ∧ s.desc.isSome = true`. **`treeB_iff`**: `(treeB U).isSome = true ↔ TreeBase U`. `treeB_desc`: its description is `readD U`.
- The builder `bldT` has the tables, and proofs about them, as arguments, and no literal test: it reads the tables only. So the bound covers `treeB` with its builder.
  That a call is made only where the counter is raised, and that the builder makes none, is read off the program text; it is not a theorem.
- The builder (`WqoMk2`) also uses `Co.ev`, `sxD` and `rowE` where `WqoMkw` evaluated `Co.am`, `sx` and `rowN`.

**Not bounded in Lean**: the steps of the loops, the look-ups, and the work inside a call of `expoP` (see `expo-table/NOTE.md`, section 3: two walks there had no polynomial bound known at that time; since then `navC_steps`, `dloopC_steps` in `RoadCrossRootFastWalk`).
So the bound is on calls, not on time.

## 3. The tools over the tables (`WqoTrb`)
`rdB` (`rdB_eq`: `= readD`; `rdB_iff`, `rdB_class`), `cmpB_eq : cmpB U V = cmpT U V`, `covB_eq : covB U V = cov U V`, `canonB_eq : canonB P = canonF P`, `inB_iff : inB U = true ↔ TreeBase U`.
All without hypotheses. Two tapes are read with two separate tables.

## 4. Times [computation]
Interpreter, `scratch/RunB.lean`, ms, one run each, load of the machine not controlled. "Tests": `tk`. "All calls": `litAll`. The rows of every returned tree were compared with the tape.

| tape | rows | answer | tests | all calls | `treeB` | `rdB` | `treeOf` (before) |
|---|---|---|---|---|---|---|---|
| `rowOne` | 28 | tree | 2 | 7 | 22 | 16 | 32 |
| `mixT` | 46 | tree | 2 | 7 | 64 | 60 | 130 |
| `capT` | 51 | tree | 2 | 7 | 91 | 87 | 188 |
| `rowThree` | 74 | tree | 4 | 13 | 356 | 350 | 756 |
| `rowLet` | 82 | tree | 35 | 136 | 2467 | 2514 | 3816 |
| `rowThree`, first 40 rows | 40 | none | 1 | 3 | 43 | 43 | 46 |
| `mixT`, first 30 rows | 30 | none | 1 | 3 | 17 | 17 | 18 |
| `nestT` | 126 | tree | 3 | 10 | 1315 | 1288 | not finished |
| `nestT`, first 100 rows | 100 | none | 7 | 28 | 841 | 847 | not run |

`nestT`: a run of `treeOf`, `tabOf` and `tabOf` with the new literal tests was stopped at 60 s; its output was lost, so it is not known which part was running. One `leafE` on `nestT` took 1.2 s,
so most of the time of `treeB` there is one literal test. The tapes have few nested marked rows and few cuts in their blocks: these runs do not show what the tables of section 1 save.

## Not covered
- Bounds on time (section 2). Runs by the kernel.
- `treeB U = treeOf U` is not claimed: both have the rows `U` and the description `readD U`.

Checks: `scratch/build-summary.log`. Audit: `scratch/WqoBoundAxioms.lean`, 31 constants, at most `propext`, `Classical.choice`, `Quot.sound`.
