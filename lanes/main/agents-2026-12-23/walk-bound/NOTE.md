# walk-bound: the navigator and the descent take polynomially many steps

Claim `*-claude-opus56-walk-bound.md`. Modules (new, `lean/LogicUnity/CrossRepo/RoadCrossRoot…`): `FastShape`, `FastShift`, `FastTape`, `FastMove`,
`FastCone`, `FastWalk`. No existing module was changed. Everything here is for the chain `epsStep` and for walks inside the cone of a chain root.
No statement about ranks, or existence of ranks, for other tapes.

## 1. Result [Lean]

`rows` is the number of rows of the target tape `X`.

| Theorem | Statement |
|---|---|
| `navC_eq`, `navC_steps` | `navC` is `navQ` with a step counter. From every chain root `famF n`, with every fuel, to **every** tape `X` (in the cone or not): at most `2*(rows+3)^3+2` steps. |
| `navQ_steps`, `navQ_fuel` | A walk that `navQ` finds has at most that many steps, and the fuel `2*(rows+3)^3+rows+3` finds it. |
| `dloopC_eq`, `dloopC_steps` | `dloopC` is `dloop` with a step counter. If `X` is in the cone of the root `n` and has rank `x`, `lt` is an oracle for `x`, and the state satisfies the invariant `Inv`: at most `4*(rows+4)^5+2` steps, for every fuel and budget. |
| `dloop_fuel` | Under the same hypotheses, if the descent ends for some fuel, it ends with the same result for budget `rows+2` and fuel `4*(rows+4)^5+2` (the older bound `tapeFuel` is exponential). |
| `readW_eq`, `totalW_calls` | `readW U = descT U` for every tape `U`; the calls of the reader, the calls of all its leaf readings and all steps of the two loops in them are together at most `638319*(rows+7)^22` (`rows` of `U`). |

`totalW` adds one unit per row of `stem++U` for the search for the root (`rootG`, whose fuel is that number of rows); that search has no counter of its own.
The hypotheses of `dloopC_steps` (cone, rank, oracle, `Inv`) hold at every call of the descent by the reader: `digC_steps` [Lean] proves its bound from `endF n P = some i` alone, and `pathW` calls the descent only then. So `totalW_calls` has no hypothesis.

## 2. Why: the shape of the rows in the cone

- **`cone_lawful`: every tape in the cone of a chain root is lawful.** Its rows have only seven shapes (`Kd`: `B R N K F S V`), at most 7 entries and step at most 3
  (`lawful_narrow`), and each row is determined by its number, the rows before it, and at most two references to earlier rows (`row_mk`).
- `step_lawful`: the raw step takes a lawful tape (at least 2 rows) to a lawful tape. The laws (`Law`, `FastShape`) say which earlier rows the rows between a row
  and its reference may use. They are kept by a transient copy (`copy_good`) and by a round of an opening (`open_good`).
- A real completion happens in one case only: a row `K b` directly after a row `F` at `b`. It gives one row `S` and one row `V`. On all other transient rows completion does nothing.
  For last rows `F`, `S`, `V` this is the statement of `step_F`, `step_S`, `step_V` (`copied` and `M` give the same tape). For a last row `K` it is in the proofs of `step_K` and `step_KF`; their statements say only that both results exist and that the completed tape is lawful.
- `next X` is a list of at most `(rows+3)^3` tapes (`next_length`) that contains every lawful tape that agrees with `X` except for its last row (`mem_next`). `next2 X` has at most `2*(rows+4)^5` tapes (`next2_length`) and contains every lawful tape that agrees with `X` except for its last two rows (`mem_next2`).
- The tapes at which the navigator calls are different and lie in `next X` (`navC_list` with `cone_lawful` and `mem_next`). Those at which the descent calls or takes a digit lie in `next2 X` (`near_state`, `dloopC_list`, with `cone_lawful` and `mem_next2`). At most one cut lies between two of them.
  `navC_list` and `dloopC_list` state this as: a list `ps` of different tapes of that kind, and at most `2*ps.length+2` steps.

The idea in my last report (at a fixed prefix the last row changes about as often as there are rows) was not needed and is not proved: that no tape comes twice is enough.

## 3. Still by hand: the loops inside one step or call

1. The search for the index of a call. The navigator tries at most `rows+1` indices, also without a hit (definition of `pickQ`), and an index found is at most `rows` (`pickT_le` [Lean]); the budget `rows+2` is enough for a step of the descent (`dstep_enough` [Lean], hypotheses as for `dloopC_steps`);
   the tests themselves are not in the counters.
2. The size of the tapes built. An opening doubles its block with every index, so child `m` is about `2^m` blocks long. The searches start at `0` and stop
   at the first hit; the child before is a proper prefix of `X` (navigator) or not above the target (descent), so the tapes built stay within a constant times `rows` (a polynomial for the copies of a digit) [hand].
3. One comparison `cscanE` in the descent: its fuel is the sum of the lengths of the two walks. A walk grows by at most two entries in a step [hand].
4. One raw step: `copied`, `fullcomp`, `ap`, `lcp`, comparison of tapes: loops over rows and entries [hand].
5. The search for the root builds `famF m` for at most `rows` values of `m`, each with `16+6*m` rows (`famF_tape` [Lean]) [hand for the time].
6. The loops inside one call of the reader and of `expoT`, and `describe`, as in `fast-reader/NOTE.md` and `expo-table/NOTE.md` [hand].

So the number of steps is bounded in Lean; a bound on elementary operations is not. The exponents 3, 5 and 22 are crude. The program still runs with its old budget; I did not change it.

## 4. Computation

- Search for a bad family, breadth first from root 2, tapes with 4 to 10 rows: most steps of `navQ` 2, 5, 9, 14, 18, 21, 24 (1095 tapes); the descent at most 22 steps up to 8 rows.
  `FastSample.lean` repeats this for the navigator from root 1. No family with faster growth was seen.
- The laws were found with a Python copy of the raw step (`scratch/model.py`; its counts of tapes agree with Lean at 6, 8 and 10 rows) and tested on prefixes with up to 80 rows (`laws7.py`, three random runs with 0.41, 0.54 and 0.44 million different prefixes) before the proof.
- Two of my first guesses were false, and the search showed it: `M P = copied P` does not hold in the cone, and rows between a row `K` and its reference can have a smaller "strong" reference (first seen at a tape of 14 rows).

## 5. Build and audit

See `scratch/build-summary.log`. Eleven `#print axioms`: at most propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.
`fast-reader/NOTE.md`, section 4: one sentence added that points to the corrected cause.
