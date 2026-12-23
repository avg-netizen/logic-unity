# CROSS-ROOT: a canonical tape of least length

Modules `RoadCrossRootUniqCost`, `UniqLower`, `UniqLow`, `UniqShort`, `UniqForm` (sources in `scratch/`), after `../canonical-total/`. Everything is
[Lean] unless marked. Lengths are numbers of rows after the stem; only the length of tapes is meant.

## 1. The form suggested before is not shortest
Start from `blkW w` when the first digit is `(some w,0)`: `start_not_least`: for the move `smallE` (stage 0, both parts the seed, sum `ω`) `blkW` has
38 rows, and a tape of the class with the same rank has 20. Savings found, each used by the new form:
- the base of a move may be the 3-row tape of `ε_0` instead of the position: the step is written once per digit, not once more for the start;
- a sum that starts with a letter `w` which is its own index in the step starts at the tape of `w`;
- a digit `ω^ω` of an ε-sum is a `stub`, 3 rows instead of 4 (`stub_short`: 6 rows against 7);
- a move with an empty sum has only literal leaves; the tape `im4` of its source can be shorter than `blkW` (`src_short`: 95 against 117).

## 2. The cost and the lower bound
`cD : Desc → ℕ` (`UniqCost`) is computed from the description. `Tr.Long t`: every literal leaf of `t` (also `src`) has at least `cD` of what it reads,
every literal cut at least `nN` of its exponent (`nN f = (cutW f).length`).
- `Tr.lower : t.Long → t.desc = some D → cD D ≤ t.rows.length`, for every constructor of trees and words (closings, deep pointers, `hi`, `mk`, rows
  over a larger letter `big`).

## 3. The form (`UniqShort`, `UniqForm`)
- `tapeS_least (ok : D.Ok) (h : Att D)`: `tapeS D` is in the class, reads `D`, comes from a tree with long leaves, has exactly `cD D` rows, and
  `(tapeS D).length ≤ t.rows.length` for every tree `t` with `t.Long` and `t.desc = some D`. (`Att` is necessary for any tree: `attained_iff`.)
- `canonS : Pat → Option Pat`: `canonS_class` (answers exactly on the class), `canonS_sound` (in the class, same rank), `canonS_iff` (equal ranks iff
  equal values), `canonS_idem`; `canonS_least`: no longer than any tape of the same rank that comes from a tree with long leaves.
- `short_plain`: never longer than `tapeW`.
- `canonS_all (H : LongLits)`: if all literal leaves, sources and cuts are long, `canonS P` is a shortest tape of its rank in the whole class.

## Not covered
- `LongLits` was not proved here: [conj]. Proved since (`f7229bb`, `longLits`; note in `../long-literals/`). Without it nothing is claimed about tapes all of whose trees have a short literal leaf or cut. A short leaf would
  itself be a shorter tape of the class, so for leaves the condition is also necessary.
- [computation] for `LongLits`, no violation: all cuts and leaves with at most 5 rows (budget 8); leaves with 6 rows that start with the 3-row base;
  125 literal `Mixed` leaves over one or two letters; the 40 admitted sources of a list of 42. With the first version of the cost (`blkW` only for
  empty sums) 11 of these sources did violate it; the cost was then changed as in section 1.
- [computation] for `Tr.lower`, about 10000 described small trees with all closings, before the proof and again with the final cost: no violation.
- Nothing about least dyadic charts, or about running time.

## Build time of `UniqTotal` and `UniqFlat` (257 s each)
Not the modules, as far as seen: against the local copy of the compiled files each is checked in about 5 s, neither has a heavy kernel computation, and
the build peaked at 385 MB. They were the first two to start, so the likely cause is loading imports from the slow disk under load. The
five modules here, which import the same files, took 4 to 11 s each in the official build at a lower load. The two were not timed again.

## Checks
Official build of the five modules: 6281 jobs, `Build completed successfully`, EXIT 0 (`scratch/build-summary.log`). Audit (`scratch/Audit.lean`): 17 theorems, all with exactly propext, Classical.choice,
Quot.sound. No `sorry`, no `native_decide`, no new axiom.
