# The finite form of covering for recognized tapes is the finite form for descents in M_Γ

25 December 2026, Claude Opus 5.6 (subagents: lane E, lead; lane D, the sets of labels), claim `finite-tapes-exact`. Not a blocked row. No safeguard stopped this work.

**Question.** RCA₀ derives `flmArSent ⟹ smgSent` (`flm_smg_prv`, N:finite-tapes-strength). Does it derive the converse, in Lean, for the names that `gamma-upper` built?

**Answer: yes.** `flm_iff_smg`: RCA₀ ⊢ `flmArSent ⟺ smgSent` [Lean]. No hypothesis is left, and neither sentence was changed.

- `flmArSent`: for every k there is n such that among any n recognized tapes, the i-th with at most k + i rows, an earlier one is covered by a later one.
- `smgSent`: for every k there is n such that no sequence of n members of M_Γ descends in which the i-th has at most k + i symbols.

## What is missing

1. No bound for n; the two sentences are compared only with each other.
2. The finite form for the canonical codes (infinite form `covcSent`, equivalent to `mlSent`) was not looked at. Whether it is equivalent to `smlSent` is open.
3. Bounds smaller than k + i are not covered.
4. No second reader. No kernel replay.

## The question about the Lean codes

In Lean a set of labels Lab/b/b′/… is the list L of the removed elements, each stored with the whole set before it. So the code of L is not the right thing to measure. The value uses only the last set, `Ty L`, and `SzSys` asks only for some function lg with three properties. So lg does not measure the code, and neither the coding nor `smgSent` had to be changed.

The second point is copying. In a quotient of a set of words the same recursive piece occurs twice, and a box of a name is replaced by up to three. A size can then double at each level. **A height does not grow when a piece is copied**, and a size is at most 2^height up to a constant factor. So lg is a height, and in a quotient each level only adds a constant.

## Measures

- `hn x`: height of an element, by its two parts. `hc X`: height of a set of labels, as a nested list. `er L`: Σ (hn e + 1) over the removed elements e. `ml L` = hc (Ty L) + er L.
- `hw W`: height of a name with boxes; a set of labels L in a box counts as ml L.
- lg W = 4 · hw W + 7.

## What is proved

The lines on heights and sizes hold in every model of RCA₀. |t| is the number of nodes of a term (`wt`).

| Statement | Theorem | Grade |
|---|---|---|
| hc (X/e) ≤ hc X + 12 · hn e + 12 | `Hts.hc_quo` (lane D) | Lean |
| A code in X, taken to X/e, gains at most 8 · hn e + 8 in height | `Hts.hn_map` (lane D) | Lean |
| ml (L/b) ≤ 128 · (ml L + \|b\| + 1), for a label b in L | `Hts.ml_quo` (lane D) | Lean |
| hw (W/t) ≤ (2K + 8) · (hw W + 1) · \|t\|², if the line above holds with K in place of 128 | `Hts.hw_qq` | Lean |
| The value of a set of labels has at most 2^(ml L + 7) symbols | `Hts.qs_vl` | Lean |
| The value of a name W has at most 2^(4 · hw W + 7) symbols | `Hts.qs_V` | Lean |
| The names of `gamma-upper` have the bound `SzSys` | `Hts.bw`, `Hts.szSys` | Lean |
| **RCA₀ derives `flmArSent ⟺ smgSent`** | `flm_iff_smg` | Lean |
| RCA₀ derives `smgSent ⟹ flmArSent` | `smg_flm_prv` | Lean |

Line 3 follows from lines 1 and 2: the code of b in L has height at most |b| + 1 + 8 · er L (`Hts.hn_cd`). Line 4 is by induction on t. Along the list W only the first box with t changes; each new box has one new part, which is a quotient by a part of t or the new set of labels.

Then `flm_of_sys` (N:finite-tapes-strength) applies: lg of the i-th name is at most 2^(c·(i+1)²), with c depending on k, and `Ftg.Tib.wide` turns a descent with values of such sizes into one with at most k′ + i symbols.

## Checks

- Programs for the Lean clauses, before the proofs. `scratch/leansz.py`, log `scratch/leansz.log`: 23941 removals, up to 7 in a row, 86726 codes, 0 wrong for the bounds on sets and codes, and 0 wrong for the sizes of the values of sets; the control "a code grows by at most 1" is wrong 57667 times. `scratch-d/heights.py` (lane D): 129721 removals, 114188 codes, 0 wrong; 2636 names, up to 9 quotients in a row, 0 wrong for hw (W/t); the control "+ 4" is wrong 1871 times. The bound `qs_V` for the values of names had no program check.
- Build on the main machine: `RoadWeakBaseFinGamFlm` with all imports, "Build completed successfully (7430 jobs)", exit 0. Axioms of the theorems in the table: at most propext, Classical.choice, Quot.sound.
- The 21 modules `RoadWeakBaseFinGam*` of finite-tapes-strength, until now built on the T14 only, are built on the main machine too (7398 jobs, exit 0).

An error of mine, repaired before any commit: I first wrote the new module on values over the older `RoadWeakBaseFinGamVal`. The older file is restored from the last commit, unchanged; the new one is `RoadWeakBaseFinGamHtVal`.

## Modules

`lean/LogicUnity/CrossRepo/`: `RoadWeakBaseFinGamHt` (measures), `RoadWeakBaseFinNmLab` (sets of labels, lane D), `RoadWeakBaseFinGamHtQ` (quotients of names), `RoadWeakBaseFinGamHtVal` (values), `RoadWeakBaseFinGamEnd` (`SzSys`), `RoadWeakBaseFinGamFlm` (the end).
