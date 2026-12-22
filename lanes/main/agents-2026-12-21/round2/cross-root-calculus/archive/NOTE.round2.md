# CROSS-ROOT — the first Mixed rank above C is named in every chain root, and so is the whole coefficient tower over the seed; the general grade-1 comparison is not done

21 December 2026 · Claude lane (Fable 5.2), `lanes/main/agents-2026-12-21/round2/cross-root-calculus` · [Lean] Candidate A · Components 3, 4, 5, 6 · no A-R number taken

**The first deliverable is met, for every base step.** For every `T`, `F` with `Jumps T F`, the tape `rebased T factorRows` (position block the seed, coefficient block the seed, over the first chain root minus its last row) is the child of an accepted name of root 0, and that name denotes the rank of `move seed seed d kids []`. The name is given as a tape plus a halting search (`literal`), not as a numeral: see "Not proved".

**A class with a correct comparison.** The Mixed sources `raise^[n] (towerSrc (k+1))`, where `towerSrc 0 = seed` and `towerSrc (k+1) = move seed (towerSrc k) 0 _ []`, are translated from their tapes alone (`transTower`), with halting, soundness on every input, and the three-way test against any chain name (`cmpTower`). This is one coefficient chain per root. It is not the grade-1 class.

Modules: [RoadCrossRootCalc](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalc.lean), [RoadCrossRootCalcTower](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcTower.lean). Namespace `LogicUnity.CrossRepo.RoadCrossRoot.Calc`. All statements assume `g : Jumps T F` and nothing else.

## Proved [Lean]

1. **Four literal calls** (the rank theorems of the position modules hide these inside their proofs).
   - `close_child`: child `m` of `closeAt U V` is `sequence U V (2^(m+1))`.
   - `self_step`: `U ++ movePosition T (slot U)` is transient; its child is `U ++ attach (atBlock U) T (slot U)`. The base block becomes the position block.
   - `frame_step`: with position block `V ++ [nodeRow 3 (slot V)]` (an initial node), child 0 has the doubled frame `extendBy V (atBlock V)`.
   - `coeff_step`: `U ++ withReader (atBlock V) T (slot U)` is transient; its child is `U ++ inscribe (atBlock V) U T (slot U)`. The base block becomes the coefficient block. `reader_prefix`: that reading tape is a prefix of every tape with frame `extendBy X (atBlock V)`.
2. **Descent in place.** `InPlace V X`: `X` is obtained from the linked block `V` by prefixes, transient calls, and limit calls at a pointer ≥ 4 (so not at an initial node). `InPlace.under`: then `lay pivot B V` reaches `lay pivot B X` for every block `B`; position blocks and coefficient blocks are both such layers (`pos_lay`, `coef_lay`). `InPlace.layered`: the layered block again descends in place, so the law iterates.
3. **Cone law** `cone_inscribe`: for a block `U` of epsilon rank, a block `V` with `InPlace U (V ++ [nodeRow 3 (slot V)])` and any `W` with `InPlace U W`, the tape `U ++ movePosition T (slot U)` reaches `U ++ inscribe (atBlock V) W T (slot U)`.
4. **The seed position needs no hypothesis on `T`.** `seed_inplace`: `bRows T 0` descends in place to `factorRows ++ [nodeRow 3 9]`. It uses only the first row `stub 9` of `T 9`, which every `Segment` has, and three calls on closed tapes checked by `decide` (`stub_call`, `copy_call`, `root_call`).
5. **First deliverable.** `rebased_named`, `first_named`: `∃ c, nameChild T (0,c) = some (rebased T factorRows) ∧ accepts T (0,c) ∧ denotes T (0,c) ((move seed seed d kids []).rank F)`. `stage_named`: the same in root `n` for the tape over `lifted T n`. `trans`, `trans_sound`, `trans_halts`, `cmpFirst_spec`: translation and comparison of the tapes `firstTape T n`.
6. **Advancing the base** (`RoadCrossRootCalcTower`). `base_reached`: root 0 reaches `baseSeq T (k+1)`, the base followed by `k+1` reading segments at the seed position (through the closing row of the frame `extendBy [] (atBlock factorRows)`, position C + 1). `coef_inplace`: the coefficient block `coefSeq T k` is a proper prefix of an in-place descendant of `baseSeq T k`.
7. **Ranks.** `next_below`: for c < r and x below `nextOf (level π F r) y`, `nextOf (level π F c) x` is below it too. `tower_block`: `coefSeq T k` has rank `(towerSrc k).rank F`, and the rank of `baseSeq T k` is below `(towerSrc (k+1)).rank F`; so `free_base` applies at every level.
8. **The tower.** `tower_named`: `∃ c, nameChild T (0,c) = some (stem ++ coefSeq T (k+1)) ∧ accepts ∧ denotes T (0,c) ((towerSrc (k+1)).rank F)`. `tower_same`, `towerTape_eq`: at root `n` for `raise^[n] (towerSrc (k+1))`.
9. **Translation and comparison on the class.** `transTower T fuel P`: input a tape alone. `transTower_sound`: any output is accepted and denotes the rank of `P`, below `height F`. `transTower_halts`: it halts on every `towerTape T c`. `cmpTower_spec`, `cmpTower_halts`: the comparison with an arbitrary accepted name. `transTower_compare`: two translated tapes are compared by `ltName`.

## What the descent looks like

Round 1 expected unit coefficients and a position block of rank C + 1. On the path proved here the position block starts as the base itself, descends in place to the initial node over the seed (rank C·ω by the existing `Block.first`), and the frame is doubled (position C·2, unit coefficient). The reading row after the first frame then gives position C with the base as coefficient, and the coefficient descends by prefix to the seed. Position C + 1 occurs only afterwards, as the closing row that repeats the reading segment (item 6).

## Not proved

- **A numeral for the name.** The address is `0, 0`, then prefix descents interleaved with the calls of items 1 and 4. A prefix descent is proved to exist (`complete_prefix_reached`); its length is not computed. It runs through the cone of the rows of `T`, so no closed form in `T` is expected.
- **The grade-1 comparison.** Not covered: nonempty index words and children; positions other than the seed; coefficients other than tower sources; `raise` inside a move.
- No non-computability reduction.

## Exact residual

A translation of a grade-1 source `move p q d kids w` by this method needs a block `U` with `U ++ movePosition T (slot U)` (or a reading tape over `U`) in the cone, and blocks `V`, `W` of the ranks of `p`, `q` with `InPlace U (V ++ [nodeRow 3 (slot V)])`, `InPlace U W`, and rank `p` ≤ rank `U` < rank of the source. Three statements are missing.

1. **Positions.** For a block `V` of the rank of a non-seed position: an initial node over `V` in place below a reachable base. For the seed it comes from the stub row after `factorRows`. [hand] The same three calls should work for any block that starts with `nodeRow 3 4` and is followed by a stub row; what is not known is where an image of a non-seed source is followed by a fresh base step. The first test case is `move (move seed seed) seed`.
2. **Coefficients in general.** `InPlace.layered` gives the tower because each image is a layer over the previous base. For a coefficient that is not a tower source, its image must be an in-place descendant of the base chosen for the outer move; the choice of base needs the comparison of Mixed ranks with the ranks `baseRank F k` (only `tower_block` is proved).
3. **Index words.** Rank equality over a free base for nonempty words should follow from `advances`; cone membership of the indexed tapes is not analysed.

By `absent` (round 1) the image of a non-seed source is never its own Mixed tape, so the recursion must rebase every subterm.

Higher grade: when all `raise` are outermost nothing changes, since root `n` is root 0 of the chain over `lifted T n` (`stage_named`, `tower_same`). A `raise` inside a move is not treated.

## Checks

`lake build LogicUnity.CrossRepo.RoadCrossRootCalcTower` (builds `RoadCrossRootCalc`): Build completed successfully (5818 jobs), no error, no warning in either module. `#print axioms` on 57 theorems: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`; three closed-tape calls by kernel `decide`. Trimmed log: [build.log](build.log). The path was first checked numerically at `T = epsStep` with a Python port of the constructors (`archive/scratch/tapes.py`, `path.py`); full logs and Lean scratch files are in `archive/`.
