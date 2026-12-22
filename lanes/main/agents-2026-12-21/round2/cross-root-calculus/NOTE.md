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

---

# Round 3 addendum — positions other than the seed: the test case is named, and the recursion for initial nodes is a theorem; the grade-1 translation is still not total

21 December 2026, evening · same lane · [Lean] · module [RoadCrossRootCalcPosition](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcPosition.lean)

**Target (1), test case: met.** For every `T`, `F` with `Jumps T F`: `move (move seed seed) seed` (empty index words) has an accepted name in root 0, and its `raise` images in every root.

## Proved [Lean]

1. **`image_initial`.** Write `img T U V W = U ++ inscribe (atBlock V) W T (slot U)`. For a base `U = nodeRow 3 4 :: U'`, blocks `V`, and `img T U V W` a block: `InPlace (img T U V (W ++ [nodeRow 3 (slot W)])) (img T U V W ++ [nodeRow 3 (slot (img T U V W))])`. The path: the initial node in the coefficient doubles the inscription; its prefix `image ++ [back …]` is the index reading row and writes the base as index; the prefix `[nodeRow 3 4]` of the index is the closing row over the inscribed step; its child starts a fresh base step after the image; the stub row copies the image at row 4; the limit call at pointer 4 copies it at the root. In-place forms of the calls: `inplace_close`, `inplace_back`, `inplace_stub`, `inplace_root`.
2. **`reader_initial`, `next_initial` (the recursion).** If the initial nodes over `V` and over `W` are in place below a base `U`, the initial node over `img T U V W` is in place below `U ++ movePosition T (slot U)`; with only `W`, it is in place below the reading tape `U ++ withReader (atBlock V) T (slot U)`. `keep_initial`: what is in place below `U` stays in place below the next base.
3. **Second base.** `base2 T = bRows T 0 ++ movePosition T _`, a block of rank `rank2 F`; `base2_reached`: root 0 reaches `base2 T ++ movePosition T _` (child 1 of the root). `position_named`: over `base2 T`, any position block whose initial node is in place and any coefficient block that is a proper prefix of an in-place descendant give a named tape.
4. **Ranks.** `rank_window`: `first.rank F ≤ rank2 F < second.rank F`, where `first = move seed seed`, `second = move first seed`. `secondImage_rank`: the tape `secondImage T = stem ++ img T (base2 T) (sRows T) factorRows` has rank `second.rank F` (`sRows T` = rows of the image of `first`).
5. **`second_named`:** `∃ c, nameChild T (0,c) = some (secondImage T) ∧ accepts T (0,c) = true ∧ denotes T (0,c) (second.rank F)`. `second_same`: at root `n` for `lifted T n`. `transSecond`, `transSecond_sound`, `transSecond_halts`: translation of the tapes `second.tape (lifted T n)` from the tape alone.

The whole path was first checked numerically at `T = epsStep` (`archive/scratch/path3.py`).

## The class now

Sound and halting translation, tape alone as input: `transTower` on the tapes of `raise^[n] (towerSrc (k+1))` (round 2) and `transSecond` on the tapes of `raise^[n] (move (move seed seed) seed)`. Each is sound on every input. They are separate functions; no single `trans` over a syntactic class of sources is defined.

## Not done

- **Totality on grade 1.** Not proved, and no obstruction found.
- **Targets (2) and (3)** of the round: not started beyond what follows.

## Exact residual

Items 1–2 give a closed family of named tapes: start from the seed block with its initial node below `bRows T 0`; `next_initial` adds `img T U V W` one self-position base later, `reader_initial` one reading segment later. [hand] By `linked_level` each such tape has rank `nextOf (level a F b) z` with a, b the ranks of `V`, `W` and z the rank of the base. What is missing is the matching with Mixed sources:

1. **The window.** For `move p q d kids []` with images `V`, `W` of `p`, `q`: a base `U` of this family, later than both images, with rank `p` ≤ rank `U` < rank of the source (then `free_base` gives the Mixed rank). Proved in two cases only: `tower_block` (reading bases at the seed position) and `rank_window` (second self-position base). The general statement needs the comparison of Mixed ranks with the ranks of both kinds of bases; it is not formulated as a theorem here.
2. **Bases in general.** `base2_reached` is proved for the second self-position base and `base_reached` for reading bases at the seed position over the first. The same proofs should give every self-position base (child `m` of the root) and reading bases at any position with an in-place initial node [hand]; not written.
3. **Index words and children** (target 3): untouched.

A `raise` inside a move: untouched. With all `raise` outermost nothing changes (`second_same`).

## Checks (round 3)

`lake build LogicUnity.CrossRepo.RoadCrossRootCalcPosition`: Build completed successfully (5819 jobs), no error, no warning in the module. `#print axioms` on 20 theorems: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`. Trimmed log: [build-position.log](build-position.log).

---

# Round 4 addendum — one translation on the position-led sources; the coefficient-led window is the exact residual

21 December 2026, night · same lane · [Lean] · module [RoadCrossRootCalcLed](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcLed.lean)

**Result.** `Src` is the type of sources built from the seed by `move` with empty index word and no children (`Src.term : Src → Mixed`). `Src.lv s` is defined when, at every move in `s`, the position is at least as deep as the coefficient ("position-led"); then `lv seed = 0` and `lv (mv p q) = lv p + 1`. On the tapes of these sources there is one translation `transLed`, tape alone as input, sound on every input and halting. `transAll` adds the coefficient towers of round 2. All for every `T`, `F` with `Jumps T F`, in root 0.

## Proved [Lean]

(a) **Bases.** `pb T n` = the seed block followed by n+1 self-position segments; `pb_block`: rank `zr F (n+1)`, where `zr F n` is the n-th iterate of `ascend (firstLevel F)` at C. `pb_reached`: root 0 reaches `pb T n ++ movePosition T (slot (pb T n))` (child n of the root, then a prefix). `pb_keep`: in-place descendants persist to later bases. `pb_named`: over any `pb T n`, a position block with in-place initial node and a coefficient that is a proper prefix of an in-place descendant give a name in root 0.

(b) **Rank of a family member.** `img_block`: `Block (img T U V W) (nextOf (level a F b) z)` for blocks `U`, `V`, `W` of ranks z (epsilon), a, b.

(c) **The window against self-position bases.**
- `window_lo`: x ≤ c and 1 < d give `nextOf (level x F 1) x < nextOf (level c F d) c`.
- `window_top`: c < x and d < `nextOf (level x F 1) x` give `nextOf (level c F d) c < nextOf (level x F 1) x`.
- `Src.spec`: if `s.lv = some n` then `Block (s.im T) (s.term.rank F)`, `zr F n ≤ s.term.rank F < zr F (n+1)`, and `InPlace (pb T n) (s.im T ++ [nodeRow 3 (slot (s.im T))])`. Here `im seed = factorRows` and `im (mv p q) = img T (pb T (lv p)) (im p) (im q)`. So a position-led source of level n+1 has its rank strictly between the n-th and (n+1)-th base ranks, and the base at the level of its position is in the window.

(d) **One translation.** `Src.named`: the image is the child of an accepted name of root 0. `transLed T fuel P` searches the codes of position-led sources for one with tape `P`, then searches for the name of its image. `transLed_sound`: any output is accepted and denotes the rank of `P`, below `height F`, for every `P`. `transLed_halts`: it halts on `s.term.tape T` for every `s` with `s.lv = some n`. `transAll = transLed` or else `transTower`; `transAll_sound`, `transAll_halts_led`, `transAll_halts_tower`, `transAll_cmp` (the three-way test against any accepted name).

## Outside the class (legal grade-1 sources not translated)

1. **Coefficient-led moves**: `move p q` with the coefficient strictly deeper than the position, other than the towers `move seed (move seed (… seed))`. First cases: `move seed (move (move seed seed) seed)`, `move (move seed seed) (move (move (move seed seed) seed) seed)`.
2. Nonempty index words; children (`d > 0`).
3. `raise` anywhere. (Outermost `raise` is covered for towers and for `second` by `transTower`, `transSecond`; `transLed` itself is stated at root 0 only. The lift is the same argument as `second_same` and is not written for `Src`.)

## Exact residual at (c)

For a coefficient-led move, rank q = b exceeds the base rank `zr F (lv p + 1)`, and the rank ρ = `nextOf (level a F b) a` of the move lies **below** the next self-position base that could hold the image of q [hand; for `move seed (move seed seed)`: ρ < `zr F 2` because `zr F 2` is fixed by the diagonal at position C, while b > `zr F 1` by `rank_window`]. So no self-position base is in the window. The window must be met by a reading base over the position `im p`: `sequence (pb T n) (withReader (atBlock (im p)) T _) k`, of rank `(sliding a F)^[k] (zr F (n+1))`. Two statements are then needed and not proved:

- (R1) an image of q below that reading base. The image of q built here sits below a later self-position base, which is not below a reading base; q must be re-imaged over the reading bases, as `coefSeq` does for the tower. For general q this is a second recursion (`reader_initial` is its step) whose bases depend on the outer position.
- (R2) the inequality `(sliding a F)^[k] z < nextOf (level a F b) a` for the k at which the re-image of q first exists, i.e. b ≤ `(sliding a F)^[k] z`. `tower_block` proves it when q is the previous tower source; the general form needs b compared with the iterates of `sliding a F`, which is a comparison of two Mixed-type ranks with different positions.

No obstruction to (R1)–(R2) was found; they are not attempted.

## Checks (round 4)

`lake build LogicUnity.CrossRepo.RoadCrossRootCalcLed`: Build completed successfully (5820 jobs), no error, no warning in the module. `#print axioms` on 16 theorems: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`. Trimmed log: [build-led.log](build-led.log).

---

# Round 5 addendum — a coefficient at a deeper position is absorbed: the first coefficient-led test case has the rank of its coefficient; what remains is one level

21 December 2026, night · same lane · [Lean] · module [RoadCrossRootCalcNormal](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcNormal.lean)

**Correction to round 4.** I wrote that a coefficient-led move needs a reading base in its window. For the test case that is wrong, because the move is not a new rank: `test_collapse` proves `(move seed (move (move seed seed) seed) 0 _ []).rank F = (move (move seed seed) seed 0 _ []).rank F`. Round-4 residual (R1)–(R2) applies only to the same-level case below.

## Proved [Lean]

- **`collapse`**: for c < x, β in the range of `firstLevel F x`, c < β: `nextOf (level c F β) c = β`. (β is fixed by `level c F b` for every b < β by `prior_fixed`, hence lies in the range of `level c F β` by `mem_range_sec`; `reach_coeff` gives the other inequality.) So `move p q` has the rank of `q` whenever `q` is a move whose position has larger rank than `p`.
- **`Src.nf : Src → Option Src`**, with values in the position-led sources: `nf (mv p q)` normalizes `p`, `q` to `p'`, `q'`; keeps `mv p' q'` if `lv q' ≤ lv p'`; returns `q'` if `q' = mv p₂ q₂` with `lv p' < lv p₂`; is undefined otherwise. **`Src.nf_spec`**: if `nf s = some s'` then `s'` is position-led and `s.term.rank F = s'.term.rank F`.
- **`transNF T fuel P`** (tape alone as input): `transNF_sound` on every input; `transNF_halts` on `s.term.tape T` for every `s : Src` with `nf s` defined. The class contains the position-led sources of round 4.

## Not done in this round

Targets (1) reading bases at a general position, (2) the re-image recursion, and the outermost `raise` for `Src`: not written.

## Exact remaining sources in `Src`

`nf (mv p q)` is undefined exactly when a normalized subterm `mv p' q'` has `lv q' = lv p' + 1` and `q' = mv p₂ q₂` with `lv p₂ = lv p'`: the coefficient is a move whose position is at the **same level** as the outer position. (If `q'` is deeper by two or more levels, or by one with `lv p₂ > lv p'`, it is absorbed; `lv p₂ < lv p'` cannot occur with `lv q' > lv p'`.) Write a, a₂ for the ranks of `p'`, `p₂`; both lie in `[zr F n, zr F (n+1))`. Three cases, none decided here:

1. a < a₂: absorbed again by `collapse` (same proof; only the comparison a < a₂ is missing).
2. a = a₂: the tower pattern. `transTower` covers `p' = p₂ = seed` with tower coefficients; in general it needs the reading bases at position `im p'` (target (1)) and the tower recursion over them.
3. a > a₂: a new rank below the next self-position base [hand, from `window_top`]; needs (R1)–(R2) of round 4.

So the method reaches a coefficient-led move exactly when the comparison of the two position ranks inside one level is available. That comparison is the Mixed comparison restricted to one level; `Src.spec` only locates ranks between levels. It could be supplied by `Mixed.cmp` on the sources [hand: not connected here].

## Checks (round 5)

`lake build LogicUnity.CrossRepo.RoadCrossRootCalcNormal`: Build completed successfully (5821 jobs), no error, no warning in the module. `#print axioms` on 5 theorems (`collapse`, `Src.nf_spec`, `transNF_sound`, `transNF_halts`, `test_collapse`): `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. Trimmed log: [build-normal.log](build-normal.log).

---

# Round 6 addendum — the comparison inside a level is connected; same-level coefficients of larger position rank are absorbed; equal and smaller position ranks are not written

21 December 2026, night · same lane · [Lean] · module [RoadCrossRootCalcLevel](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcLevel.lean)

## Proved [Lean]

- **(1) Comparison.** The existing `Mixed.exactLt` (correct on all sources by `Mixed.exactLt_iff`) is used on `Src.term`. No new comparison was needed.
- **(2) Case a < a₂.** `Src.absorb`: if `q2` is position-led and rank `p` < rank `p2`, then `nextOf (level a F β) a = β` for a = rank `p`, β = rank `mv p2 q2`. `Src.nf2` extends `Src.nf`: the coefficient `mv p2 q2` is also returned when `p2` is at the level of `p'` and `p'.term.exactLt p2.term`. `Src.nf2_spec`: `nf2 s = some s'` gives `s'` position-led with the same rank.
- **What is left, as a theorem.** `Src.nf2_stuck`: if `nf2 p = some p'`, `nf2 q = some q'` and `nf2 (mv p q) = none`, then `q' = mv p2 q2` with `p'.lv = p2.lv = some n` and `p2.term.rank F ≤ p'.term.rank F`.
- `transNF2`, `transNF2_sound` (every input), `transNF2_halts` (every `s : Src` with `nf2 s` defined).

## Stopped at (3): not written, no obstruction

Case a = a₂ (equal position ranks, same level n). Construction [hand], each step an instance of a theorem already in the modules:

- reading base `R = pb T n ++ withReader (atBlock V) T _`, `V = im p'`: reachable by the proof of `base_reached` with `factorRows` replaced by `V` and `bRows T 0` by `pb T n` (needs only the initial node over `V` below `pb T n`, which `Src.spec` gives); rank `sliding a F (zr F (n+1))` by `Position.read`;
- coefficient block `W = img T (pb T n) V (im q2)`, of rank β = rank `mv p2 q2` by `free_base` and a = a₂; its initial node is in place below `R` by `reader_initial`;
- the tape `img T R V W` is reached from `R ++ withReader (atBlock V) T _` by `coeff_step` and `InPlace.under`; its rank is the rank of the move by `free_base`, the window being `next_below` with z = `zr F (n+1)` < β.

What is missing is not a lemma but the bookkeeping: the result is an image over a reading base, which `Src.im`/`Src.lv`/`Src.spec` do not describe, so it cannot yet occur as a subterm. Closing (3) needs a normal-form type with a second constructor (image over `k` reading segments at a position) and the analogue of `Src.spec` for it; `reader_initial` at the base `R` is the step for its initial node.

## (4): reduced, not decided

Case a₂ < a (same level). Proved by hand only: β < `sliding a F z` < rank of the move (`prior_fixed`, `next_below`), so the rank is new relative to β and the window is met by the reading base `R` above. The coefficient of rank β must then be in place below `R`, whose in-place descendants are `img T (pb T n) V ·` and layers over `V`. The exact missing statement:

> for position-led sources `p2`, `p'` of the same level with rank `p2` < rank `p'`: `InPlace (im p') (im p2 ++ [nodeRow 3 (slot (im p2))])`.

With it, the frame over `V` descends in place to the initial node over `im p2`, and `reader_initial` gives the coefficient. I have an induction for it when the position of `p2` is below or equal to that of `p'` (strip the coefficient by prefix, descend the position in place, double the frame, `reader_initial`, or `image_initial` when the positions coincide); the case where `p2` has the larger position but the smaller rank (then `p2` ≤ the coefficient of `p'`) is not covered, because the coefficient sits in `im p'` as a layer and not as a standalone block. So it is not established whether case (4) needs anything beyond this family.

## Answer to "is every such source a position-led one or a tower"

Not established. Deeper coefficients and same-level coefficients of larger position rank collapse to their coefficient [Lean]. Equal position ranks give tower-type sources, expected new ranks, construction above [hand]. Smaller position rank: expected new ranks [hand], named only modulo the displayed statement.

## Checks (round 6)

`lake build LogicUnity.CrossRepo.RoadCrossRootCalcLevel`: Build completed successfully (5822 jobs), no error, no warning in the module. `#print axioms` on 5 theorems (`Src.absorb`, `Src.nf2_spec`, `Src.nf2_stuck`, `transNF2_sound`, `transNF2_halts`): `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. Trimmed log: [build-level.log](build-level.log).

---

# Round 7 addendum — towers over a general position are in the class; the smaller-position case is a tower step over one reading segment once a block of the smaller rank has its initial node below the larger position; `Src` is not closed

21 December 2026, night · same lane · [Lean] · modules [RoadCrossRootCalcReading](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcReading.lean), [RoadCrossRootCalcCross](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcCross.lean)

## (1) Case a = a₂: done [Lean]

- **Reading bases at any position.** `seqB T V n k` = `pb T n` followed by `k` reading segments at position block `V`; `seqB_block` (rank `rB F a n k`, the k-th iterate of `sliding a F` at `zr F (n+1)`); `seqB_inplace`: if the initial node over `V` is in place below `pb T n`, every `seqB T V n (k+1)` is in place below `pb T (n+1)` (`frames_inplace`).
- **`tower_step`**: position block `V` of rank a < `zr F (n+1)`, coefficient block `W` of rank b with initial node in place below `seqB T V n k`, and `rB F a n k < nextOf (level a F b) a`: then `img T (seqB T V n k) V W` is a block of rank ρ = `nextOf (level a F b) a`, `zr F (n+1) ≤ ρ < zr F (n+2)`, its initial node is in place below `pb T (n+1)` and below `seqB T V n (k+1)`, and `rB F a n (k+1) < nextOf (level a F ρ) a`.
- **The class.** `Src.lv3` admits `mv p q` when `lv3 q ≤ lv3 p`, or `lv3 q = lv3 p + 1` and `q` is a move whose position has the rank of `p` (`Mixed.exactEq`). `Src.imp T s` = (image, position block of the last frame); in a tower the position block is that of the bottom move and the base has `ht3 s` reading segments. **`Src.spec3`**: block of the Mixed rank, `zr F m ≤ rank < zr F (m+1)`, initial node in place below `pb T m`, and the data a further tower step needs (`Tw`). Iterated towers over any position of the class are included.
- `named_of_inplace`, `Src.named3`: every source of the class has an accepted name in root 0.
- **`Src.nf3`**, `Src.nf3_spec` (values in the class, rank preserved), `trans3`, `trans3_sound` (every input), `trans3_halts` (every `s : Src` with `nf3 s` defined).
- **What is left, as a theorem.** `Src.nf3_stuck`: if the parts have normal forms `p'`, `q'` and the move has none, then `q' = mv p2 q2` with `lv3 p' = lv3 p2` and rank `p2` **<** rank `p'`.

## (2) Case a₂ < a: reduced further, smallest instance named, not closed

- **`Src.coef_below`** [Lean]: for every move `mv p q` of the class, the initial node over the coefficient image `(imp T q).1` is in place below the image of the move. The path is through the base (a prefix of the image), not through the coefficient layer. This settles the case I had left uncovered in round 6 (smaller rank but larger position) when the smaller source is the coefficient.
- **`cross_step`** [Lean]: let `V` (rank a, level n, initial node below `pb T n`), `Y` (rank a₂ < a, `zr F n ≤ a₂`) with `InPlace V (Y ++ [nodeRow 3 (slot Y)])`, and `W` (rank b₂, initial node below `pb T n`). Then `Z = img T (pb T n) Y W` has rank β = `nextOf (level a₂ F b₂) a₂`, its initial node is in place below `seqB T V n 1`, and `img T (seqB T V n 1) V Z` is a block of rank `nextOf (level a F β) a` with initial node in place below `pb T (n+1)`. So the move is a tower step over one reading segment, with the coefficient re-imaged at position block `Y`.
- **`Src.cross_named`** [Lean]: the smallest source of the remaining kind, `u0 = mv t2 (mv t1 seed)` with `t1 = mv seed seed`, `t2 = mv seed t1`, has an accepted name in root 0 denoting its rank.

The statement displayed in round 6 is replaced by this one, which is all `cross_step` needs:

> (G) for sources `s₂`, `s` of the class at one level with rank `s₂` < rank `s`: there is a block `Y` of rank `s₂.term.rank F` with `InPlace (imp T s).1 (Y ++ [nodeRow 3 (slot Y)])`.

Proved: when `s₂` is the coefficient of `s` (`coef_below`). Not proved in general. [hand] The induction: compare positions and coefficients of `s₂` and `s`; equal positions go through the coefficient layer and `image_initial`; a smaller position goes through the position layer, the doubled frame and `reader_initial`; a larger position with `s₂` below the coefficient goes through the base as in `coef_below`. Each branch needs (G) again for a pair of smaller sources and, in the first two, for a base in place of `s`; that recursion over images and bases together is not written.

Also not written: the class does not yet contain cross steps (a third admission clause in `lv3` with `ht3 = 1` and the coefficient re-imaged at `Y`), so `nf3` is still undefined on them, including on `u0`.

## Not established

- Whether the ranks of cross steps are new, or equal to ranks of sources already in the class. `cross_named` names `u0` either way.
- (3) Closure of `Src` and the outermost `raise`: not done.

## Checks (round 7)

`lake build LogicUnity.CrossRepo.RoadCrossRootCalcCross` (builds `RoadCrossRootCalcReading`): Build completed successfully (5824 jobs), no error, no warning in either module. `#print axioms` on 13 theorems (10 in Reading, 3 in Cross): `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. Trimmed logs: [build-reading.log](build-reading.log), [build-cross.log](build-cross.log).

---

# Round 8 addendum — `Src` is closed: the translation halts on the tape of every source built from the seed by `move` (empty index words, no children), under any number of outermost `raise`

21 December 2026, night · same lane · [Lean] · modules [RoadCrossRootCalcChain](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcChain.lean), [RoadCrossRootCalcClosed](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcClosed.lean)

## (1) Statement (G): proved in general, without an induction over the family

(G) follows from two general facts about raw tapes; no case analysis on sources or bases is needed.

- **`cone_chain`**: for a root `N` (valid, stable, deletion-free, ranked) and two nodes `A`, `C` of its cone with rank `A` < rank `C`: `Reaches C A`. Cones are chains. Proof: two calls of one node are nested (`step_join`: the limit calls by `E_prefix_at`, the other cases have one call), then induction on accessibility.
- **`inplace_complete`**: if `X` is a block and `Y` is linked with `Reaches (stem ++ X) (stem ++ Y)`, then `InPlace X Y`. The only calls excluded from `InPlace` are those at an initial node; `initial_exit` shows that a linked block reached through such a call is reached from the block under the initial node (the child carries the row `nodeRow 0 _`, which no linked block has; `frozen`).
- **`inplace_of_ranks`**: blocks `X`, `Y` in place below a common block `U`, rank `Y` < rank `X`: `InPlace X Y`.

So (G) holds with `Y` the image itself, for images and bases alike. No numerical test was run: the general proof replaced the branch-by-branch induction I had described.

## (2) The class is closed [Lean]

- `class_step`: one move over a reading base with `j` segments, given rank `W` < rank of the base < rank of the move. `coef_ready`: the coefficient block is in place below the base by `inplace_of_ranks` (`mul_omega_lt`: b < x = ω^x gives b·ω < x).
- `Src.lv4` admits `mv p q` when `lv4 q ≤ lv4 p`, or `lv4 q = lv4 p + 1` and `q` is a move at a position of the same rank (`sameR`, tower, `ht4 q + 1` segments) or of smaller rank (`lessR`, cross step, one segment). `Src.im4 T (mv p q) = img T (seqB T (im4 T p) n (ht4 (mv p q))) (im4 T p) (im4 T q)`: the position block is always the image of `p`, the coefficient block the image of `q`; no re-imaging.
- **`Src.spec4`**: for `s.lv4 = some m`: `Block (im4 T s) (s.term.rank F)`, `zr F m ≤ s.term.rank F < zr F (m+1)`, the initial node over the image is in place below `pb T m`, and for a move over position `p` of level `n` (`Tw4`): `rB F a n (ht4 s) < rank s < rB F a n (ht4 s + 1)` and rank `s` < `nextOf (level a' F 1) (zr F (n+1))` for every a' with a < a' < `zr F (n+1)` (a = rank `p`).
- **`Src.nf4 : Src → Src`, total**: keep `mv (nf4 p) (nf4 q)` if it is in the class, otherwise return `nf4 q`. **`Src.nf4_spec`**: for every `s`, `nf4 s` is in the class and `s.term.rank F = (nf4 s).term.rank F`. The only moves outside the class are those absorbed by their coefficient (`collapse`).
- **`transSrc T fuel P`** (tape alone as input), `transSrc_sound` (every input: any output is accepted and denotes the rank of `P`, below `height F`), **`transSrc_total`**: `∀ n (s : Src), ∃ fuel i, transSrc T fuel ((Mixed.raise^[n] s.term).tape T) = some i`. `transSrc_cmp`: the three-way test against any accepted name.

Normal-form theorem for this core: every source built from the seed by `move` with empty index words and no children has the rank of a source of the class, which is built by three kinds of move: coefficient at most as deep as the position; tower step (position of the same rank as the coefficient's position); cross step (position of larger rank than the coefficient's position, same level).

## (3) Are cross-step ranks new?

Not decided. `Tw4` puts a cross step and a tower element of height 1 over the same position in the same interval `(rB F a n 1, rB F a n 2)`; `nf4` is not shown to be injective on ranks.

## Still outside

Nonempty index words; children (`d > 0`); a `raise` inside a move.

## Checks (round 8)

`lake build LogicUnity.CrossRepo.RoadCrossRootCalcClosed` (builds `RoadCrossRootCalcChain`): Build completed successfully (5826 jobs), no error, no warning in either module. `#print axioms` on 14 theorems (4 in Chain, 10 in Closed): `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. Trimmed logs: [build-chain.log](build-chain.log), [build-closed.log](build-closed.log).

---

# Round 9 addendum — `raise` inside a move is trivial at grade 1; index words resist: the Mixed-shaped indexed tape over a free base has the right rank and is not in the cone

21 December 2026, night · same lane · [Lean] · module [RoadCrossRootCalcCore](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcCore.lean)

## (1) `raise` inside a move: done for grade 1 [Lean]

By the definition of `Four.grade` (read in `PointerCoverGrade`, not re-proved here) a `raise` over a term that contains a move has grade ≥ 2. So inside a grade-1 source `raise` occurs only over `seed` and raised seeds, whose tape is `factorRows`.

- `core : Mixed → Option Src`: defined on sources built from `seed` by `raise` over atoms and by `move` with `d = 0` and empty word.
- `core_tape`: `core u = some s → u.tape T = s.term.tape T`.
- **`transSrc_core`**: `core u = some s → ∃ fuel i, transSrc T fuel ((Mixed.raise^[n] u).tape T) = some i`, for every `n`.

A `raise` over a move inside a move (grade ≥ 2) is not treated: the raised part is a tape over `largeRows T` and its rank is at least `ceilingAt F`, above every base rank `zr F n` of this family.

## (2) Index words and children: rank side done, cone side resists

**Proved [Lean].** `indexed_free_base`: for blocks `V`, `W` of ranks a, b, a base `U` of epsilon rank z with a ≤ z < `nextOf (level a F b) a`, child blocks `D p` of ranks `r p` (p < d) and an allowed word `w`:
`Block (indexed (img T U V W) (inscribe (atBlock V) W T) D d w) (sectionAfter F a b (amount r d w))`.
With `Mixed.move_eq` this is the rank of `move p q d kids w` when `V`, `W`, `D p` have the ranks of `p`, `q`, `kids p`. So rank equality over a free base holds for all words and children.

**Obstruction [hand].** That tape is not in the cone of root 0 once the amount is infinite. Smallest case: `move seed seed 1 [seed] [0]`, `U = bRows T 0`, `I = img T U factorRows factorRows`, `L = inscribe (atBlock factorRows) factorRows T`, `Z₁ = I ++ L (slot I) ++` (the seed block rooted at that step), of rank G(α₀ + C) with G = `level C F C` and G(α₀) = rank `I`. The tape `K = closeAt U (L (slot U))` is in the cone (it is on the path of `image_initial`) and has rank sup of the iterates of G above z, below rank `Z₁`. If `Z₁` were in the cone, `cone_chain` gives `Reaches Z₁ K`. `K` does not have the prefix `I ++ [stub (slot I)]` of `Z₁`, so by `frozen` the walk passes through `I ++ [stub (slot I)]`, whose rank is ρ^ρ (ρ = rank `I`, `Block.diagonal_rank`), below the next point of G and so below rank `K`. Contradiction. Not formalized.

So the cone carries these ranks on other tapes. The ones found so far: `layer (slot U - 3) I X` for `X` in place below `U` (the index block read by the `back` row, rooted at the first row of the step; in place by `inplace_back` and `InPlace.layered`).

**Exact missing statements.**

- (M1) Rank of an index block over a free base: for `U`, `V`, `W` as above and a block `X` of rank x in place below `U`: `Block (layer (slot U - 3) (img T U V W) X) (G (α₀ + x'))` with 1 + x' = x. The existing `Advances.index` needs the base in the range of G; here the base `U` is not. With (M1) a word with one child letter is translated (index block = image of the child, by `inplace_of_ranks`).
- (M2) For a word with several letters or links: a tape of rank G(α₀ + amount) in the cone. Sums of index blocks are not linked blocks (the children of an initial node carry `nodeRow 0 _`), so the amount cannot be put in one index block in general; and the next index step would need an index row after a base that is itself an index tape, which no call analysed so far produces. Not decided whether such tapes exist in the cone in another shape.

## (3) Children

Same status as (2): the rank is `indexed_free_base`; the cone side is (M1)–(M2).

## The final statement, as far as it goes

`transSrc T fuel P` takes a raw tape. Soundness holds for every tape. Halting is proved for the tapes `(Mixed.raise^[n] u).tape T` with `core u` defined. This is a statement about tapes of sources given syntactically (`core`), not about tapes accepted by the recognizer `decode`; the two agree on this class only through tape equality, which is what `transSrc` tests. "Recognized legal Mixed tape of grade 1" would be `Mixed.Parse.InLanguage T P` with a source of `shape.grade ≤ 1`; the part of it not covered is exactly the sources with `d > 0` or a nonempty index word somewhere.

## Not done

Whether `nf4` is injective on ranks (are cross-step ranks new): not addressed.

## Checks (round 9)

`lake build LogicUnity.CrossRepo.RoadCrossRootCalcCore`: Build completed successfully (5827 jobs), no error, no warning in the module. `#print axioms` on 3 theorems (`core_tape`: `propext`, `Quot.sound`; `transSrc_core`, `indexed_free_base`: `propext`, `Classical.choice`, `Quot.sound`). No `sorry`, no `native_decide`. Trimmed log: [build-core.log](build-core.log).

---

# Round 10 addendum (stopped on request) — (M1) proved; the first source with a child and a nonempty index word is named; the word tape of the cone is built on the free base, not on the image

21 December 2026, night · same lane · [Lean] · module [RoadCrossRootCalcIndex](../../../../../lean/LogicUnity/CrossRepo/RoadCrossRootCalcIndex.lean)

## Proved [Lean]

- **A normal function with one point prepended.** `pre z H`: `z`, then the values of `H`; `pre_normal`.
- **`free_advances`**: for position block `V` (rank a), coefficient block `W` (rank b) and a base rank z with a ≤ z < `nextOf (level a F b) a`: `Advances (inscribe (atBlock V) W T) (pre z (sectionAfter F a b))`. Over a free base the inscribed step runs along z followed by the points of `level a F b` above a. All existing index theorems (`Advances.index`, `advances`) therefore apply with the base itself in the range.
- **(M1) `index_free`**: `Block X (1 + x') → Block (layer (slot U - 3) (img T U V W) X) (sectionAfter F a b x')`.
- **`index_inplace`**: `InPlace (img T U V (W ++ [nodeRow 3 (slot W)])) (layer (slot U - 3) (img T U V W) U)`: the index tape whose index block is the base is below the image with the initial node over its coefficient (doubled inscription, `back` row).
- **`letter_named`**: position block `V`, coefficient block `W` over a reading base `B = seqB T V n j` in the window, index block `X` of rank 1 + x' in place below `B`: the tape `layer (slot B - 3) (img T B V W) X` is the child of an accepted name of root 0 denoting `sectionAfter F a b x'`.
- **`letterSrc_named`**: for `letterSrc = move seed seed 1 (fun _ => seed) [0]` (`letterSrc_legal`, `letterSrc_rank : letterSrc.rank F = sectionAfter F C C C`): an accepted name of root 0 denotes its rank.
- **`indexed_base`**: the index-word tape built on the free base, `indexed U (inscribe (atBlock V) W T) D d w`, is a block of rank `pre z (sectionAfter F a b) (amount r d w)`, for every allowed word and children blocks of ranks `r p`. `indexed_base_rank`: this is `sectionAfter F a b (amount r d w)`, the rank of the Mixed move, when `1 + amount = amount`.

## What this says about shapes [Lean for ranks, hand for the rest]

The Mixed tape of `move p q d kids w` is the word tape built on the image `I = U ++ L (slot U)`. The cone carries the same rank on the word tape built on the base `U` (one step earlier): same letters, same blocks, no initial unit step. The two tapes differ; by the round-9 argument the first is absent from the cone. No new kind of call was needed for one letter.

## Stopped here. Not done

- Formalization of the absence argument of round 9.
- Extension of `Src`, `im4`, `spec4`, `nf4`, `transSrc` by a one-letter move: only the named-tape theorem `letter_named` and its first instance exist. In particular a move with an index word cannot yet occur as position, coefficient or child of another move (no initial node over an index tape is proved in place).
- (M2) Several letters and links. Not proved. [hand] Expected from the calls already analysed: an index block `X ++ [nodeRow 3 (slot X)]` makes the index tape a closing row over its own step, whose children repeat the letter (`inplace_close`, ranks by `Segment.repeat_rank` with `free_advances`); the last block of a repeated tape descends in place, giving non-increasing sums; links over one letter are index blocks with an initial node. Exact missing statement: for an allowed word `w` in a normal form of its amount, `InPlace (pb T (n+1)) (indexed B L D d w ++ [row])`; and the normal form itself (sums of child ranks absorb to non-increasing ones; a link over several letters has the amount of a link over its largest letter). No numerical search was run this round.
- Children with `d > 1`, nonempty words inside sub-sources, `raise` inside a move at grade ≥ 2, injectivity of `nf4` on ranks.

## Checks (round 10)

`lake build LogicUnity.CrossRepo.RoadCrossRootCalcIndex`: Build completed successfully (5828 jobs), no error, no warning in the module. `#print axioms` on 10 theorems: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. Trimmed log: [build-index.log](build-index.log). One repair during wrap-up: the last lines of `letterSrc_rank` were dead (the goal closed at `congr 1`) and were removed before the single build.
