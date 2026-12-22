# CROSS-ROOT — a concrete limit parent outside the chain cones, its rank, and a limit rule for closing rows of an inscribed step over any base; no `LimitLaw` program

22 December 2026 · Claude lane (Fable 5.2), `lanes/main/agents-2026-12-22/cross-root-limit` · [Lean] Candidate A · Components 3, 4, 5, 6 · no A-R number taken

**The full question is not answered.** One class of valid limit parents is given a rank law and one accepted name per class member family; the rule is stated relationally, not as an executable `LimitCode`. A concrete 41-row limit tape is exhibited that no chain walk reaches; that `transFirst` misses it is supported by a hand case analysis and executable checks, not by a Lean proof of `¬CompositeInput`.

Module: [RoadCrossRootLimit](../../../../lean/LogicUnity/CrossRepo/RoadCrossRootLimit.lean) (imports `RoadCrossRootCalcIndex`; namespace `LogicUnity.CrossRepo.RoadCrossRoot.Calc`). All statements assume `g : Jumps T F`; at the epsilon base take `T = epsStep`.

## (1) A parent that the chain does not contain

`missed T = stem ++ closeAt (mRows T) (L (slot (mRows T)))`, with `mRows T` the rows of the Mixed tape `move seed seed` and `L = inscribe (atBlock factorRows) factorRows T`: the Mixed tape followed by its own inscribed step and a closing row over that step. At `epsStep` it has 41 rows.

- [Lean] `missed_block`: it is a block (valid, stable, ranked) of rank `sectionAfter F C C ω`, the ω-th point of `level C F C` after the rank of `move seed seed`.
- [Lean] `missed_absent`: no walk from any chain root `family T n` ends at it (it has a non-seed Mixed tape as a prefix; round-1 `absent`).
- [Lean] `missed_named`: its rank has an accepted name in root 0 (so it is below the height).
- [executable `#guard` at `epsStep`, `archive/scratch/Smoke1.lean`, `Smoke2.lean`] `recognized epsStep` is false (not in the Mixed language), `pureOK` is false, and `transFirst k` returns `none` for k = 0, 1, 2, 4, 6. The last is not evidence of a miss at larger fuel.
- [hand] It is not built by the other clauses of `CompositeInput`. It is a limit, so not `back`. Its last pointer is `slot (mRows T)` ≥ 4, so not `omegaPointer`. The step `L` contains rows with the literal entries 3 and 4 (`stub`, `back`, `readAt`) and its last rows point into the frame; a lifted or relabelled right part (`inflate`, the products, powers and index placements of `Assembled`) cannot contain such rows, and the `next` and `diag` rules end in other rows.

Not claimed: that it is the smallest missed limit tape. I did not enumerate tapes. The tape `stem ++ sequence factorRows (L 9) 2` (the Mixed tape followed by one more inscribed step, 40 rows, rank the next point of `level C F C`) is a smaller candidate of the same kind. Its rank and absence follow the same way (one `Advances` step in place of `range_close`); I did not write them as theorems.

## (2) The expansion law on a class, and a rule

Class: limit parents `stem ++ closeAt U (L (slot U))` with `L = inscribe (atBlock V) W T` for blocks `V` (rank a), `W` (rank b), over a base block `U`. The children are `sequence U (L (slot U)) (2^(m+1))` (`close_child`).

- [Lean] `free_seq`: over a base of epsilon rank z in the window a ≤ z < `nextOf (level a F b) a`, `k` copies have rank `pre z (sectionAfter F a b) k`. The ranks of the children depend on the base only through z.
- [Lean] `advances_close`: for any `Advances T' F'` and `Block U (F' α)`: `Block (closeAt U (T' (slot U))) (F' (α + ω))`.
- [Lean] **`free_close`**: over every base in the window, `closeAt U (L (slot U))` has rank `sectionAfter F a b ω`. `range_close`: over a base of rank `level a F b α`, rank `level a F b (α + ω)`.
- [Lean] `twin_named`: for chain data (`V` with initial node in place below `pb T n`, `W` with initial node in place below the reading base `B = seqB T V n j`, B in the window) the chain's own tape `closeAt B (L (slot B))` is the child of an accepted name of root 0 denoting `sectionAfter F a b ω`.
- [Lean] **`close_law`**: for such chain data there is one accepted name `(0,c)` that denotes the rank of `stem ++ closeAt U (L (slot U))` for every base block `U` of epsilon rank in the window.

So on this class the rule needs no table: the parent's rows give `V`, `W` and the base, and the answer is the name of the chain twin.

What is not done for (2): an executable recognizer of the shape with its correctness, the comparison that decides the window from names, and the wrapping as a `LimitCode` with `safe` and `solves`. `close_law` is the soundness content; it is not a `LimitLaw`.

## (3) What remains, and what replaces the blind-stream argument

Remaining limit shapes: every limit parent other than a closing row over one inscribed step with a base in the window (or in the range of `level a F b`). In particular: closing rows over other segments (index steps with blocks, several frames), limit rows inside a layer, and bases outside the window when the result is not a point with a known chain twin.

For rules that see the parent there is no analogue of A-R2422: the parent determines the stream. I found no obstruction and no general rule. [hand] One natural route fails: putting the parent and the chain in one cone, where `cone_chain` would decide the comparison. Every host tape I could build contains one of the two only through a layer, and the layer scales its rank (product a·x, power a^x, coefficient `nextOf (level a F x) z`); the comparison of the scaled rank with the unscaled one is again a comparison across cones. A host in which both appear unscaled needs a common in-place ancestor of the parent's rows and of a chain block, which exists only if the parent is generated from the chain's own prefix.

## Checks

`lake build LogicUnity.CrossRepo.RoadCrossRootLimit`: Build completed successfully (5829 jobs), no error, no warning in the module. `#print axioms` on 8 theorems (`advances_close`, `free_close`, `twin_named`, `missed_block`, `missed_absent`, `missed_named`, `free_seq`, `close_law`): `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. Trimmed log: [build.log](build.log); scratch and the two smoke files in `archive/scratch/`.

---

# Round 2 (22 December 2026): the parent is missed, the rule as a program, further shapes

Three new modules, each built alone with `lake build`, no `sorry`, no `native_decide`, axioms `propext`, `Classical.choice`, `Quot.sound` only. Nothing existing was edited. Grades as before: [Lean], [hand], [conj], [eval] (= `#eval` at `epsStep`, files in `archive/scratch2/`).

| module | content |
|---|---|
| `RoadCrossRootLimitMissed` | (1): `missed_outside`, `transFirst_missed`, `missed_target` |
| `RoadCrossRootLimitClose` | (2): `base_close`, `any_close`, `closeCode`, `Closing`, `LimitLawOn`, `closeCode_law`, `limitLaw_of_rest`, `missed_solved`; also `reader_close`, `self_close` |
| `RoadCrossRootLimitShapes` | (3): `acts_close`, `index_close`, `index_close_named`, `reader_rank`, `reader_twin`, `root_sup`, `self_twin` |

## (1) `missed epsStep` is outside `CompositeInput` — settled, [Lean]

`M0 := missed epsStep` (41 rows).

- **`missed_outside : ¬ CompositeInput M0`.**
- `transFirst_missed : ∀ fuel, transFirst fuel M0 = none`.
- `missed_target : ∃ x, Target M0 x` (valid, ranked, below the height).

So `transFirst` is not total on limit targets, and A-R2421's remaining class is not empty. The proof is by induction on the derivation, one lemma per clause, each using a fact about the concrete tape that the kernel evaluates (`decide`, no `native_decide`):

| clause | lemma | fact used |
|---|---|---|
| `old` (`Covered`) | `covered_ne`, by recursion on `Recipe` | `.mixed`: `m0_not_recognized`; `.path`: round-1 `missed_absent`; `.add`, `.times`, `.back`: the three lemmas below |
| `pure` | `m0_not_pure` | `skeleton M0 ≠ M0` |
| `block` | `block_ne` | an `Assembled` block has rank `< powerLimit = ε_(ω^ω)`; `M0` has rank `sectionAfter ε C C ω ≥ coreBound > powerLimit` (`power_lt_core`) |
| `add` | `inflate_cases` | if `inflate U D = M0` with `U` valid then `U = M0`, or `U = base` and `base ++ D = M0`: every row of `M0` after the third has an entry `y` with `3 ≤ y ≤` its own index (`m0_back`), which a lifted row cannot have |
| `times` | `omega_ne` | the last row of `M0` has pointer 25, not 3 (`m0_pointer`) |
| `back` | `unary_ne` | `Raw.case M0 = .limit` (`m0_case`) |

No clause resisted. The invariant is "P ≠ M0", which is what the induction needs because `add` and `back` pass to sub-tapes; the two sub-tape cases of `add` return to `M0` itself.

## (2) The closing-row rule as a limit program — done on a class, [Lean]

**Rank law, widened.** `base_close`: for blocks `V` (rank a), `W` (rank b) and ANY base block `U` of epsilon rank z (no window condition),

    Block (closeAt U (inscribe (atBlock V) W T (slot U))) (level a F b (offset (level a F b) z + ω)).

`any_close`: if `a ≤ z < sectionAfter F a b t` for some finite `t`, this is `sectionAfter F a b ω`. So the window of round 1 (`z <` the first point) widens to "z below some finite point"; that is exactly the set of bases whose closing row has the rank of the chain twin.

**The program.** `closeCode : LimitCode` (it ignores the table). On input `P` with fuel `n` it searches codes `c < n`; a code unpairs to two sources `p`, `q : Src` and a number `t`. One attempt (`closeTry`):

1. recover the base: `baseOf P` = the rows of `P` after the stem and before the pointer of the last row (`baseOf_closing` [Lean]: this recovers `U` from `closingTape U V W`);
2. check `P = closingTape (baseOf P) (im4 p) (im4 q)` (equality of tapes; `V`, `W` are found by search over sources, not parsed from the rows), `lv4 p = some m`, `lv4 q = some k`, `k ≤ m`, and `recognized epsStep (stem ++ baseOf P)`;
3. names by `transFirst n`: `iz` of the base, `ia` of `stem ++ im4 p`, `it` of the twin's sequence with `t+1` steps (`twinS`), and the output, the name of the chain twin `twinT` (the closing row over `pb epsStep m`);
4. decide the window with Codex's comparison: `ltName iz ia = false` (a ≤ z) and `ltName iz it = true` (z < `sectionAfter a b t`).

**Class.** `Closing P`: `P = closingTape U (im4 p) (im4 q)` with `lv4` defined on both, `k ≤ m`, `stem ++ U` recognized as a Mixed tape, and its rank z with `rank p ≤ z < sectionAfter ε (rank p) (rank q) t` for some finite `t`.

**Theorems.**
- `closeTry_sound`, `closeCode_safe`: on every `Target P x`, any output denotes `x`. (Soundness does not use the class.)
- `closeCode_solves`: on `Closing P` there is `k₀` with `closeCode P n s` defined for all `n ≥ k₀` and all tables `s`.
- **`closeCode_law : LimitLawOn Closing closeCode`**, where `LimitLawOn K f` is `LimitLaw` with `¬CompositeInput P` replaced by `K P` in `solves` (`limitLaw_iff : LimitLaw f ↔ LimitLawOn (¬CompositeInput ·) f`).
- `LimitLawOn.or`, `LimitLawOn.mono`: laws on classes combine by "try the first, then the second" (`orCode`).
- **`limitLaw_of_rest`**: if `f` is a law on `{P | ¬CompositeInput P ∧ ¬Closing P}`, then `orCode closeCode f` is a `LimitLaw`. This is the exact residue after this round.
- `missed_closing : Closing M0`, and **`missed_solved`**: from some fuel on, `closeCode M0 n s = some i` with `i` denoting the rank of `M0`. The tape that `transFirst` misses is solved by the rule.

Supporting [Lean]: `twin_inplace`, `twinSeq` (the twin and its finite sequences are in place below `pb T (n+1)`, with ranks `sectionAfter F a b t`), `reached_of_inplace` (so they are endpoints of walks from `family T 0`, hence `Covered.path`, hence named by `transFirst`).

**Was a comparison missing?** No, for this class: the window is decided by `ltName` on three `transFirst` names (`comparison`). What limits the class is not the comparison:
- the base must be recognized as a Mixed tape, because that is the only executable test I have that yields "block of epsilon rank". Missing: a decision, from a tape or a name, that a base is a block whose rank is an epsilon number. (`recognized epsStep (stem ++ pb epsStep 0)` is false [eval], so even the chain bases are not in the class as bases; they are covered by `CompositeInput` instead, since the twin is a chain endpoint.)
- `k ≤ m` (coefficient not deeper than the position). The case `k = m+1` needs the taller reading base `seqB … (ht4 …)`, as in `im4`; not done.
- bases below the position (z < a) or at or above all finite points: `base_close` gives the rank, `level a F b (offset z + ω)`, but the twin is the closing row over a chain base in the same class `{z' : offset z' + ω = offset z + ω}`, and I did not produce it.

**Not runnable in practice** [eval]: `transComposite n (stem ++ factorRows) = none` for all `n ≤ 8`, and likewise for the 9-row Mixed tape for `n ≤ 6`. The fuel of `transFirst` bounds an enumeration of addresses, so `closeCode` is a program in the sense of `LimitCode` but I could not execute it to a name. The soundness and stabilization statements are the evidence, not a run.

## (3) Further shapes

Numerical test first [eval, `S3.lean`, `S4.lean`]: for the smallest instance of each shape at `epsStep` — closing row over the inscribed step (bases `mRows`, `pb 0`, `factorRows`, and the twin itself), over a reading segment, over the self-position step, over an index step — the tape passes `patternSyntax`, has `Raw.case = .limit`, is neither `pureOK` nor `recognized`, and its children 0, 1, 2 are exactly `stem ++ sequence U (L (slot U)) (2^(k+1))`. Also `family epsStep 0 == stem ++ closeAt factorRows (movePosition epsStep (slot factorRows))`. Ranks cannot be evaluated; the rank statements below are proofs, not tests.

| shape | rank law | one chain twin? |
|---|---|---|
| closing row over a step adding β to the index of a normal `F'` | [Lean] `acts_close`: `F' (α + β·ω)` from base rank `F' α` | — (general form) |
| over an inscribed step, any epsilon base | [Lean] `base_close` | [Lean] yes on `Closing`; [conj] in general, one twin per class of `offset z + ω` |
| over an index step `placed L X`, `X` of rank β > 0, base in the window | [Lean] `index_close`: `sectionAfter F a b (β·ω)` | [Lean] `index_close_named`, conditional: if a block `Y` of rank β·ω is in place in the chain base, the index letter `Y` on the chain twin is one accepted name for every base in the window. The closing row over the index step `X` has the rank of the index letter β·ω. Not done: producing `Y` from `X` (Codex's `times`/`omegaPointer` is the candidate) |
| over a reading segment at position π, any epsilon base | [Lean] `reader_rank`: `nextOf (firstLevel F (π+1)) z` (uses the existing `sliding_sup`) | [Lean] `reader_twin`: the single step at the position raised by the unit block, `U ++ attach (extendBy [] A) T (slot U)`, has the same rank. Whether that tape is a chain endpoint or a `CompositeInput`: not known; positions that are sums (`extendBy`) are not in the Mixed language |
| over the self-position step, base `pb T n` | [Lean] `self_close`, `root_sup` | [Lean] **`self_twin`**: every such tape has the rank of `family T 0`, which is itself the closing row of the self-position step over the seed |
| limit row inside a layer | [Lean, round 10 of the first lane] `index_free` already takes any block `X`, so a layer whose index block ends in a limit row has rank `sectionAfter F a b x'` with `1 + x' = rank X` | [Lean] `letter_named` when `X` with a last row is in place in the chain base; reduces to the limit block `X` being in the cone |

**Conjecture for an arbitrary limit row over a stable body** [conj; (a) and the listed cases of (b) are Lean]. Write the parent as `stem ++ closeAt U S` with `S` the rows from the pointer target to the last row.
(a) The children are the dyadic repetitions and the rank is their supremum (`close_child`, `Block.close`).
(b) `S` over `U` acts on a normal function `G` with an increment β: the rank of the parent is `G (c + β·ω)`, where `G c` is the least point of `G` above the rank of `U`. So the parent's rank depends on `U` only through that point (inscribed step: `G = level a F b`; index step: the same `G` with increment β; reading segment: `G = firstLevel F (π+1)` reached in one limit; self-position: the root).
(c) Hence one twin per class: the same closing row over the least chain base whose rank lies in the class is a chain endpoint and names the rank; the rule is "name the base, find the chain base of its class by comparison, output the twin's name".
(b) is proved for single steps of the four kinds above. (c) is proved on `Closing` only.

**Limit shapes not covered** (exact list):
1. `S` composed of more than one step (two inscribed steps with different `(V, W)`, a step followed by an index letter and then more steps, …). No rank law. My guess is the least common point of the steps' functions above the base; not tested.
2. Pointer of the last row into the interior of a step, not at a step boundary.
3. Closing row whose pointer crosses a layer boundary (target outside the layer the last row sits in).
4. Bases whose rank is neither an epsilon number nor a point of the step's function (`Jumps.step` needs an epsilon base; `range_close` covers points).
5. Inscribed steps with coefficient deeper than position (`k > m`), and bases outside `[a, sup of finite points)`: rank law holds (`base_close`), no twin produced.
6. Index-step closings in the program: needs the block of rank β·ω in place.
7. Reading-segment closings in the program: needs a name for the step at position π+1.
8. Self-position closings over `pb T n` in the program: `self_twin` gives the rank; adding the clause "output the root's name" was not done.
9. Limit targets that are not closing rows of this form at all (last row a node whose body is not `U ++ S` with `U` a block) — not examined.

## Checks (round 2)

- `lake build LogicUnity.CrossRepo.RoadCrossRootLimitMissed`: completed (6129 jobs); `…LimitClose`: completed (6130 jobs); `…LimitShapes`: completed (6131 jobs). No error, no warning in the three modules. `#print axioms` on 6 + 10 + 7 theorems: standard three only. Trimmed logs: `build-missed.log`, `build-close.log`, `build-shapes.log`; full logs in `archive/`.
- One Lean or lake process at a time throughout; `#eval` files ran in under 10 s each.
- Scratch of this round: `archive/scratch2/` (`M*.lean`, `C*.lean`, `H*.lean` drafts; `S1`–`S5.lean` evaluations; `D1.lean`).
- The claim file was not touched. No commit, no edit to an existing file other than this note.

---

# Round 3 (22 December 2026): the base test, program clauses, one twin per class, new shapes, the form of a limit tape

Two new modules, each built alone with `lake build`, no `sorry`, no `native_decide`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`. Nothing existing was edited.

| module | content |
|---|---|
| `RoadCrossRootLimitTwin` | (a) `goodBase`; (b) `closeG`, `twin_law`, `self_law`, `index_law`, `reader_law`, `all_law`; (c) `jump_close`, `jump_seq`, `class_eq`, `jump_twin`, `acts_twin` |
| `RoadCrossRootLimitForm` | (e) `limit_last`, `close_form` |

## (a) The base test — done, [Lean]

`goodBase U n : Bool` is true when `stem ++ U` is recognized as a Mixed tape, or `U` is the image `im4 s` of a source with `lv4` defined, or `U` is a reading base `seqB epsStep (im4 s) m k` of the chain (for `k = 0` this is the self-position base `pb epsStep m`); the sources and numbers are searched below `n`.

- `goodBase_sound`: `goodBase U n = true → ∃ z, Block U z ∧ ω^z = z ∧ 0 < U.length`.
- `goodBase_mono`, `goodBase_mixed`, `goodBase_src`, `goodBase_seq`: the three families pass, and the last two are composite inputs (endpoints of walks from `family epsStep 0`).
- [eval, `N2.lean`] `goodBase (pb epsStep 0) 1 = true`; `goodBase (im4 (mv seed seed)) 3 = true` while that tape is not recognized as Mixed, so the test admits bases the round-2 class did not.

The route through names was not taken, for a stated reason: `Block U z` needs `Root (stem ++ U)`, which contains `NoDel` (no deletion case anywhere below the tape). That is a property of the tape and its whole cone, and no name or arithmetic on names decides it. Codex's `qiExp` with `cmpName` can decide `ω^z = z` from a name, but not blockhood. So the test is by families with a proved block; a base outside the three families is not admitted even if it is a block of epsilon rank.

## (c) One twin per class, with the comparison — done for single steps, [Lean]

- `jump_close`: for any jumping step `L` of a normal `G` (`Jumps L G`) and any base block `U` of epsilon rank z: `Block (closeAt U (L (slot U))) (G (offset G z + ω))`. `jump_seq`: `t+1` copies have rank `G (offset G z + t)`.
- `class_eq`: if `zB ≤ zU < G (offset G zB + t)` for a finite `t`, then `offset G zU + ω = offset G zB + ω`.
- **`jump_twin`**: for two base blocks `B`, `U` of epsilon rank with `rank B ≤ rank U < rank (sequence B (L (slot B)) (t+1))`, the closing rows over `U` and over `B` have the same rank. The comparison that selects the twin is two comparisons of names: the base against the twin base, and the base against a finite sequence over the twin base. No window relative to the position is involved.
- `acts_close` (round 2) and `acts_twin`: the same for a step that adds β > 0 to the index of a normal `F'`, over bases that are points of `F'`: rank `F' (α + β·ω)`, equal for two bases with `F' αB ≤ F' αU < F' (αB + β·t)`.

The four per-shape laws as instances: inscribed step = `jump_close` with `linked_level`; step at any position = `jump_close` with `Position.atOne`; index step = `index_any` (`tail_advances` turns the jump into an advancing step, `Advances.index` gives the action by β, then `acts_close`). Two are not instances of one normal-function law and I do not claim they are: the reading segment's children are the orbit of `sliding π F`, whose supremum is one jump at position π+1 (`reader_rank`, by the existing `sliding_sup`), and the self-position step's children are the orbit of `ascend`, whose supremum is the root (`self_twin`). The common statement is (a) "rank = supremum of the orbit of the step's rank map"; the form `G (c + β·ω)` holds for the jump and index kinds only.

## (b) Program clauses — [Lean]

**Inscribed steps, general program `closeG`.** One attempt (`tryG`) takes sources `p`, `q` and numbers `m`, `k`, `t`; the twin base is the reading base `gBase p m k = seqB epsStep (im4 p) m k`. It checks `lv4` defined on both sources, `P = closingTape (baseOf P) (im4 p) (im4 q)`, `goodBase (baseOf P) n`; takes the names of the base, of `stem ++ im4 p`, of the twin base, of `gSeq` (`t+1` steps over the twin base) and of `gTwin` (the closing row over the twin base); and requires

    (ltName iz ib = false  ∨  (lvOK p q m k ∧ ltName iz ia = false))  ∧  ltName iz it = true.

The first alternative is the comparison of `jump_twin`; the second is the position-led case of round 2 (twin base `pb m`, base above the position).

- `closeG_safe`: sound on every target. `closeG_law : LimitLawOn ClosingG closeG`.
- `ClosingG P`: `P = closingTape U (im4 p) (im4 q)` with `lv4` defined on both, `goodBase U`, and for some `m`, `k`, `t`: `stem ++ U`, the twin base, `gSeq` and `gTwin` are composite inputs, `rank U < rank gSeq`, and `rank (twin base) ≤ rank U` or (position-led, `k = 0`) `rank p ≤ rank U`.
- Explicit parts: `closing_sub : Closing P → ClosingG P`; `closingG_led` (position-led sources, any tested composite base with rank in `[rank p, some finite point)`, so chain bases and source images are now admitted); `closingG_chain` (twin over any reading base `seqB (im4 p) n j` in the window with the coefficient in place in it — this is the case of a coefficient deeper than the position — and any tested base between that reading base and a finite sequence over it).
- `missed_covered3`: the tape `transFirst` misses is in the class.

**Twin maps.** `twin_law`: if `tw P n = some Q` implies `Q` has the rank of `P`, and `tw` is monotone in the fuel, then `fun P n _ => (tw P n).bind (transFirst n)` is a law on `{P | ∃ n Q, tw P n = some Q ∧ CompositeInput Q}`. Three clauses:

| clause | twin | class | status |
|---|---|---|---|
| `self_law` | `family epsStep 0` | `SelfClosing`: closing row of the self-position step over `pb epsStep m` | explicit class, complete |
| `index_law` | the index step with the letter `X ++ [nodeRow 3 (slot X)]` on the same base (`index_any`: same rank over any epsilon base; the block of rank β·ω is `Block.first`, `omegaPointer` was not needed) | `IndexClosing`: `X = im4 r`, tested base, and the twin is a composite input | class is semantic. `letter_inplace`: over a chain reading base, with the letter in place in it, the twin is in place below `pb T (n+1)`, hence a chain endpoint. I did not state the resulting membership theorem: the search returns the first matching code and I did not prove the match unique |
| `reader_law` | the step at position π+1 on the same base (`reader_twin`) | `ReaderClosing`: tested base and the twin is a composite input | class is semantic and I know no member: whether the step at a raised position is ever a composite input is the obstruction |

**Combined.** `allCode := orCode closeG (orCode self (orCode index reader))`, `all_law : LimitLawOn Covered3 allCode`, `Covered3 := ClosingG ∨ SelfClosing ∨ IndexClosing ∨ ReaderClosing`, and `limitLaw_of_rest3`: a law on `{P | ¬CompositeInput P ∧ ¬Covered3 P}` completes a `LimitLaw`.

Not obtained in (b):
- bases below the position and bases at or above all finite points over every reading base: the twin base would have to be a closing row or a base below the position, and `gBase` ranges over reading bases only;
- self-position closings over bases other than `pb m`.

## (d) New shapes — [eval] and [hand] only

[eval, `N1.lean`, base `pb epsStep 0`]
- Two-step segments (inscribed twice; inscribed then base step; inscribed then reader; reader then inscribed): each tape passes `patternSyntax`, is a limit, and children 0–2 are the dyadic repetitions of the pair.
- The same inscribed step twice: children 0–2 equal `sequence U L (2^(k+2))`. [hand] So the rank is that of the single-step closing row. Not proved in Lean (needs `sequence U (L j ++ L j') n = sequence U (L j) (2n)` from the segment's shift law).
- Pointer into the interior of the step (each of the 16 rows) and into the base (each row): every such tape passes `patternSyntax` and is a limit; the children copy the rows from the pointer to the end.

Rank laws:
- Two different steps: [conj] the least ordinal above the base rank that is a limit of points of both steps' functions. No Lean, no test of the value.
- Pointer into a step or into the base: `close_form` makes the tape a closing row over the prefix base with the remainder as segment. The law of (c) does not apply, for two exact reasons: the prefix's rank need not be an epsilon number (so `Jumps.step` has no hypothesis), and the remainder is not a step from that base (it starts inside a step, so it is not `L (slot U)` for a `Segment`). No rank law.
- Pointer across a layer boundary: if it targets the start of the step under the layer this is the index-step closing (covered); if it targets a row of the index block it is a limit row inside a layer (`index_free`); otherwise it is the interior case.

## (e) The form of a limit tape

[Lean] `limit_last`: `Raw.case P = .limit → ∃ D p q w, P = D ++ [([0,1,2,p,q,w],3)]`. `close_form`: `stem ++ (R ++ [nodeRow p (slot R)]) = stem ++ closeAt (R.take (p-4)) (R.drop (p-4))` for `4 ≤ p ≤ slot R`.

So every limit tape that starts with `stem` and whose last row is a node row with pointer ≥ 4 IS of the form `stem ++ closeAt U S`; the list of shapes is a list of what `U` and `S` are. Tapes not of this form exist below the height: limit tapes whose pointer is 3, and limit tapes that do not start with `stem` (pure tapes, sums `inflate U D`).

**Classification** [conj; only the two lemmas above are proved, and I did not prove that the last row of a valid limit tape is `nodeRow p (length)`]. A valid limit tape `P` below the height is one of:
1. pure (`skeleton P = P`) — Codex's `pure`;
2. pointer 3: `base ++ D ++ [nodeRow 3 …]`, rank `rank(D)·ω` (`Block.first` for blocks) — Codex's `times` when `D` is isolated;
3. third row not the leaf row, pointer > 3: the limit row belongs to a lifted summand — Codex's `add` when the summands are composite;
4. `stem ++ closeAt U S`, split by
   - 4a. `U` a block of epsilon rank and `S` one step (jump at a position, inscribed, index, reading, self-position): rank laws of (c), program clauses of (b);
   - 4b. `U` a block of epsilon rank and `S` several steps: no law;
   - 4c. `S` not aligned with steps, or `U` not of epsilon rank: no law.

## Where the combined program is a law, and the complement

`orCode allCode f` is a `LimitLaw` as soon as `f` is a law on the complement (`limitLaw_of_rest3`). `allCode` alone is a law on `Covered3`:
- `ClosingG`: inscribed-step closing rows of two sources over a tested, composite base whose rank is below a finite sequence over a chain reading base at the same position and above that reading base (or, position-led, above the position), the three twin tapes being composite inputs. Proved members: `Closing` of round 2, `closingG_led`, `closingG_chain`.
- `SelfClosing`: self-position closing rows over `pb epsStep m`.
- `IndexClosing`, `ReaderClosing`: index-step and reading-segment closing rows over a tested base whose twin is a composite input (semantic; no proved member for the reader).

Complement, among limit targets that are not composite inputs:
1. inscribed-step closing rows over a base that fails `goodBase`, or whose rank is below the position, or at or above every finite sequence over every reading base;
2. inscribed-step closing rows whose `V` or `W` is not a source image with `lv4` defined;
3. index-step and reading-segment closing rows whose twin is not a composite input; index letters other than source images;
4. self-position closing rows over other bases;
5. closing rows over several steps, and closing rows not aligned with steps (4b, 4c);
6. cases 2 and 3 of the classification when Codex's `times` / `add` side conditions fail.

## Checks (round 3)

- `lake build LogicUnity.CrossRepo.RoadCrossRootLimitTwin`: completed (6132 jobs), 20 `#print axioms` lines, standard three only. `…LimitForm`: completed (6133 jobs), `propext`, `Quot.sound`. No error, no warning in either module. Trimmed logs `build-twin.log`, `build-form.log`; full logs in `archive/`.
- One Lean or lake process at a time; evaluations under 10 s each.
- Scratch: `archive/scratch3/` (`T1`–`T4.lean`, `F1.lean` drafts; `N1.lean`, `N2.lean` evaluations).
- The claim file was not touched. No commit, no edit to an existing file other than this note.

---

# Round 4 (22 December 2026): the classification as a theorem, the iteration law, repeated and composed steps

One new module, built alone with `lake build` (6134 jobs, completed), no `sorry`, no `native_decide`, 13 `#print axioms` lines, all `propext`, `Classical.choice`, `Quot.sound`. Nothing existing was edited.

Module: `RoadCrossRootLimitIter` (imports `RoadCrossRootLimitForm`).

**Done: (1), (2), (3), and (4) in the form stated below. Not done: (5) and (6). I stopped there because of the working budget of this run, not because of a mathematical obstruction found in (5); (6) has a specific missing statement.**

## (1) The classification — [Lean]

- `valid_limit_row`: a valid limit tape is `D ++ [nodeRow p (D.length+1)]` with `3 ≤ p ≤ D.length`.
- **`limit_split`**: a valid limit tape is `omegaPointer D` (pointer 3), or `stem ++ closeAt U S`, or does not start with `stem` and has pointer at least 4. "Pure" is not a fourth exclusive case; it is a property that cuts across the three.
- `Residue P`: not pure, and one of
  - `P = omegaPointer D` and not all of `CompositeInput (base ++ D)`, `Stable (base ++ D)`, `Isolated D`, `0 < D.length`;
  - `P = stem ++ closeAt U S`, `¬ Covered3 P`, `¬ CompositeInput P`;
  - `P` does not start with `stem`, has pointer ≥ 4, and `¬ CompositeInput P`.
- **`limit_classified`**: for a valid limit tape, `CompositeInput P ∨ Covered3 P ∨ Residue P`. Pure tapes go to Codex's `pure`; ω-pointer tapes with the side conditions go to `times`.

What this does and does not give: the split and the last row are syntactic and proved. `Residue` still contains `¬ CompositeInput P` in two of its three branches, so it is not a decidable predicate on tapes; the syntactic part is the three-way shape, the rest is the negation of semi-decidable classes. I did not find a syntactic description of the third branch (Codex's `add` covers sums whose summands are composite; I did not prove that every tape of the third shape is such a sum).

## (3) The iteration law — [Lean]

**`iter_close`**: let `S` be a segment and `C` a class of bases with `C U z → Block U z ∧ 0 < U.length` and `C U z → C (U ++ S (slot U)) (f z)`. If the iterates `f^[n] z` are non-decreasing, then for `C U z`:

    Block (closeAt U (S (slot U))) (⨆ n, f^[n] z).

**`iter_least`**: for monotone `f` with `u < f u`, that supremum is the least ordinal above z closed under `f` (`∀ u < y, f u < y`).

`jump_iter` is the jump law as an instance (class `EpsBase`: block of epsilon rank; `f = nextOf G`); together with `jump_close` it identifies `⨆ n, (nextOf G)^[n] z = G (offset G z + ω)`. The reading segment and the self-position step have the same form with `f = sliding π F` and `f = ascend`; I did not restate `reader_rank` and `self_close` through `iter_close` (they are proved directly from `Block.close`, which is the same argument).

So every remaining single-segment shape reduces to: identify `f` and the class it preserves, then name the least closed ordinal above z.

## (2) The same step repeated — [Lean] for twice

- `two S S' j := S j ++ S' (j + (S j).length)`; `segment_two`: it is a segment.
- **`twice_close`**: under the hypotheses of `iter_close`, the closing row over `two S S` has rank `⨆ n, f^[n] z`, the rank of the single-step closing row. `twice_jump`: for a jumping step, `G (offset G z + ω)`.
- Program: `twiceCode` maps `stem ++ closeAt U (two L L (slot U))` (inscribed step of two sources, tested base) to the single-step closing row and runs `closeG` on it. `twice_law : LimitLawOn TwiceClosing twiceCode`, `TwiceClosing P := ∃ n Q, twiceTwin P n = some Q ∧ ClosingG Q`. `all_law4 : LimitLawOn Covered4 allCode4`, `Covered4 := Covered3 ∨ TwiceClosing`.

Only m = 2 is in Lean. For m copies the same proof works with the m-fold segment; not written.

## (4) Two different steps — the conjecture is proved in closure form; a twin exists when one step dominates

- [Lean] `two_close`: the closing row over `two S S'` has rank `⨆ n, (f' ∘ f)^[n] z`.
- [Lean] `iter_least` applied to `f' ∘ f`: this is the least ordinal above z closed under `f' ∘ f`. For inflationary monotone `f`, `f'` that is the same as closed under both. [hand, one line] For jumping steps, "closed under `nextOf G`" means "a limit of points of `G`", so the round-3 conjecture (least common limit of points of both functions above the base rank) holds. The last translation is not in Lean.
- [Lean] `dom_sup`: if `f u ≤ f' u` for all u (with `f'` monotone, both inflationary), then `⨆ (f' ∘ f)^[n] z = ⨆ f'^[n] z`.
- [Lean] **`two_jump`**: for jumping steps of `G` then `G'` with `range G' ⊆ range G`, the closing row over the pair has rank `G' (offset G' z + ω)`, the rank of the closing row over the second step alone. So the chain twin is the single-step twin of the dominant step.
- Not proved: the instance for two inscribed steps. [hand] At one position with coefficients b < b', the points of `level a F b'` are fixed points of `level a F b` (`level_smaller`), hence in its range; at positions a < a', `prior_fixed` gives the same above the coefficient. If that holds in general, one of the two steps always dominates and no new rank appears. I did not prove the range inclusion, the case where the dominant step comes first (the symmetric `dom_sup`), or add the clause to the program.

## (5) Pointer into the interior of a step — not done

No instance proved. What the iteration law says: it needs a class `C` of bases preserved by "append the rows from the pointer to the end"; for an interior pointer the appended rows are not `S (slot U)` for a segment over the prefix, so `iter_close` does not apply as stated, independently of whether the prefix's rank is an epsilon number. [hand, unproved] For the smallest instance, pointer at the node row of one base step over a base of rank `ε_α`, the copies are closing rows over closing rows, and I expect ranks `ε_(α + ω^k)` with supremum `ε_(α + ω^ω)`. Missing statement: a rank law for a closing row whose segment itself ends in a closing row.

## (6) Is a step at a raised position a composite input? — not decided

Smallest instance: `rt = stem ++ (pb epsStep 0 ++ attach (extendBy [] (atBlock factorRows)) epsStep (slot (pb epsStep 0)))`, 28 rows, a limit tape, not pure, not Mixed-recognized.
- The `missed_outside` technique does not transfer directly: its `path` clause used round 1's `missed_absent`, which rests on a non-seed Mixed prefix; `rt` has the chain prefix `stem ++ pb epsStep 0`, so absence from the cones needs a new argument.
- [eval, `B1.lean`] A bounded search of the cone below `stem ++ pb epsStep 1` (child index < 3, at most 150 rows, depth 12) finds 37 tapes, none with `rt` or the reader closing row as a prefix. The search is not evidence: it also fails to find tapes known to be in the cone (`stem ++ seqB epsStep factorRows 0 1`), so the bounds are too small.
- Missing statement, either way: `InPlace (pb T (n+1)) (pb T n ++ attach (extendBy [] (atBlock V)) T (slot (pb T n)))` for `V` in place in `pb T n`, or its refutation. `frames_inplace` gives the analogous fact for the position `a + a` (`extendBy V (atBlock V)`), not for `a + 1`.

## Class and complement, as predicates

- `all_law4 : LimitLawOn Covered4 allCode4`, with `Covered4 P := ClosingG P ∨ SelfClosing P ∨ IndexClosing P ∨ ReaderClosing P ∨ TwiceClosing P`.
- `limit_classified`: every valid limit tape satisfies `CompositeInput P ∨ Covered3 P ∨ Residue P`.
- Complement for a full `LimitLaw`: `Residue P ∧ ¬ TwiceClosing P`. The theorem "a law on that complement completes a `LimitLaw`" is `limitLaw_of_rest3` for `Covered3`; the `Covered4` version is the same two lines and is not stated in the module.

## Checks (round 4)

- `lake build LogicUnity.CrossRepo.RoadCrossRootLimitIter`: completed (6134 jobs), no error, no warning in the module; 13 axiom lines, standard three. Trimmed log `build-iter.log`; full log in `archive/`.
- One Lean or lake process at a time; evaluations under 10 s.
- Scratch: `archive/scratch4/` (`I1.lean`, `I2.lean` drafts; `B1.lean` search).
- The claim file was not touched. No commit, no edit to an existing file other than this note.

---

# Round 5 (22 December 2026): m copies, the interior pointer, the completion theorem

One new module, built alone with `lake build` (6135 jobs, completed), no `sorry`, no `native_decide`, 7 `#print axioms` lines, all `propext`, `Classical.choice`, `Quot.sound`. Nothing existing was edited.

Module: `RoadCrossRootLimitInner` (imports `RoadCrossRootLimitIter`).

**Done: (1)(ii), (1)(iii), and (2) for the smallest instance, with its rank proved and a twin. Not done: (1)(i), (3), (4). I stopped after (2) because the working budget of this run was used up; (3) and (4) were not attempted in this round and did not "resist".**

## (1) Residue

- (ii) [Lean] `limitLaw_of_rest4`: a law on `{P | ¬CompositeInput P ∧ ¬Covered4 P}` combined with `allCode4` is a `LimitLaw`.
- (iii) [Lean] `many S m` is `m+1` copies of the step `S` (`segment_many`: a segment). **`many_close`**: under the hypotheses of `iter_close` the closing row over `many S m` has rank `⨆ n, f^[n] z` for every `m`. `many_jump`: for a jumping step, `G (offset G z + ω)`. Not added to the program (the `twiceCode` reduction generalizes clause by clause; not written).
- (i) Not decided. I did not prove that a valid limit tape that does not start with `stem` and has pointer ≥ 4 is one of Codex's sums, and I did not search for a smallest counterexample.

## (2) Pointer into the interior of a step — smallest instance, [Lean]

The tape: base `U` of rank `ε_ α`, one base step `epsStep j = [stub j, nodeRow j (j+1)]` at `j = slot U`, then a last row pointing at the node row. By `close_form` it is `closeAt (U ++ [stub j]) [nodeRow j (j+1)]`.

- **Children** (`seq_cap`): `sequence (U ++ [stub j]) [nodeRow j (j+1)] (n+1) = U ++ capN epsStep n j`, where `capN T n = capStep^[n] T` is the step closed `n` times. So child `k` is the base followed by the base step closed `2^(k+1) - 1` times. The prefix `U ++ [stub j]` is never used as a base: the children are steps over `U` itself.
- **The class and the operation.** The class is not a class of bases with one segment; it is one base with a family of segments indexed by the stage, as the coordinator anticipated. `cap_acts`: closing a step that adds β to the index of a normal function gives a step that adds β·ω. `capN_acts`: if `T` adds 1 then `capN T n` is a segment that adds `ω^n`. So the children have ranks `ε_ (α + ω^n)`.
- **Rank** (`inner_close`): `Block (closeAt (U ++ [stub (slot U)]) [nodeRow (slot U) (slot U + 1)]) (ε_ (α + ω^ω))`. The value expected in round 4 is confirmed.
- **Twin** (`inner_twin`): the index step with the letter `[nodeRow 3 4, nodeRow 4 5]` (a block of rank `ω^ω`, from `unit.first` and `Block.omega`) over the same base, `U ++ placed epsStep [nodeRow 3 4, nodeRow 4 5] (slot U)`, has rank `ε_ (α + ω^ω)`. Whether that tape is a composite input for a given base was not examined; no program clause was written.

Answers to the two questions of the brief: the prefix's rank is not an obstacle to the rank law at all (the proof never ranks the prefix; `Block.close` needs only the first child and the sequences to be blocks). And `iter_close` in its round-4 form does not cover this instance, because the segment changes with the stage; the proof goes through `Block.close` directly with the family `capN`.

What is not proved: the general interior pointer (pointer at an arbitrary row of an arbitrary step). The instance suggests the general statement — a pointer at the closing row of a step `T` that adds β over base `U` gives children `U ++ capN T n`, ranks `F (a + β·ω^n)`, supremum `F (a + β·ω^ω)` — and `cap_acts` / `capN_acts` are already general in `T`; `seq_cap` is proved for `epsStep` only.

## (3), (4) — not attempted this round

- (3) `InPlace (pb T (n+1)) (pb T n ++ attach (extendBy [] (atBlock V)) T (slot (pb T n)))`: still open, as stated in round 4.
- (4) Dominant step first; the range inclusion for two inscribed steps; the program clause: still open, as stated in round 4.

## Class, residue, and how far the residue is from empty

- Law: `all_law4 : LimitLawOn Covered4 allCode4`, `Covered4 = ClosingG ∨ SelfClosing ∨ IndexClosing ∨ ReaderClosing ∨ TwiceClosing`. Completion: `limitLaw_of_rest4`.
- Classification: `limit_classified` (valid limit tape ⟹ `CompositeInput ∨ Covered3 ∨ Residue`).
- Rank laws that are proved but are not program clauses: `many_close` (m copies), `two_jump` (two steps, second dominant), `inner_close` (interior pointer, smallest instance), `reader_rank` without a member of its class.

The residue is far from empty. Remaining shapes of valid limit tapes below the height, as I now see them:
1. tapes not starting with `stem` (pointer ≥ 4) that are not pure — not analysed;
2. ω-pointer tapes failing a `times` side condition — not analysed;
3. closing rows whose segment is any word in steps and closings other than one step, one step repeated, or two jumping steps with the second dominant;
4. interior pointers other than the smallest instance;
5. bases outside `goodBase`, below the position, or beyond every finite sequence over every reading base;
6. the semantic classes (`IndexClosing`, `ReaderClosing`) where the twin is not known to be a composite input.

My assessment, as a judgment and not a result: a full `LimitLaw` is not reachable by adding one twin clause per shape. `inner_close` shows why: closings nest, each nesting multiplies the increment by ω, and a pointer inside a step already produces `ω^ω`; segments are arbitrary words in steps and closings, so the shapes are unbounded and each new one needs its own twin tape and its own proof that the twin is a composite input. What the last two rounds do supply is uniform: `iter_close` / `Block.close` say the rank is the supremum of the iterates of the segment's rank operation, and `acts_close`, `cap_acts`, `capN_acts`, `jump_close`, `dom_sup` compute that supremum as ordinal arithmetic on the index (`+ β·ω`, `· ω`, `ω^n`, least closure point). So the route I would now take is a recursive evaluator on the segment that returns the increment as a name-level expression and uses Codex's arithmetic on names (addition, ω-multiplication, exponentiation) to name `F (a + increment)` directly, with twins kept only where no arithmetic expression is available (the reading segment's raised position, the self-position root). I have not built any part of that evaluator.

## Checks (round 5)

- `lake build LogicUnity.CrossRepo.RoadCrossRootLimitInner`: completed (6135 jobs), no error, no warning in the module; 7 axiom lines, standard three. Trimmed log `build-inner.log`; full log in `archive/`.
- One Lean process at a time. No numerical evaluation was run this round.
- Scratch: `archive/scratch5/` (`J1.lean`, `J2.lean` drafts; `J1.lean` contains a `sorry` placeholder and is a draft only, the module has none).
- The claim file was not touched. No commit, no edit to an existing file other than this note.

---

# Round 6 (22 December 2026): segment expressions, the increment, one rank theorem, a parser by enumeration

One new module, built alone with `lake build` (6136 jobs, completed), no `sorry`, no `native_decide`; 8 `#print axioms` lines, none beyond `propext`, `Classical.choice`, `Quot.sound`. Nothing existing was edited.

Module: `RoadCrossRootLimitExpr` (imports `RoadCrossRootLimitInner`).

**Done in Lean: (1), (2), (3). (4): a parser by enumeration with soundness, tested; no completeness theorem and no structural parser. (5): an analysis only. No program clause was written this round, so the class on which the combined program is a law is unchanged (`Covered4`).** I stopped at (5) because the working budget of this run was used up.

## (1) The grammar — [Lean]

`SegE ι`: `atom i`, `cat a b`, `rep a m` (`m+1` copies), `cap a` (closing). `SegE.den A e : ℕ → Pat` is the segment for a family of atoms `A : ι → ℕ → Pat` (`cat` is `two`, `rep` is `many`, `cap` is `capStep`).

Atoms for an advancing step `L` (`advAtoms L X`): `none` is the step itself, `some i` is the index step `placed L (X i)` by a letter block `X i`. Reading segments and the self-position step are not atoms.

## (2) The increment — [Lean]

`SegE.inc w e`: atom ↦ its weight, `cat` adds, `rep a m` multiplies by `m+1`, `cap` multiplies by ω.

**`SegE.spec`**: if `F` is normal and every atom is a segment acting on `F` (`Acts`) with a positive increment, then every expression is a segment acting on `F` with increment `inc`, and `inc` is positive. (`two_acts`, `many_acts`, and round 5's `cap_acts` are the three recursion steps.)

Side conditions, exactly:
- one normal function `F` for all atoms. For an advancing step and its index steps this holds (`adv_spec`: weight 1 for the step, the rank of the letter for an index step, letters of positive rank). For a jumping step of `G` over a base of epsilon rank z the function is `pre z (fun ξ => G (offset G z + ξ))`, which depends on the base; so steps of two different level functions are not in one grammar.
- Two steps with different functions: not covered by `SegE.spec`. Round 4's `two_jump` is the only statement (second step dominant: the first is absorbed). I did not prove an absorption rule inside the grammar.

`inner_close` and the grammar: `den_capE`, `inc_capE` give `den (capE i n) = capN (A i) n` with increment `w i * ω^n`, which is round 5's `capN_acts`. The interior-pointer tape itself is not `closeAt U (den e …)` for its prefix base (its children are `U ++ den (capE n)`), so its rank theorem remains `inner_close`; the grammar supplies the ranks of its children, not the tape.

## (3) The rank theorem — [Lean]

- **`SegE.close`**: for a base block `U` of rank `F a`, `Block (closeAt U (e.den A (slot U))) (F (a + e.inc w * ω))`.
- **`jump_expr_close`**: for a jumping step of `G`, any epsilon base of rank z, and letters `X i` of positive rank, `Block (closeAt U (e.den (advAtoms L X) (slot U))) (G (offset G z + e.inc … * ω))`.
- `eps_expr_close`: over the base step and a base of rank `ε_ α`: `ε_ (α + inc e * ω)`.

These replace the per-shape laws for: one step, m copies, closings of any depth, index steps, and any word in them, over one function. They do not replace `reader_rank`, `self_twin`, `two_jump`, `inner_close`.

## (4) Parsing — by enumeration, [Lean] soundness, [eval] tests

`SegE.ofNat dec f c` decodes an expression from a number; `parseSeg A dec U S n` returns the first expression with code below `n` whose segment at `slot U` equals `S`.

- `parseSeg_sound`: `parseSeg A dec U S n = some e → e.den A (slot U) = S`.
- `parsed_eps_close`: a parsed closing row over a base of rank `ε_ α` has rank `ε_ (α + inc e * ω)`.
- Not proved: completeness (every `S` of the form `den e (slot U)` is found at some fuel). It needs an encoding with `ofNat (code e) = e`; not written. This is not a structural parser of rows.

[eval, `P1.lean`, base `pb epsStep 0` unless stated]

| tape | parse |
|---|---|
| `missed epsStep` (inscribed atom) | `s` |
| inscribed step twice | `(ss)` |
| inscribed step closed | `cap(s)` |
| base step, then base step closed | `(s cap(s))` |
| three base steps (`many epsStep 2`) | `(s(ss))` — an equal segment, different bracketing |
| interior pointer (prefix base `B0 ++ [stub]`) | none, as expected |
| inscribed step then base step (two different atoms' functions) | none in the one-atom grammar, as expected |

## (5) Naming — analysis only, [hand]; I did not read Codex's name arithmetic for this

- For base-step words over a base of rank `ε_ α`, the value to name is `ε_ (α + inc e · ω)`. With Codex's operations as listed in the brief (index of an epsilon number and epsilon enumeration both restricted to indices below `ω^ω`), the route "index of the base, add the increment, enumerate" works exactly when `α + inc e · ω < ω^ω`, that is for ranks below `ε_(ω^ω)`. Round 5's smallest interior pointer (index `α + ω^ω`) is already outside, and so is every closing row over a base of rank at least `ε_(ω^ω)`, which includes every base in `goodBase` (their ranks are at least `coreBound`).
- So the missing operation is not more arithmetic on increments (sums, finite multiples, ω-multiples and ω-powers of the increment are covered); it is the enumeration at large indices: a name for `G (c + δ)` from a name of a base whose least point above is `G c` and a named δ, for `G = ε` beyond `ω^ω` and for `G = level a F b`.
- Does the chain supply it? In one place, yes: round 10's `letter_named` / round 3's `letter_inplace` name `sectionAfter F a b x'` by the index step with a letter block of rank `1 + x'` placed on the chain twin, when that block is in place in the reading base. That is "`level a F b` at index offset + x'" with x' given by a block. So one twin construction would serve the whole grammar: build from `e` a letter block `Y_e` of rank `inc e · ω` (blocks for `· ω` and for powers exist: `Block.first`, `Block.omega`; for sums I have no construction) and use the single index-step twin `B ++ placed L Y_e (slot B)` over the chain base selected by the comparison of `jump_twin`. Not built; the two missing pieces are a block for a sum of two given block ranks, and in-place-ness of `Y_e` in the reading base.

## What the grammar covers, and what stays outside

Covered by a rank theorem (not by the program): closing rows `stem ++ closeAt U S` with `S` a word in one advancing step, its index steps and closings, over a block base (of epsilon rank for a jumping step). I cannot give a fraction of the residue; the residue is not enumerated.

Outside the grammar:
- concatenations of steps with different functions (other than `two_jump`);
- reading segments and the self-position step, and words containing them;
- interior pointers seen from their prefix base (only the smallest instance has a rank, `inner_close`);
- tapes not starting with `stem`; ω-pointer tapes failing a `times` side condition;
- bases that are not blocks of the required kind.

Program: unchanged. `all_law4 : LimitLawOn Covered4 allCode4`, completion `limitLaw_of_rest4`, classification `limit_classified`.

## Checks (round 6)

- `lake build LogicUnity.CrossRepo.RoadCrossRootLimitExpr`: completed (6136 jobs), no error, no warning in the module; 8 axiom lines (`SegE.spec`, `SegE.close`, `jump_expr_close`, `eps_expr_close`, `inc_capE`, `parsed_eps_close`: standard three; `den_capE`: `propext`, `Quot.sound`; `parseSeg_sound`: none). Trimmed log `build-expr.log`; full log in `archive/`.
- One Lean or lake process at a time; the evaluation ran in under 5 s.
- Scratch: `archive/scratch6/` (`E1.lean`, `E2.lean` drafts; `P1.lean` parser tests).
- The claim file was not touched. No commit, no edit to an existing file other than this note.

---

# Round 7 (22 December 2026): one index-step twin for the words in one step, and its program clause

One new module, built alone with `lake build` (6137 jobs, completed), no `sorry`, no `native_decide`; 6 `#print axioms` lines, all `propext`, `Classical.choice`, `Quot.sound`. Nothing existing was edited.

Module: `RoadCrossRootLimitLetter` (imports `RoadCrossRootLimitExpr`).

**Result: for words in ONE step and its closings (no index-letter atoms), the letter needs no sums, one index-step twin over the same base has the rank, and the clause is in the program on a class defined by "the twin is a composite input". Not done: the twin over the chain base (in-place-ness of the letter), grammars with index-letter atoms, the encoding `ofNat (code e) = e`, and item (5).** I stopped at step (3) for the exact statement given below; the working budget of this run was also used up.

## (1) What I read on Codex's side — a targeted search, not a full read

I did not read A-R2404, A-R2405, A-R2418 or `CROSS-ROOT.md` in full this round. I listed the existing `Block.*` constructors in the `BOPathProduct*` / `BOPathPosition*` / `BOPathIndex*` modules and searched the `RoadCrossRoot*` modules for block statements with a sum.

- (ii) Blocks for `· ω` and powers exist and I used them: `Block.first` (`a·ω`), `Block.omega` (`a^ω`), `Block.finite` (`a^n`), `Block.opow` (`a^b`, as `layer 1 U V`), `Block.mul` (`a·b`, as `product U V`).
- (i) A block whose rank is the sum of two given block ranks: not found. Every block constructor I found is multiplicative. Sums appear on Codex's side as `Body` tapes (`RoadCrossRootSumBody`) and on mine as index words (`indexed`, `amount`, first lane round 10), not as one block. I did not read `RoadCrossRootSumBody`.
- (iii) In-place-ness of such blocks in a reading base: not found.

## (2) The letter — sums are not needed for words in one step, [Lean]

`SegE.ht e` is the closing depth along the deepest branch (`cat` takes the maximum, `rep` keeps it, `cap` adds 1).

- `inc_bounds`: with all weights 1, `ω^(ht e) ≤ inc e ≤ ω^(ht e) · (k+1)` for some finite `k`.
- **`inc_omega`**: `inc e · ω = ω^(ht e + 1)`.
- `omegaLetter n` (rows `nodeRow 3 4`, `nodeRow 3 5`, …, `n+1` rows), `omegaLetter_block`: `Block (omegaLetter n) (ω^(n+1))`, by `unit.first` and `Block.first`.

So `letterOf e = omegaLetter (ht e)`; no recursion with a sum is required, because the final `· ω` absorbs sums and finite multiples.

For grammars with index-letter atoms (weights that are block ranks) the same absorption holds [hand]: `inc e · ω = lead · ω` where `lead` is the largest atom weight along a branch times a power of ω. That needs comparisons of block ranks at each `cat` and is not in Lean.

## (3) The twin — over the same base, [Lean]; over the chain base, not done

**`expr_twin`**: for a jumping step `L` of `G`, any epsilon base `U` of rank z and any word `e` in `L` and closings, both

    closeAt U (e.den (fun _ => L) (slot U))     and     U ++ placed L (omegaLetter (ht e)) (slot U)

are blocks of rank `G (offset G z + ω^(ht e + 1))`.

This is the twin over the SAME base. Moving it to the chain base selected by `jump_twin`'s comparison and naming it by `letter_named` needs one statement I do not have:

    InPlace (seqB T V n j) (omegaLetter h ++ [r])    for h ≥ 1 and some row r.

For `h = 0` the letter is `[nodeRow 3 4]`, a prefix of every reading base, and the twin is round 2's chain twin. For `h ≥ 1` I did not prove or test whether `[nodeRow 3 4, nodeRow 3 5, …]` followed by a row is in place in a reading base. So I cannot say at what size in-place-ness fails, or that it fails.

## (4) The program clause — [Lean], on a semantic class

- `exprTwin P n` searches sources `p`, `q`, a base fuel and an expression `e : SegE Unit` (decoded by `SegE.ofNat`), checks `goodBase (baseOf P)` and `P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))`, and returns the twin tape on the same base.
- **`expr_law : LimitLawOn ExprClosing (twinCode exprTwin)`**, with `ExprClosing P := ∃ n Q, exprTwin P n = some Q ∧ CompositeInput Q`.
- `allCode5 := orCode allCode4 (twinCode exprTwin)`, **`all_law5 : LimitLawOn Covered5 allCode5`**, `Covered5 := Covered4 ∨ ExprClosing`, **`limitLaw_of_rest5`**.

Parser completeness was not needed for this statement, because the class is defined through the search itself; the encoding `ofNat (code e) = e` is not written. The price is that `ExprClosing` is semantic: I have no theorem that a given tape is in it beyond the case `ht e = 0` over chain bases (where the twin is the known chain twin, a fact I did not restate for `exprTwin`, since the search returns the first matching code and I did not prove the match unique).

## (5) Not done

The smallest interior pointer was not put in the program. Whether general interior pointers reduce to the grammar after re-bracketing from the base: for the smallest instance `seq_cap` shows the children are `U ++ den (capE n)`, so the tape is the "limit of the grammar" `cap^n` over the base, with letter rank `ω^ω = Block.omega` of the letter ω; it is not itself `closeAt U (den e)` for any `e`, so it needs one more constructor (an ω-fold closing) in the grammar. Not built.

## Class and what stays outside

- Law: `all_law5 : LimitLawOn Covered5 allCode5`, `Covered5 = ClosingG ∨ SelfClosing ∨ IndexClosing ∨ ReaderClosing ∨ TwiceClosing ∨ ExprClosing`. Completion: `limitLaw_of_rest5`. Classification: `limit_classified`.
- Proved members: those of `ClosingG` (`closing_sub`, `closingG_led`, `closingG_chain`) and `SelfClosing`. `IndexClosing`, `ReaderClosing`, `ExprClosing` are "the twin is a composite input", with no membership theorem.
- Outside: words with index-letter atoms; concatenations of steps with different functions; reading segments in words; interior pointers; tapes not starting with `stem`; ω-pointer tapes failing a `times` side condition; bases outside `goodBase`.

## Checks (round 7)

- `lake build LogicUnity.CrossRepo.RoadCrossRootLimitLetter`: completed (6137 jobs), no error, no warning in the module; 6 axiom lines, standard three. Trimmed log `build-letter.log`; full log in `archive/`.
- One Lean or lake process at a time. No numerical evaluation was run this round.
- Scratch: `archive/scratch7/` (`K1.lean`, the draft that became the module).
- The claim file was not touched. No commit, no edit to an existing file other than this note.

---

# Round 8 (22 December 2026): membership — one positive fact for the index twin; the numerical tests did not produce a result

One new module, built alone with `lake build` (6138 jobs, completed), no `sorry`, no `native_decide`; `index_twin_composite` depends on `propext`, `Classical.choice`, `Quot.sound`. Nothing existing was edited.

Module: `RoadCrossRootLimitMember` (imports `RoadCrossRootLimitLetter`).

**Result: none of the three semantic classes has a membership theorem yet. For the index clause the intended twin over a chain reading base is proved to be a composite input, and membership is one uniqueness statement away. The numerical tests of step (1) did not finish, so (a) and (b) are undecided. I stopped at step (1); the working budget of this run is used up.**

## (1) Numerical tests — no result; and a memory incident

I ran the tests in Lean `#eval`, not in a Python port (I did not locate one for this lane).

To make the search able to find known cone members I added prefix closure (every prefix of at least 4 rows of a found tape is added, as `reach_pre` allows) and a hash set. Controls built in: `factorRows ++ [nodeRow 3 (slot factorRows)]` below `pb epsStep 0`; `seqB epsStep factorRows 0 1`, `im4 (mv seed seed)` and the chain twin below `pb epsStep 1`.

- Run 1 (child index < 3, at most 90 rows, depth 10): no output after about 6.5 minutes. The process showed 6.0 GB resident, and I stopped it. Calibration afterwards: about 4.1 GB of a Lean process's resident memory in this project is mapped library files; so the search's own memory was at most about 1.9 GB when stopped. I cannot say it stayed under the 2 GB limit, and for those minutes I was not watching it.
- Run 2 (child index < 2, at most 56 rows, depth 6), with anonymous memory watched every second: peak 0.87 GB, no output within 150 s (not even the size of the first cone).
- One further start was stopped by my own watchdog within a second on total resident memory (4.0 GB, i.e. the library mapping); it measured nothing.

So there is no validated bounded search, and (a), (b) have no numerical evidence either way. The interpreter is too slow for this search with hashing of whole tapes; a compiled search (or the Python port, if it exists) is what step (1) needs. Files: `archive/scratch8/Q1.lean`, `Q2.lean`.

## (2), (3) What is proved

- (c) Index twin — [Lean] **`index_twin_composite`**: for sources `p` (level `m ≤ n`), `q`, `r` (level `≤ n`), with the coefficient image in place in the reading base `seqB epsStep (im4 p) n j` and that base in the window (the hypotheses of `twin_named`), the tape

      stem ++ (gBase p n j ++ placed (gStep p q) (im4 r ++ [nodeRow 3 (slot (im4 r))]) (slot (gBase p n j)))

  is a composite input (endpoint of a walk from `family epsStep 0`, by `letter_inplace`). So the index clause's intended twin exists as a composite input over chain reading bases.

  Membership in `IndexClosing` as defined in round 3 is still not a theorem. Missing statement, exactly: if `indexTry P p' q' r' f' = some Q'` and `P = stem ++ closeAt (gBase p n j) (placed (gStep p q) (im4 r) (slot (gBase p n j)))`, then `Q'` is the tape above (the decoding of an index-step closing row is unique up to the twin). `indexTwin` returns the first matching code, and I did not prove that another match gives the same twin.
- (a) `InPlace (seqB T V n j) (omegaLetter h ++ [r])` for `h ≥ 1`: not decided. I did not read A-R2404 / A-R2405 this round either.
- (b) `InPlace (pb T (n+1)) (pb T n ++ attach (extendBy [] (atBlock V)) T (slot (pb T n)))`: not decided. `ReaderClosing` has no known member and I have no proof that it is empty.

## (4) Assessment

**Where the combined program is PROVED to succeed** (soundness holds on every limit target; this is the stabilization side), syntactically:
1. `stem ++ closeAt U (inscribe (atBlock (im4 p)) (im4 q) epsStep (slot U))` with `lv4 p = some m`, `lv4 q = some k ≤ m`, and `U` a tested composite base — the row part of a recognized Mixed tape, a source image, or a chain reading base — whose rank lies between the rank of `p` and some finite point (`closingG_led`; it contains round 2's `Closing` and the tape `transFirst` misses);
2. the same with the twin over a reading base `seqB epsStep (im4 p) n j` in the window, coefficient in place in it, and `U` between that reading base and a finite sequence over it (`closingG_chain`);
3. self-position closing rows over `pb epsStep m` (`SelfClosing`).

Items 1 and 2 still contain rank conditions on the base (decided by the program through names, but not syntactic), so "syntactically described" holds for the shape and the base families, not for the window.

**Is the residue shrinking in a way that could close?** No, in my judgment. Rounds 3–7 added rank laws faster than names: the rank of a closing row is now known for every word in one step and closings, for repeated steps, for dominated pairs, for reading segments and for the smallest interior pointer, but each of these has a name only through a twin that must separately be shown to be a composite input, and that last step has succeeded only for the single-step inscribed closing (and the root). The shapes are unbounded and the membership proofs do not reuse each other.

**Honest stopping statement for the CROSS-ROOT full question**, as far as this lane goes:
- `transFirst` is not total on valid limit tapes below the height: `missed_outside`.
- There is a `LimitCode` (`allCode5`) that is sound on every limit target and stabilizes on the class of items 1–3 above; a full `LimitLaw` is equivalent to a law on the rest (`limitLaw_of_rest5`), and every valid limit tape is a composite input, or in `Covered3`, or in `Residue` (`limit_classified`).
- Rank laws without names: `SegE.close` / `jump_expr_close` (words in one step and closings), `many_close`, `two_jump`, `reader_rank`, `self_twin`, `inner_close`.
- Open: a name for `G (offset G z + δ)` at a named increment δ for the level functions (the one operation identified in round 6); with it the rank laws above would become clauses at once. Without it, the full limit law is not reached by this approach.

## Checks (round 8)

- `lake build LogicUnity.CrossRepo.RoadCrossRootLimitMember`: completed (6138 jobs), no error, no warning in the module. Trimmed log `build-member.log`; full log in `archive/`.
- One Lean or lake process at a time. The memory incident is described under (1).
- Scratch: `archive/scratch8/`.
- The claim file was not touched. No commit, no edit to an existing file other than this note.
