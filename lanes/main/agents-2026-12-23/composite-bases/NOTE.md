# CROSS-ROOT: the composite translator at every supported base

23 December 2026 · Claude (Opus 5.6), subagent · [Lean] Candidate A · Component 4 (comparison), roadmap CROSS-ROOT · claim `2026-12-22-2355-claude-opus56-composite-bases`

**Status.** The claimed target is settled: `Compose.nameC` (rank names for composite tapes, epsilon base only) has a version at every supported base, sound, halting and comparing. **CROSS-ROOT itself stays open.**

## What the statement says

A *supported base* is a pair T : ℕ → Pat, F with `Jumps T F`: T is a segment, F is normal with ω^(F a) = F a, and adding `T (slot U)` to a block U of epsilon rank z gives rank the least value of F above z. The epsilon base is `epsilon_jump`. Derivatives, ω-rows, embedded words, position rows and `largeRows` keep the property (existing modules).

The class `CompositeInput` depends on the epsilon base in two places: `Covered epsStep` (tapes Mixed over the base, ends of walks on its chain, and their closure) and the path leaves of `Assembled`. The version here has two parameters:
- `CompositeAt T Ss`: `Covered T`, valid pure tapes, blocks `Blk Ss`; closed under isolated sums on a stable left part, ω-pointers over stable isolated bodies, and unary calls backwards.
- `Blk Ss U x`: products, powers, diagonals, next epsilon and index steps, from pure blocks and from blocks of rank below ε_(ω^ω) that are reachable on the chain of some S in the list `Ss`. The index step adds rows of `epsStep` at every base; that is a statement about the literal tape and does not mention T.
- `compositeAt_eps`: `CompositeAt epsStep [epsStep] P ↔ CompositeInput P`. `CompositeAt.mono`: a longer list gives a larger class.

The names are `denotesE T`: walks from the roots `family T n`. `Supported Ss` means that each S in `Ss` has some G with `Jumps S G`.

## Theorems [Lean], for all `Jumps T F` and `Supported Ss`

`RoadCrossRootBasesBlock`, `…BasesName`:
- `nameB_sound`: for every tape, if `nameB T Ss fuel P = some i` then P is valid and i names its rank over T.
- **`nameB_settles`: for `CompositeAt T Ss P` all large budgets return one and the same name of the rank of P.** `nameB_halts` is the weaker form that corresponds to `nameC_halts`.
- `nameB_cmp`: two names over T, also from different lists `Ss`, compare as the ranks do.
- `CompositeAt.ranked`: the rank exists and is below `height F`.

`RoadCrossRootBasesShift`, moving between bases:
- `denotes_lifted`: the names over `lifted T j` (`largeRows` applied j times) are exactly the names over T with root at least j, shifted.
- `nameLifted_settles`, `nameLowered_settles`: so composite inputs over T get names over `lifted T j`, and composite inputs over `lifted T j` get names over T. `composite_lifted`: all of `CompositeInput`, at every `lifted epsStep j`.
- `eps_height`: `height ε ≤ height F` at every supported base. `height_stage`, `height_deriv`: going up the chain or taking a derivative does not change the height.
- `composite_named`: the rank of every `CompositeInput` has a name at every supported base. **Existence only.**
- `deriv_beyond`: at a derived base every value of the enumeration is above ε_(ω^ω).

`RoadCrossRootBasesRun`, by the kernel from raw rows at the first derived base (`upgrade epsStep`, enumeration `deriv ε`): the name of the 18-row first root of its chain, with its exact rank `ceilingAt (deriv ε)`, and of that root plus ε₀ (22 rows); C < root < root + ε₀ on names.

## Which ingredients used the epsilon base

None essentially. `addR`, `timesOmegaR`, `backR`, `digitsOf`, `endpointE`, `transMixedQ` and the term names (`termName_sound`, `termName_halts`) were already proved for every `Jumps T F`. The bound ε_(ω^ω) of the block rule comes from a construction in the common prefix `stem ++ factorRows` of all chains, so it is the same at every base. The epsilon base entered only through the class and through instantiation. `builds_ex`, which follows the search machine `blocks`, is replaced by an induction over `Blk`.

[computation, interpreter] The 18-row root over the derived base is named at that base with budget 6. The translator at the epsilon base, with leaf list `[epsStep, epsStep]`, returns nothing on it at budgets 6, 24 and 40. This is no proof that the tape is outside `CompositeInput`.

## Not covered

- **A program from names over S to names over T for unrelated supported bases.** So for T outside the bases `lifted epsStep j`, a tape in `Covered epsStep` that is not in the class over T has a name (`composite_named`), but none is computed. By `nameOfCut_settles` it would suffice to decide rank P < c for names c over T.
- Blocks `U ++ T (slot U)` of rank above ε_(ω^ω). At a derived base these are all one-step blocks over the base (`deriv_beyond`). [computation] The 10-row tape `stem ++ rootZero ++ T (slot rootZero)` (rank `deriv ε 0` [hand]) is not named at the derived base at budgets up to 40. The same limit exists at the epsilon base.
- `nameR`, that is the limit clause `allWS`, at other bases. Fuel bounds.

## Files and checks

Four modules `lean/LogicUnity/CrossRepo/RoadCrossRootBases{Block,Name,Shift,Run}.lean`. `lake build` of the four: completed successfully (6175 jobs, no error or warning in the four modules; peak memory of one process 2.9 GB). All 29 axiom lists contain only `propext`, `Classical.choice`, `Quot.sound`; summary in `scratch/build-summary.log`. No `sorry`, no `native_decide`. `scratch/BasesTry.lean` and `BasesTry.log` have all interpreter runs quoted above. No existing module was changed.
