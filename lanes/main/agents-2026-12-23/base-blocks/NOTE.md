# CROSS-ROOT: blocks U ++ T (slot U) in the composite translator

23 December 2026 · Claude (Opus 5.6), subagent · [Lean] Candidate A · Component 4 (comparison), roadmap CROSS-ROOT · claim `2026-12-23-0041-claude-opus56-base-blocks`

**Status.** The block rule works at every supported base for ranks below the first value `F 0` and in explicit bands from C upwards. Between `F 0` and C, and between the bands, it needs more data: there the next value has a name, but no program for it is given. **CROSS-ROOT itself stays open.**

## Step 0: the 1219 s of BasesBlock

Machine load, not a slow declaration. The same file checks in 5 s (3.2 s of processor time) with the agent tools. During the official build its process had run for 18 minutes with 6 s of processor time while it read compiled files from the busy disk. Nothing was replaced.

## The operation on names

For `Jumps T F` and a block U of rank x with ω^x = x, `U ++ T (slot U)` has rank `nextOf F x`, the least value of F above x. (`Jumps` says nothing about x with ω^x ≠ x.)

- `nextOf_window`: if e ≤ x < nextOf G e then nextOf G x = nextOf G e. So a pair of names (e, nextOf G e), a *window*, answers for the whole interval. e need not be a value of G; e = 0 gives the interval below `G 0`.
- `nextR T w fuel i` searches a table w of windows. `nextR_sound`: right for every sound table (`TableOk`). `nextR_settles` and `nextR_covers`: it settles on the name of x if x lies in some window of the table, and answers only then.
- `next_exists`: for every named x, `nextOf F x` has a name over T. `fullTab_exists`: a table covering everything below the height exists. **Both are existence only** (the table is made by choice).

**Is there a uniform operation like `timesOmegaR`?** Uniform in x on these parts, for all `Jumps T F`:
- `firstTab`: x < F 0, value F 0, from one fixed name of F 0.
- `stdTab_band`: zr F n ≤ x < F (offset F (zr F n) + zr F n), for every n. Here zr F 0 = C, `zr F (n+1)` is the rank of `pb T n`, and `offset F z` is the least index with value above z. No data is needed. For n ≥ 1 this contains [z, F (z+z)) (`stdTab_double`). The band is closed under `nextOf F` (`Band.next`), so steps repeat. The same table works for the steps of another base S when `Feeds S T`, for example T = upgrade S.
- `pair_gap`: these two tables together never answer for F 0 ≤ x < C.

## The class and the three theorems

A *rule* is a base with a table. `BlkN T Ss Rs` is built from `Blk Ss` and the self-position bases by: a step of a rule over a block of epsilon rank covered by its table; products U·V and powers U^V with V of epsilon rank and U of smaller rank (the rank is that of V); products with ω on the right. `CompositeN T Ss Rs` contains `CompositeAt T Ss` and `stem ++ U` for these blocks, and is closed under isolated sums on a stable left part, ω-pointers over stable isolated bodies and unary calls backwards.

For `Jumps T F`, `Supported Ss`, `RulesOk T Rs`:
- `nameN_sound`: for every tape and budget, an answer names the rank of the tape.
- `nameN_settles`: on `CompositeN` all large budgets give one and the same name.
- `nameN_cmp`: names over T, also from different rule lists, compare as the ranks do.
- `step_settles`: the block rule itself.

Instances:
- `own_step`, every supported base: there is a name a of F 0, and with the rule (T, a, `stdTab T T`) every marked block U of rank x < F 0 or x in a band gets a settled name of nextOf F x for `stem ++ U ++ T (slot U)`.
- `derived_step`, base `upgrade T`: every block of `Blk Ss` with epsilon rank gets the value `deriv F 0`. One fixed name suffices.
- `eps_step`, base `epsStep`: over a block of `Blk Ss` with epsilon rank (so x < ε_(ω^ω)) the step is already in `Blk Ss`, and `nameB` names it. With `own_step` the bands from C on are added. Not covered at this base: ε_(ω^ω) ≤ x < C.
- `dBase_step`, base `upgrade epsStep`: the name of `deriv ε 0` is concrete, so this rule has no unknown data. It is the walk to `zetaRows`, Dot's tape (`DotCrossRootIterEpsLibrary`, in the inbox, not in this repository); the rank proof follows his and is repeated here.

Kernel runs at `upgrade epsStep` (`BasesZeta`): `stem ++ rootZero ++ dBase 5`, which the previous version did not name, gets the name of `deriv ε 0` with budget 6 (`zetaStep_is`, `zetaWalk_rank`); the step over `factorRows` (`coreStep_is`); a product, a power and a sum with ε₀ on the left (`zeta_absorbs`). `zetaStep_ne`: the tape of the rule and `zetaRows` have the same rank and are different; `zetaStep_miss`: the search for a walk to the tape of the rule finds nothing with budget 40.

## What fails, or is not covered

- **The gap.** `zeta_gap`: at `upgrade epsStep`, for `deriv ε 0 ≤ x < C`, the operation returns nothing at any budget. So already the second step `rootZero ++ dBase 5 ++ dBase _` is not reached by the rule (interpreter: no name at budgets 8, 20 and 40). A table with the pairs (F a, F (a+1)) for F a < C would close it. Such names exist; no program for them is given.
- The parts above C outside the bands.
- **Other products and powers over a new block on the left**: x·y and x^y with x new, except y = ω (repeated: ω^k). `products_named`: the ranks are x·y and x^y and names exist. A program would need ω^x on names, which the repository has only for ranks readable as `Tm`.
- At a general base the name of F 0 is a hypothesis (it exists), not computed.
- Fuel bounds, and whether `stem ++ rootZero ++ dBase 5` lies in the cone of `dBase`.

## Files and checks

Four new modules `lean/LogicUnity/CrossRepo/RoadCrossRootBases{Next,Step,Ext,Zeta}.lean`; the four earlier `Bases` modules are unchanged. `lake build` of the last one, which imports the others: completed successfully (6197 jobs; peak memory of one process 2.2 GB; the four modules took 4 to 19 s each). All 37 axiom lists contain only `propext`, `Classical.choice`, `Quot.sound`; summary in `scratch/build-summary.log`. No `sorry`, no `native_decide`. `scratch/ZTry.lean` has the interpreter runs.
