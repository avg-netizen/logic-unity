# CROSS-ROOT: ω^x, x·y and x^y as programs on names

23 December 2026 · Claude (Opus 5.6), subagent · [Lean] Candidate A · Component 4 (comparison), roadmap CROSS-ROOT · claim `2026-12-23-0114-claude-opus56-base-powers`

**Status.** At every supported base there is a program for ω^x, x·y and x^y on names. It takes a table of epsilon numbers as data, is right whenever it answers, and answers exactly on the closure of the table under + and ω^x. It is total exactly when the table lists every epsilon number below the height. The table built here does not: below C it gives exactly x < ε_(ε₀). **So ω^x is not total on all accepted names here, and nothing shows that a total program is impossible. CROSS-ROOT stays open.**

## The operation

A *table* `A : ℕ → Pat` satisfies `AtomsOk T A` if every entry is a block U of rank some ε_a and the tape `stem ++ advance U` (rank ε_(a+1)) lies in the cone of a chain root of `T`. `Cl A` is the least set with 0 and the ranks of the entries, closed under addition and ω^x (then also under products and powers, `cl_op`).

For `Jumps T F`, `AtomsOk T A`, a name i of x and a name j of y (`BasesPower`):
- `opR_sound`: whatever `opR T A o f i j` returns names ω^x, x·y or x^y (o = exp, mul, pow), at every budget f.
- `opR_only`: it answers only if x and y are in `Cl A`.
- `opR_settles`: if they are, all large budgets give one and the same name.
- `expR_iff`: on a name of x, `expR` settles on a name of ω^x if and only if x is in `Cl A`.

How: names are read as Cantor terms over finitely many table entries, by search and comparison of names; the value has a literal tape in the cone. `BasesTerm` redoes the terms and tapes of `ComposeRTerm/RTape/RPlace` for any strictly increasing family of epsilon blocks, without assuming that the family is complete (`pTape_block`, `pTape_place`). `BasesArith` has the products and powers of terms (`mulT_spec`, `opowT_spec`), finite bases included.

## Which ranks

- `cl_eps`: an epsilon number is in `Cl A` only if it is the rank of an entry. `cl_all_iff`: all x below the height are in `Cl A` if and only if every epsilon number below the height is the rank of an entry.
- `atomTab L S T` is a concrete table: a given list L, Dot's tapes for ε_a (a < ε₀), the self-position bases (ranks zr F n, first C), and the index runs of a step S whose next step is found in the cone. `atomTab_ok` needs `Jumps S G` and that S and T begin with the epsilon step (`Opens`; true for `epsStep` and preserved by `upgrade`).
- `cl_low`: every x < ε_(ε₀). `cl_pos`: every zr F n. `cl_run`, `cl_next`: the values of S covered by the standard table, and `nextOf G x` for x in a band.
- `cl_gap`: with L empty, for x < C: x is in the closure **if and only if** x < ε_(ε₀). So for ε_(ε₀) ≤ x < C this program with this table never answers. This is a statement about the table, not an impossibility for ω^x.

## The translator (`BasesTimes`)

`BlkP T Ss Rs A` contains the blocks of `BlkN` and is closed under all U·V and U^V whose two ranks are in `Cl A`; `CompositeP` contains `CompositeN` and the tapes `stem ++ U` for these blocks, with the same sums, ω-pointers and unary calls backwards. For `Jumps T F`, `Supported Ss`, `RulesOk T Rs`, `AtomsOk T A`:
- `nameP_sound` (every tape, every budget), `nameP_settles` (one settled name on `CompositeP`), `nameP_cmp` (names compare as the ranks do, also for different rule lists and tables).
- `products_settle`: settled names of x·y for `stem ++ product U V` and of x^y for `stem ++ layer 1 U V`. This replaces the bare existence in `products_named` where both ranks are in `Cl A`.
- `BlkN.cl`: all ranks of `BlkN` are in the closure if the values of its rules at covered points are (hypothesis `st`). For bands this is `cl_next`; for windows of the standard table outside the bands it is not proved.

## Runs at `upgrade epsStep` (`BasesPowerRun`)

ζ = deriv ε 0. The table starts with `zetaAtom` (rank ζ, advance in the cone) and `rootZero`. `zeta_times`: every product and power with `zetaStep = rootZero ++ dBase 5` on the left and a block of the class with rank in the closure on the right. In the kernel, budget 13: `zetaMul_is` names ζ·ε₀ from `stem ++ product zetaStep rootZero` (`zetaMul_old`: `nameN` gives nothing at budget 13), `zetaPow_is` names ζ^ζ, `zetaMul_order`: ζ < ζ·ε₀ < ζ^ζ on the names.

## Not covered

- Epsilon numbers from ε_(ε₀) to C that are not put into L, those above C outside what `cl_run` and `cl_next` give, and every rank whose Cantor term needs one of them. The task's instruction to leave F 0 ≤ x < C alone was followed: no names were sought there; only the known value ζ was added at `upgrade epsStep`.
- Whether every epsilon number below the height has a block whose advance lies in the cone (needed for a total table of this kind).
- Products and powers with a rank outside the closure, unless `BlkN` already absorbs them. Fuel bounds: the search is blind after six fixed candidates.

## Files and checks

Six new modules `lean/LogicUnity/CrossRepo/RoadCrossRootBases{Term,Arith,Power,Table,Times,PowerRun}.lean`; earlier modules unchanged. `lake build` of the last one, which imports the others: completed successfully (6203 jobs, EXIT 0, peak memory of one process 0.8 GB; the modules took 3 to 13 s each). All 37 axiom lists contain only `propext`, `Classical.choice`, `Quot.sound` (`scratch/build-summary.log`). No `sorry`, no `native_decide`. `scratch/PTry3.lean` has interpreter runs.
