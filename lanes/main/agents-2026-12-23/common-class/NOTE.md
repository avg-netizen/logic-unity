# CROSS-ROOT: one class containing `OrdP` and `OrdK`

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-common-class`. Modules `RoadCrossRootOps{Cone,Unique,Names,Meet,New}`. [Lean] unless marked. "Height" is `height εF`, εF x = ε_x.

## The class (`OpsCone`)
- Blocks `BlkC`: described trees, assembled blocks, gap blocks (`gapT`), and linked `U` with `stem ++ U` in a chain cone (`ConeB`); closed under product, power (base not empty) and self-power. `BlkC.block`: each is a block with a rank below the height. **`blkQ_iff`**: decided on every tape.
- **`OrdC`** = `JointInput WideC`: all leaves of `OrdK` and all tapes over blocks of `BlkC`, closed under isolated sums, ω-pointers and unary calls backwards. **`OrdP.toC`, `OrdK.toC`**. **`decOrdC`**: decided for `Valid P`, `Ranked P`. `OrdC.low`: every tape has a rank below the height.

## Ranks
- **`ordK_ranks`, `ordC_ranks`**: the ranks of `OrdK`, and those of `OrdC`, are exactly the ordinals below the height. So `OrdC` has no rank that `OrdK` lacks (`ordC_ordK`), and every rank of `OrdP` is a rank of `OrdK` (`rankP_ordK`). It has ranks that `OrdP` lacks: `ε_(zr 1 + s)`, `s < zr 1` (`index_outP`), as that of `epsT`. `ordC_closed`: closed under +, · and power. These are existence statements.
- **`newT_spec`** (`OpsNew`): as a set of tapes `OrdC` is larger than the union. `newT` (16 rows, block of ω times the cone block `pb epsStep 0`) is in neither class; its rank `zr εF 1` is also the rank of `selfT 0` in `OrdK`.

## The common notation: names (`OpsUnique`)
- Terms get names, not conversely: every term with attained letters has exactly one canonical name (`term_name`, existence), while some names have no term (`index_outP`). `cmpE_spec` (older) compares any two names.
- **`canN`** computes the canonical name from any name; **`canN_iff`**: equal exactly for equal ordinals. **`canon_all`**: every ordinal below the height has exactly one canonical name.
- **`canonK`**: canonical tapes on all of `OrdK`: `canonK_in`, `canonK_rank`, `canonK_iff`, `canonK_idem`. The program takes a proof of `OrdK P`. This is another choice than `canonF`, `canonZ`, `canonP`: at the rank C `canonK` has 8 rows, `canonZ` 13
  [computation, `../audit-6/scratch/Canon6.lean`].

## From tapes to names (`OpsNames`, `OpsMeet`)
Relative to a table `A` of blocks of epsilon rank (`AtomsOk epsStep A`); `Cl A` is the closure of 0 and the ranks of the table under + and ω^x.
- `nameCl A f P`. **`nameCl_sound`**: right on every tape. **`nameCl_halts`**: all large budgets answer on `NamedC A`: like `OrdC`, with products and powers only where both ranks are in `Cl A`. It contains `OrdK` for every table (`OrdK.named`).
- **`rule_iff`**: given names of both ordinals, the product/power rule answers exactly if both are in `Cl A`. `cl_term`, `term_rule`: this holds for terms whose letters are in `Cl A`.
- Standard table `tabS`: all ordinals below ε_(ε₀) and the seed C (`cl_seed`); `seeds_named`: all products and powers of assembled blocks and seeds, so `mixP`. **`gap_silent`**: the rule is silent if one of the ranks lies in [ε_(ε₀), C).
- `canonC` (`canonC_spec`, `canonC_iff`): canonical tapes for every tape with a name.
- **`cmpC`**: comparison by names, by terms, or by a third tape with both. `cmpC_spec`: every answer is right. **`cmpC_iff`**: it answers exactly if both tapes have names, both have terms, or (one a term, the other a name) some tape with both has a rank between theirs, ends included. `cmpC_halts`: so on `OrdP`, on `NamedC A`, and between them if a rank of `OrdZ` lies between.

## Not covered
- A program from every tape of `OrdC` to a name. The rule fails exactly at products and powers with a rank outside `Cl A`. A total table would need a block for every epsilon number below the height (`cl_all_iff`); that is a blocked target and was not worked on.
- `gap_silent` is about the rule. That such a tape has no name by another leaf reading is not claimed.
- No comparison of a tape from `OrdP` with a named tape when no tape with both lies between; comparison is not proved total on `OrdC`.
- `RestK`. Uniqueness of rows for a rank inside `OrdC` other than through canonical tapes. No bounds on running time.

## Checks
`build.sh`: 6308 jobs, EXIT 0 (`scratch/build-summary.log`). Audit `scratch/OpsAudit4.lean` with `RoadCrossRootMain`: 149 declarations, 145 with at most propext, Classical.choice, Quot.sound, 4 with none. The first run of `newT_outK` by kernel evaluation passed 27 GB and was stopped; the leaf tests at that rank are now proved (`leaf_level`), not computed.
