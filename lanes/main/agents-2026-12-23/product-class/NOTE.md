# CROSS-ROOT: the joint class closed under products and powers, `OrdP`

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-product-class`. Modules `RoadCrossRootOps{Block,Class,Closed,Place}` (sources in
`scratch/`), after `../class-ops/NOTE.md`. Everything is [Lean] unless marked. **CROSS-ROOT itself stays open.**
Notation: `Te Ix` terms over well-formed descriptions, `Nz` normal, `vl` value, `tapeZ` the writer, all from `class-ops`.

## 1. Blocks and their reader (`OpsBlock`)
`BlkM U`: the closure of `TreeBase` and of the assembled blocks under `product U V`, `layer 1 U V` (`U` not empty) and `ready U` (`U` not empty;
rank x^x, added because `expo` has it too). Not added: `advance` (next epsilon number) and new index steps outside the assembled blocks.
- `expP k U`, `expQ U` = `expP (rows+1) U`: the exponent, found by trying `expo`, `descT`, the self-power and all cuts.
- **`expP_reads`**: if `expP k U = some A`, then `Nz A` and `U` is a block of rank ω^(vl A). No hypothesis on `U`.
- **`expQ_iff : (expQ U).isSome = true ↔ BlkM U`**, for every `U`; `decBlkM`: so `BlkM` is decidable, no hypothesis on ranks.

## 2. The class (`OpsClass`)
`OrdP`: tapes over `BlkM` blocks and clear tapes, closed under isolated sums, ω-pointers and unary calls backwards. `OrdZ.toP : OrdZ P → OrdP P`.
- **`ordP_ends (v : Valid P) (r : Ranked P)`**: the search `askB leafPB` ends at some depth, and its answer is yes iff `OrdP P`. `decOrdP v r`.
- `valP k P`: the term of the rank; `valP_sound` on every tape; `OrdP.found`: on the class every large depth gives it. `termP P p`, `p : OrdP P`.
- **`ordP_ranks : RankP x ↔ ∃ t, Nz t ∧ AllAtt t ∧ vl t = x`**: `RankP x`: `x` is a rank of a tape of `OrdP`; `AllAtt t`: every description in
  `t`, also inside exponents, is attained (`Att`). `otP_ranks (h : t.Nf) : RankP t.val ↔ AttO t` for `Ot`. `allB` decides `AllAtt`.
  `tapeZ_iffP (n : Nz t) : OrdP (tapeZ t) ↔ AllAtt t`.
- `RankP.add`, `.mul`, `.pow`; **`rankP_least`**: every set with 0, ω and the attained epsilon numbers that is closed under sum and power contains the ranks. That the ranks are
  such a set, so the least one: `rankP_is_least` in `RoadCrossRootOpsFacts` (added after the fifth audit).

## 3. Comparison, canonical tape, arithmetic (`OpsClosed`), for `p : OrdP P`, `q : OrdP Q` with ranks `x`, `y`
- `cmpP_spec`: `cmpP P Q p q` is the order of `x` and `y`.
- `canonP`: `canonP_in`, `canonP_rank`, **`canonP_iff`** (`x = y ↔ canonP P p = canonP Q q`), `canonP_idem`; `canonP_old`: on `OrdZ` it equals `canonZ`.
  `readR P v r` for a valid ranked tape: the canonical tape, or no; `readR_iff`, `readR_eq`.
- **`sumP_spec`, `mulP_spec`, `powrP_spec`**: the results lie in `OrdP` and have the ranks `x+y`, `x*y`, `x^y`, without a condition. `opsP_canon`.

## 4. The other classes (`OpsPlace`)
- **`ordP_ordK`**: neither of `OrdP`, `OrdK` contains the other. `mixP = stem ++ product atomRows factorRows` (9 rows) is in `OrdP`, not in `OrdK`
  (kernel run of the search of `OrdK`); `epsT` is in `OrdK`, not in `OrdP` (its rank is an epsilon number that is no described rank; also `selfT_outP`).
  **These are statements about tapes.** For ranks only one half follows: the rank of `epsT` is a rank of `OrdK` and not of `OrdP`. `mixP` has the rank of
  the block `factorRows`, C = `coreBound` (`mixP_rank` in `RoadCrossRootOpsFacts`; first seen in `scratch/R8.lean`), which `OrdZ` and `OrdK` have too. Whether `OrdP` has a rank that `OrdK` has
  not was open here; it has none (`ordK_ranks` in `RoadCrossRootOpsCone`).
- `joint_not_ordP`: `JointInput WideZ` is not contained in `OrdP` (`epsT`). **Not known**: whether it contains `OrdP`, or `mixP`. `mixP` ends in a
  limit row, so this asks for the clauses `RestK`, which were left alone (blocked target 14).
- `rankP_height`: all ranks of `OrdP` are below the height. `ordZ_lt_ordP`: `OrdP` has a rank that `OrdZ` has not.
[computation] Several products in place, e.g. `product factorRows factorRows`, are in `OrdK` through the chain cones (`scratch/R1.lean`).

## Not covered
- [computation] `leafP`, whole Lean run with imports: `mixP` 9 rows 3 s, `layer 1 factorRows atomRows` 9 rows 2 s, `product factorRows factorRows`
  13 rows 16 s, `layer 1 factorRows factorRows` 13 rows 15 s. One run with `valP` at depth 2 on five tapes (`R3.lean`) was stopped at 200 s, no result.
- No bound for the depth of the search and no running time; `expP` tries all cuts and reads parts again (times above).
- Tapes without a rank. Epsilon numbers that are no attained described ranks. A class containing both `OrdP` and `OrdK` (since then `OrdC`, `RoadCrossRootOpsCone`).

## Checks
`build.sh` of `RoadCrossRootOpsPlace` (imports the other three): 6300 jobs, EXIT 0. Audit (`scratch/OpsAudit2.lean`, together with `RoadCrossRootMain`):
124 theorems and definitions, 123 with propext, Classical.choice, Quot.sound, 1 with none. No `sorry`, no `native_decide`, no name clash with `RoadCrossRoot*`.
