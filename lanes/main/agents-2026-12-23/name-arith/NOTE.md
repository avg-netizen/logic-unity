# CROSS-ROOT: arithmetic on canonical names and canonical tapes

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-name-arith`. Modules `RoadCrossRootOps{Nam,Law,NamTape}`. [Lean] unless marked. "Height" is `height εF`, εF x = ε_x. No table and no block for an epsilon number is used.

## Names (`OpsNam`)
- `CNam`: the canonical names, a type with decidable equality. `CNam.ord a` is the ordinal of a name (for proofs, not computed). `ord_inj`, `ord_lt`, `ord_onto`; **`ordIso`**: `CNam` is order isomorphic to the ordinals below the height. The order is decided by `ltE`; `cmp_names`: `cmpE` is its comparison.
- Programs defined on every canonical name, by search for the first budget with an answer:
  - `0`, `1`, `a + b` (`addR`), `n • a`, `mulW a` (`timesOmegaR`): **`ord_add`, `ord_nsmul`** (x·n), **`ord_mulW`** (x·ω).
  - `a - b`: ordinal left subtraction, found from the test `a < b + c` with `nameOfCut`. **`ord_sub`** holds for all pairs; the value is 0 if `a ≤ b`.
  - `kindC a`: zero, successor or limit, from the last digit of `digitsOf`. **`kindC_spec`**: exact. `predC a`: **`ord_predC`** if `a.ord = x+1`; zero and limits are left unchanged (`predC_of`).
- `ofCut`: the name of any ordinal below the height given by a decided test which names lie above it.

## Laws, as equalities of names (`OpsLaw`)
- `CNam` is an `AddMonoid`. `add_left_cancel'`, `add_lt_iff`, `add_mono`; **`cmp_add_left`**: `cmpE (a+b) (a+c) = cmpE b c`. `nsmul_lt` needs `0 < a`.
- **`sub_unique`**: for `b ≤ a`, `b + c = a` exactly for `c = a - b`. `add_sub_of_le`, `add_sub_left`, `sub_le_iff`, `sub_sub'`, `add_sub_add`, `sub_zero_iff`.
- **`succ_iff`, `limit_iff`, `zero_iff`**: the kinds in terms of the names alone. `pred_succ`, `succ_pred`, `kind_add` (right summand not zero), `limit_part` (existence).
- **`lt_mulW`**: `mulW a` is the supremum of the `n • a`. `add_mulW` (x + x·ω = x·ω), `mulW_nsmul` (n > 0), `mulW_add` ((x+y)·ω = max(x,y)·ω), `mulW_mono`, `kind_mulW` (a ≠ 0).

## Tapes (`OpsNamTape`)
- "Canonical" means `canonK`, not `canonZ`. `tapeC a`, `ofTape P p`: inverse to each other on canonical tapes. **`tapeC_canon`**: the canonical tapes are exactly the tapes of canonical names.
- For tapes with a proof `p : OrdK P` (not used in the run): `sumK`, `timesK`, `omegaK`, `subK`, `predK`, `kindK`. The `_spec` theorems give a result in `OrdK` with the exact rank (`predK_spec` for rank x+1); the `_canon` theorems: the result is its own canonical tape.
- Laws as equalities of tapes: `sumK_congr`, `sumK_assoc`, `sumK_cancel`, `sumK_subK` (for y ≤ x), `subK_sumK`, `predK_sumK`.
- `canonK_inflate`, `canonK_pointer`: literal isolated sums and ω-pointers in `OrdK` have the canonical tapes of these operations, if the parts are in `OrdK` too and the left summand,
  or the body with the base, is stable.

## Not covered
- Products and powers in general, ω^x, right cancellation (false for ordinals), natural sum. Tapes of `OrdC` or `OrdP` outside `OrdK`; for those with a name `canonC` gives a tape of `OrdK` to start from.
- Membership in `OrdK` is assumed as a proof; on valid ranked tapes it is decided by the older `decOrdK`.
- No bound on running time. [computation] `scratch/e1.lean`: twelve programs on small names (ordinals below ω³) all answered, 64 s together; checked by eye only: 1 + ω = ω and the kinds of 2 and ω. On `selfT 0` (15 rows, rank `zr εF 1`) the kind and the canonical tape take seconds; the sum `1 + selfT 0` had no answer after 170 s (`e2.lean`), so the programs are total but slow there.
