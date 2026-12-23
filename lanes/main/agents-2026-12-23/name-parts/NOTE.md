# CROSS-ROOT: additive parts, natural sum and division on canonical names

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-name-parts`. Modules `RoadCrossRootOps{Part,Nsum,Quot,PartTape}`. [Lean] unless marked. All programs are defined on every canonical name (`CNam`, the ordinals below `height εF`), by search for the first budget with an answer. No block for an epsilon number, no ω^x for a general x and no logarithm program is used; `Ordinal.log` occurs only in proofs.

## Parts (`OpsPart`)
- `leadP a`: the largest indecomposable name `≤ a`, from the first digit block of the name (`digitsOf`, then `endpointE`). `ord_headP`; 0 for 0.
- `Indec a`: decided. **`indec_iff`**: `a ≠ 0` and `b + a = a` for all `b < a`. `indec_pow`: exactly the powers of ω.
- **`parts a`**: the list of parts, the largest first. **`parts_unique`**: `l = parts a` exactly if `l` is a non-increasing list of indecomposable names with sum `a`. `parts_length`: one part exactly for indecomposable names.
- `multP a p`: the multiplicity of `p`. **`lt_cnt`**: `a < b` exactly if at the largest part with different multiplicities `b` has more. `cnt_ext`.

## Natural sum (`OpsNsum`)
- `nsum a b`: the merged lists of parts. `parts_nsum`; **`cnt_nsum`**: multiplicities add.
- Laws as equalities of names, no hypotheses: `nsum_comm`, `nsum_assoc`, `nsum_zero`, `nsum_cancel`, `nsum_lt_left`, `nsum_lt_right`, `nsum_mono`; `add_le_nsum`: `a + b ≤ nsum a b`.
- **`nsum_le_iff`**: `nsum a b ≤ c` exactly if `nsum a' b < c` for all `a' < a` and `nsum a b' < c` for all `b' < b`.
- This mathlib has no `Ordinal.nadd` (the file `NaturalOps` is gone). `hsum` is that recursion on ordinals, defined here; **`ord_nsum`**: `(nsum a b).ord = hsum a.ord b.ord`. `hsum_lt`: the ordinals below the height are closed under it. The laws of `hsum` on all ordinals are not stated.

## Division (`OpsQuot`)
- `omW`: the name of ω^ω, from the tape of a term in `OrdZ`. `powW k`: ω^k by k steps of ·ω. **`indec_small`**: the indecomposable names below `omW` are exactly the `powW k`.
- The idea of the target is right: ω·ω^e = ω^(1+e), so a part below ω^ω moves one step and all others stay (`ord_upW`). **`ord_wmul`** (ω·x) and **`ord_lmulN`** (n·x), part by part.
- `divW`, `divN n`: quotients from the tests `a < ω·c`, `a < n·c`; `modW`, `modN n`: remainders as numbers. `ord_divW`, `ord_divN`: ordinal division.
- **`divW_unique`**: `a = ω·q + r` with a number `r` exactly for `q = divW a`, `r = modW a`. **`divN_unique`**: for `n ≠ 0`, `a = n·q + r` and `r < n` exactly for `divN n a`, `modN n a`. `divN 0 a = 0`.
- **`divN_finite`** (`n ≠ 0`): with `a = ω·q + r` the quotient by `n` is `ω·q + r / n`, the remainder `r % n`.

## Tapes of `OrdK` (`OpsPartTape`)
For tapes with a proof of `OrdK P` (not used in the run); all resulting tapes are canonical tapes of `OrdK`.
- `indecK_spec`, `indecK_pow`. **`partsK_spec`, `partsK_unique`**: the only list of canonical tapes whose ranks are powers of ω, do not increase and have sum x.
- `nsumK_spec` (rank `hsum x y`), `nsumK_comm`, `nsumK_assoc`, `nsumK_cancel`.
- `divWK_spec`, `divWK_unique`; `divNK_spec`, `divNK_unique` (`n ≠ 0`).

## Not covered
- The exponent of a part as a name (logarithm), ω^x, products, natural product, division by other ordinals. Tapes outside `OrdK`. No bound on running time.

## Checks
`build.sh`: 6311 jobs, EXIT 0 (`scratch/build-summary.log`; one warning about an unused variable name in `OpsPart`). Audit `scratch/OpsAudit6.lean` with `RoadCrossRootMain`: 151 declarations, all with at most propext, Classical.choice, Quot.sound. [computation] `scratch/g1.lean`: the parts of ω+3 are ω, 1, 1, 1 (the file took 125 s).
