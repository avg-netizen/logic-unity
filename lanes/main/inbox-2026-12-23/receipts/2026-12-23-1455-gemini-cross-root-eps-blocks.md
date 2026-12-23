# CROSS-ROOT: a block for every epsilon number from C to the height of a base

- **Target**: Item #13 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`RoadCrossRoot.Open.BlocksAbove` in `RoadCrossRootMainOpen.lean`, plus the cone-advance / `AtomsOk` question from `claims/2026-12-23-0134-claude-opus56-eps-blocks.md` and `RoadCrossRootBasesTable.lean`).
- **Date**: 2026-12-23 14:55–15:21 CST
- **Deliverable Lean file**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootEpsBlocks.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks`), compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2` (0 errors, 0 warnings, no `sorry`, no `native_decide`).
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1455-gemini-cross-root-eps-blocks.md`

---

## Summary of Results (with Grades)

1. **`RoadCrossRoot.Open.BlocksAbove` is unconditionally proved.** (**Lean-checked**: `blocksAbove`)
   In fact, for **every** supported base `g : Jumps T F` and **every** ordinal `e < height F` satisfying `1 < e` and `∀ c < e, c * ω < e` (in particular every epsilon number `e = ε_ a < height F`, both below and above `C = coreBound`), there exist `n : ℕ` and a block `U : Pat` of rank `e` that descends in place from `ceilingRows T n` (`InPlace (ceilingRows T n) U`), so `Reaches (family T n) (stem ++ U)`. (**Lean-checked**: `block_inplace_of_le`, `block_in_cone_of_mul_omega_closed`, `eps_block_in_cone`.)

2. **Cone-advance (`Product.advance U` in the cone of `T`) holds for every epsilon number `e` with `C ≤ e < height F` at `epsStep`, `dBase = upgrade epsStep`, and every base built from them by `upgrade`, `largeRows`, `lifted`, `attach (atBlock V)`, and `inscribe (atBlock V) W`.** (**Lean-checked**: `coversBase_eps`, `coversBase_upgrade`, `covPos_zero`, `covPos_coeff`, `covPos_succ`, `covPos_atBlock`, `coversBase_large`, `coversBase_lifted`, `eps_advance_in_cone`, `eps_advance_in_cone_eps`, `eps_advance_in_cone_dBase`.)
   For every such base `T` (satisfying `CoversBase T F`) and every epsilon number `e` with `coreBound ≤ e < height F`, there exist `n : ℕ` and a block `U : Pat` with:
   - `Block U e`,
   - `InPlace (ceilingRows T n) (Product.advance U)`, and
   - `Reaches (family T n) (stem ++ Product.advance U)`.

3. **Consequence for `AtomsOk` and `expR` (`cl_all_iff`).** (**Lean-checked**: `atomsOk_above_core`)
   For every supported base `g : Jumps T F` satisfying `CoversBase T F` (including `epsStep` and `dBase`), there exists a table `A : ℕ → Pat` satisfying `AtomsOk T A` whose entries realize every epsilon number below `ε_(ε₀)` and every epsilon number in `[C, height F)`.

---

## Plain-Spoken Qualifications (Where Results Are Weaker Than They Look)

- **Hypothesis `CoversBase T F` in Part 2 vs. arbitrary `Jumps T F`**:
  Part 1 (`eps_block_in_cone`) holds for an *arbitrary* `g : Jumps T F`. Part 2 (`eps_advance_in_cone`) requires the compositional property `CoversBase T F` (that over any nonempty epsilon block `U` of rank `z`, every epsilon number `e ∈ [z, nextOf F z)` has a block `X` of rank `e` with `InPlace (U ++ T (slot U)) (Product.advance X)`). An opaque `Jumps T F` only specifies the rank `nextOf F z` of `U ++ T (slot U)` and does not constrain the internal structure of `T` on `(z, nextOf F z)`, so `CoversBase T F` is not derivable from `Jumps T F` alone. However, `CoversBase` holds unconditionally for `epsStep` (`coversBase_eps`) and is preserved by every base-forming constructor in the CROSS-ROOT tower (`upgrade`, `largeRows`, `lifted`, `attach (atBlock V)`, `inscribe (atBlock V) W`), so it holds for `epsStep`, `dBase`, and all their iterated derivatives/stages.
- **Nonconstructivity of `atomsOk_above_core`**:
  The table `A : ℕ → Pat` in `atomsOk_above_core` is built via `Classical.choice` over `Encodable.decode (α := Pat)` (testing the proposition `∃ a n, Block U (ε_ a) ∧ Reaches (family T n) (stem ++ Product.advance U)`). It is **not** a computable program for `expR`. Making the table computable would require enumerating the syntactic grammar of blocks produced by `coversBase_lifted` (or deciding epsilon-rank among cone-reached blocks with cone-reached advances).
- **The remaining gap `[ε_(ε₀), C)`**:
  Consistent with the scope of item #13 ("Ranks below C are not part of this claim"), `eps_advance_in_cone` starts at `coreBound = C`, leaving `[ε_(ε₀), C)` open for `Product.advance` in the cone (though Part 1 `eps_block_in_cone` already gives plain blocks `Block U e` with `InPlace (ceilingRows T n) U` for all `e < height F`, including `[ε_(ε₀), C)`). By `cl_all_iff`, full totality of `expR` on all `< height F` still depends on `[ε_(ε₀), C)` (as well as computability of `A`).

---

## Proof Overview

### Part 1: In-place descent to any `· ω`-closed ordinal (`block_inplace_of_le`)
Given `Block U b` and `1 < e ≤ b` with `∀ c < e, c * ω < e`, we induct on `Acc (StepR rawStep) (stem ++ U)`:
- If `e = b`, return `U` (`InPlace.refl`).
- If `e < b`, then `U ≠ []` (since `Block [] 1`), so `U = D ++ [t]`. By `Form.view`:
  1. `Upper t`: `upper_calls` + `rank_m` gives `M (stem ++ U) = some (stem ++ W)` with `Block W b` and `InPlace.upper`, strictly descending in `Acc`.
  2. `t = nodeRow 3 (slot D)`: `hU.prefix` gives `Block D c` with `b = c * ω` (`Block.first`). Since `e < c * ω` and `∀ c < e, c * ω < e`, we have `e ≤ c`, and `Reaches (stem ++ U) (stem ++ D)` is non-reflexive (different lengths), so `Acc` drops strictly (`InPlace.pre`).
  3. `t = nodeRow p (slot D)` with `4 ≤ p`: `node_tags` + `rank_lim` + `later_calls` gives `b = ⨆ m, f m`; choose `m` with `e < f m`, descend to child `W` of rank `f m` (`InPlace.node`).

For any `g : Jumps T F` and `e < height F = ⨆ n, ceilingAt (stage F n)`, pick `n` with `e < ceilingAt (stage F n)` and apply `block_inplace_of_le` to `ceiling_block (support g n)`.

### Part 2: Compositional `CoversBase` propagation (`eps_advance_in_cone`)
Define `CoversBase T F` to mean: for every nonempty epsilon block `U` of rank `z` and every epsilon number `e ∈ [z, nextOf F z)`, there is `X` with `Block X e ∧ InPlace (U ++ T (slot U)) (Product.advance X)`.
1. **Base (`coversBase_eps`)**: For `T = epsStep`, `nextOf εF (ε_ a) = ε_(a + 1)`, so `e = ε_ a = z`, and `U ++ epsStep (slot U) = Product.advance U` (`InPlace.refl`).
2. **Derivative (`coversBase_upgrade`)**: `U ++ upgrade T (slot U) = closeAt U (feed T (slot U))`. Its children `sequence U (feed T (slot U)) (2^(m+1))` climb to `nextOf (deriv F) z`. Bracket `e` between consecutive copies `Uk` and `Uk ++ feed T (slot Uk)` (`seq_bracket`), apply `fed_inplace` to reach `Uk ++ placed T Uk (slot Uk)`, then `floor_exists` + `digits_exist` + `Fits.spare` to reach `W ++ T (slot W)` with `rank W ≤ e < nextOf F (rank W)`, and apply `CoversBase T F`.
3. **Coefficients & Positions (`covPos_zero`, `covPos_coeff`, `covPos_succ`, `covPos_extend_acc`, `covPos_atBlock`)**: Define `CovPos A π := ∀ T F, Jumps T F → CoversBase T F → CoversBase (attach A T) (firstLevel F π)`.
   - `CovPos pairAt 0` follows from `attach pairAt T = upgrade T` and `coversBase_upgrade`.
   - `covPos_coeff` proves by `Acc (StepR rawStep)` on `V` that `CovPos A π` implies `CoversBase (inscribe A V T) (level π F b)` (mirroring `Position.coefficient` in `BOPathPositionCoefficient.lean`, using `InPlace.layered` on `Upper` and `nodeRow p (p ≥ 4)` and `close_find` + `covCoeff_iter` on `nodeRow 3`).
   - `covPos_succ` proves `CovPos (extendBy [] A) (π + 1)` via `extend_eq` (`capStep (withReader A T)`), bracketing `e` into one `withReader` step, applying `read_M` (`InPlace.upper`) to reach `inscribe A Uk T`, and invoking `covPos_coeff`.
   - `covPos_extend_acc` proves by `Acc (StepR rawStep)` on `V` that `CovPos A π` implies `CovPos (extendBy V A) (π + b)` (mirroring `Block.increment` in `BOPathPositionLinked.lean`), giving `covPos_atBlock : Block V b → CovPos (atBlock V) b`.
4. **Large step & Tower (`coversBase_large`, `coversBase_lifted`, `eps_advance_in_cone`)**: `U ++ largeRows T (slot U) = closeAt U (movePosition T (slot U))`. Bracket `e` into one `movePosition` copy `Uk ++ movePosition T (slot Uk)`, apply `read_M` (`InPlace.upper`, `pos_lay`) to reach `Uk ++ attach (atBlock Uk) T (slot Uk)`, and apply `covPos_atBlock`. Inducting on `n` gives `CoversBase (lifted T n) (stage F n)` for all `n`, and applying `coversBase_large` at `factorRows` (`coreBound`) yields `InPlace (ceilingRows T n) (Product.advance U)` for every epsilon `e ∈ [coreBound, ceilingAt (stage F n))`.

---

## Exact `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootEpsBlocks.lean
```

Output (exit code 0, zero warnings, zero errors):
```text
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.block_inplace_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.block_in_cone_of_mul_omega_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.eps_block_in_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.blocksAbove' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.coversBase_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.coversBase_upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.covPos_atBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.coversBase_large' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.eps_advance_in_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.eps_advance_in_cone_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.eps_advance_in_cone_dBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks.atomsOk_above_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
