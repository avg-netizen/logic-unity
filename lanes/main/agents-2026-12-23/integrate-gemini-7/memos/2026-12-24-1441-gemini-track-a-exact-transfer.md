# Track A (Row 28, part of Row 20): Exact Transfer Structure, Settled Pairs above 8, and Exhaustion Barriers on `[0, κ₄)`

- **Date:** 2026-12-24 15:09 CST
- **Target:** Row 28 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (sub-item of Row 20, Track A `Limit.Exact (root H)`): determine which pairs `(i, n)` with `9 ≤ n < κ₄` follow from already-settled pairs via the `Inv`/`u_i · c` transfer machinery of `GeminiTrackALimitExact` / `GeminiTrackALimitExact2`, prove the transfer theorems and concrete settled pairs in Lean, and characterize the exact limits of this transfer method.
- **Lean Deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiTrackAExactTransfer.lean` (module `LogicUnity.CrossRepo.GeminiTrackAExactTransfer`), compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2` (`EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`).
- **Claim File:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1441-gemini-track-a-exact-transfer.md` (`Status: DONE`).

---

## 1. Executive Summary & Scope Caveats

Every concrete result for `root H` below is **conditional on `H : Leveled`** (totality of `F`, matching `GeminiTrackALimitExact2` and `RoadStem256`). The general algebraic theorems (`RangeU`, `BoundedBelow`, composition closure) hold unconditionally in any `EmbeddingAlgebra ℕ`.

We resolve Row 28 in three parts:

1. **General Subalgebra Collapse (`RangeU`)** *(Lean-checked, unconditional in any `EmbeddingAlgebra ℕ`)*:
   The left-application image `RangeU z i := { f | ∃ c, f = D.app (uWord D z i) c }` satisfies `RangeU z i ⊆ Inv z i`, is closed under `D.app` (by left distributivity `D.ld`), contains `uWord D z k` for all `k > i`, and contains `iterU z i k c` for all `k ≥ 1`. In `initial H`, `RangeU (root H) i` is also closed under composition `(ops H).comp` (by `(RealizeLaverLists.laver _).right`). Consequently, iterating `D.app`, `uWord`, `iterU`, or `comp` on elements of `RangeU` never escapes `RangeU`. This algebraically explains the finite-table observation in `exact-transfer/scratch/transfer.cpp` (where `closure` on `A_10` equaled the 16 elements of `u_i · c`).

2. **Six Concrete Settled Pairs above `8` + One Exact Equivalence** *(Lean-checked under `H : Leveled`, pure arithmetic from `RoadStem256` with zero table `decide`)*:
   - **`(0, 9)`**: `Care (root H) 9 0` and `ExactAt (root H) 0 9` (via `(u_0 · W 4)(5) = 9`, from `Care 5 0`).
   - **`(0, 10)`**: `Care (root H) 10 0` and `ExactAt (root H) 0 10` (via `(u_0 · W 4)(6) = 10`, from `Care 6 0`).
   - **`(0, 12)`**: `Care (root H) 12 0` and `ExactAt (root H) 0 12` (via `(u_0 · W 3)(3) = 12`, from `Care 3 0`).
   - **`(2, 12)`**: `Care (root H) 12 2` and `ExactAt (root H) 2 12` (via `(u_2 · W 2)(3) = 12`, from `Care 3 2`).
   - **`(2, 16)`**: `Care (root H) 16 2` and `ExactAt (root H) 2 16` (via `(u_2 · j)(2) = 16`, from `Care 2 2`).
   - **`(2, nStar H)`**: setting `nStar H := (initial H).act ((initial H).app (uWord (initial H) (root H) 2) (root H)) 3`, we prove `16 < nStar H < κ₄`, `Care (root H) (nStar H) 2`, and `ExactAt (root H) 2 (nStar H)` (from `Care 3 2`).
   - **Exact equivalence `(0, 11) ↔ (0, 7)`**: `Care (root H) 11 0 ↔ Care (root H) 7 0` and `ExactAt (root H) 0 11 ↔ ExactAt (root H) 0 7` (via `(u_0 · W 4)(7) = 11`). Thus `(0, 11)` is equivalent to the unique smallest open pair `(0, 7)`.

3. **Exact Exhaustion / Barrier Theorems for `RangeU (root H) 0` and `RangeU (root H) 1` on `[0, κ₄)`** *(Lean-checked under `H : Leveled`, using kernel-checked `fPrefixesCheck` on `A_4` (`16`) and `A_8` (`256`) plus the pure-arithmetic `A_16`/`A_257` computations)*:
   - **Mod-16 period reduction (`mod16_reduction`)**: For `i ∈ {0, 1, 2}`, since `action H (uL i) 4 = κ₄`, `value (2^κ₄) (evalL κ₄ (uL i)) 16 = 2^κ₄`. Therefore, for every `LTerm` `a`, either `u_i · a` fixes every `m < κ₄`, or `u_i · a` agrees on `[0, κ₄)` with `u_i · W r` for some `r ∈ {1, ..., 15}`.
   - **Composition-closure of upper-bound barriers (`boundedBelow_comp`, `rangeU_boundedBelow_of_single`)**: Defining `BoundedBelow D B K f := ∀ m, D.act f m < K → D.act f m ≠ m → D.act f m ≤ B`, we prove `BoundedBelow` is closed under composition (`comp`). Since `u_i · (comp a b) = comp (u_i · a) (u_i · b)` in `initial H`, any upper-bound barrier proved for single `LTerm`s `u_i · a` automatically lifts to **every** `f ∈ RangeU (root H) i`, including arbitrary finite compositions in the full Laver envelope `initial H`.
   - **Sharp barrier at `i = 0` (`rangeU_0_boundedBelow_12`, `no_rangeU_0_transfer_above_12`)**: Every `f ∈ RangeU (root H) 0` and every `m` with `act f m < κ₄` and `act f m ≠ m` satisfies `act f m ≤ 12`. **No pair `(0, n)` with `13 ≤ n < κ₄` can be reached by any `RangeU (root H) 0` transfer.**
   - **Sharp barrier at `i = 1` (`rangeU_1_boundedBelow_7`, `no_rangeU_1_transfer_above_7`)**: Every `f ∈ RangeU (root H) 1` and every `m` with `act f m < κ₄` and `act f m ≠ m` satisfies `act f m ≤ 7`. **No pair `(1, n)` with `8 ≤ n < κ₄` can be reached by any `RangeU (root H) 1` transfer.**

**Plain statement of limitations / what is weaker than it might look:**
- The exhaustion barriers apply to `RangeU (root H) i = { u_i · c | c : (initial H).A }`, which covers all `uWord_app_mem_inv` and `iterU` transfers (and all `D.app` / `comp` closures of them). They do **not** rule out hypothetical elements of `Inv (root H) i \ RangeU (root H) i` (if any exist) or non-`Inv` proof techniques.
- For `i = 2`, the four residues `r ∈ {5, 6, 9, 10}` have `actN 10 (W r) 2 = 10 > 4` (verified computationally in `A_10`), so `act (u_2 · W r) 4 > κ₄`. We know `Care (act (u_2 · W r) m) 2` for `m ∈ {2, 3}`, giving 8 values whose exact placement (`< κ₄` vs `≥ κ₄`) is not determined at `A_23` (in `reach-23.log`, all 8 are `≥ 23`, as is `nStar H ≥ 23`). We therefore do **not** claim an exhaustion barrier for `i = 2`.
- Row 20 (`Limit.Exact (root H)`) remains open: the unique smallest open pair is still `(0, 7)` (now proved equivalent to `(0, 11)`), and our barriers prove that `RangeU`-transfer alone cannot settle `(1, n)` for any `9 ≤ n < κ₄` or `(0, n)` for any `13 ≤ n < κ₄`.

---

## 2. Claim-by-Claim Grading

| Claim | Grade | Lean Theorem / Evidence |
|---|---|---|
| `RangeU z i ⊆ Inv z i`, closed under `D.app`, contains `uWord D z k` (`k > i`) and `iterU z i k c` (`k ≥ 1`) | **Lean-checked** | `rangeU_subset_inv`, `app_mem_rangeU`, `uWord_mem_rangeU`, `iterU_mem_rangeU` |
| `BoundedBelow D B K` is closed under composition | **Lean-checked** | `boundedBelow_comp` |
| `evalL 17 (uL 2) = 12` (pure arithmetic, zero table `decide`) | **Lean-checked** | `eval17_u2` |
| `Care (root H) 16 2` and `ExactAt (root H) 2 16` (under `Leveled`) | **Lean-checked** | `care_root_16_2`, `exactAt_root_2_16` |
| `Care (root H) 12 0`, `ExactAt 0 12`, `Care 12 2`, `ExactAt 2 12` (under `Leveled`) | **Lean-checked** | `care_root_12_0`, `exactAt_root_0_12`, `care_root_12_2`, `exactAt_root_2_12` |
| `Care (root H) 9 0`, `ExactAt 0 9`, `Care 10 0`, `ExactAt 0 10` (under `Leveled`) | **Lean-checked** | `care_root_9_0`, `exactAt_root_0_9`, `care_root_10_0`, `exactAt_root_0_10` |
| `Care (root H) 11 0 ↔ Care (root H) 7 0` and `ExactAt 0 11 ↔ ExactAt 0 7` (under `Leveled`) | **Lean-checked** | `care_root_11_0_iff_7_0`, `exactAt_root_0_11_iff_0_7` |
| `16 < nStar H < κ₄`, `Care (root H) (nStar H) 2`, `ExactAt 2 (nStar H)` (under `Leveled`) | **Lean-checked** | `nStar_gt_16`, `nStar_lt_kappa4`, `care_root_nStar_2`, `exactAt_root_2_nStar` |
| Mod-16 period reduction for `u_i · a` on `[0, κ₄)` (`i ≤ 2`, under `Leveled`) | **Lean-checked** | `mod16_reduction` |
| Every `f ∈ RangeU (root H) 0` (arbitrary `c : (initial H).A`) satisfies `BoundedBelow 12 κ₄`; no `13 ≤ n < κ₄` is a non-trivial image | **Lean-checked** | `rangeU_0_boundedBelow_12`, `no_rangeU_0_transfer_above_12` |
| Every `f ∈ RangeU (root H) 1` (arbitrary `c : (initial H).A`) satisfies `BoundedBelow 7 κ₄`; no `8 ≤ n < κ₄` is a non-trivial image | **Lean-checked** | `rangeU_1_boundedBelow_7`, `no_rangeU_1_transfer_above_7` |
| For `i = 2`, `r ∈ {5, 6, 9, 10}` have `actN 10 (W r) 2 = 10 > 4`, so their images at `m ∈ {2, 3}` are not bounded by `act (u_2 · W r) 4 ≤ κ₄` | **Hand / computational check** (Python on `A_10`, corroborated by `reach-23.log`) | Not formalized in Lean |
| `nStar H ≥ 23` and the 8 candidate `(2, act (u_2 · W r) m)` values (`r ∈ {5,6,9,10}`, `m ∈ {2,3}`) are `≥ 23` | **Hand / computational check** (`reach-23.log`) | Not formalized in Lean |
| Whether `Inv (root H) i = RangeU (root H) i` or whether `Inv \ RangeU` yields any new transfers below `κ₄` | **Open / Conjecture** | Not settled here |

---

## 3. Key Proof Details

### 3.1 Pure-Arithmetic Concrete Computations (Zero Table `decide`)
- **`eval17_u2`**: Using `RoadStem256.orbit12` and `RoadStem256.succ_act`, we derive `actN 257 (W z) 2 = 256` for `z ∈ {9, 10, 11}`, and using `RoadStem256.left_powers.1` (`actN 257 (W 7) 2 = 256`) plus `succ_act` at `N = 17`, we derive `actN 17 (W z) 2 = 17` for `z ∈ {5, 6, 7}`. Thus in `A_17`, every `z ∈ {5, 6, 7, 9, 10, 11}` has period dividing `4`, so `z ⋆ 5 = z ⋆ 9 = z + 1`. Stepping `8 ⋆ 1..4 = 9..12` and `4 ⋆ 1..4 = 5..8` gives `3 ⋆ 3 = 12`, `2 ⋆ 2 = 12`, and `evalL 17 (uL 2) = 1 ⋆ 2 = 12`.
- **`(2, 16)`**: `evalL 17 (u_2 · j) = 12 ⋆ 1 = 13`. From `RoadStem256.orbit14` + `succ_act`, `actN 257 (W 13) 2 = 16`, so `actN 17 (u_2 · j) 2 = 16 < 17`, giving `(u_2 · j)(2) = 16`.
- **`(0, 12)` and `(2, 12)`**: Projecting `RoadStem256.fourteen` (`14 ⋆ 14 = 65520`) and `RoadStem256.top_row.1` (`65520 ⋆ 14 = 65534`) to `A_16` gives `13 ⋆ 4 = 2^16` (period 4 in `A_16`), hence `12 ⋆ 2 = 13 ⋆ 13 = 14`, so `evalL 16 (u_2 · W 2) = evalL 16 (u_0 · W 3) = 14`. Projecting the first seven rows of `RoadStem256.rows` to `A_16` gives `value (2^16) 14 8 = 61440 = 15 · 2^12`, so `action H (u_0 · W 3) 3 = action H (u_2 · W 2) 3 = 12`.
- **`(0, 9)`, `(0, 10)`, and `(0, 11) ↔ (0, 7)`**: `evalL 16 (u_0 · W 4) = 14 ⋆ 2 = 15 ⋆ 15 = 240`. Applying `RoadStem256.prod_act` to `240 ⋆ 15 = 255` (`RoadStem256.rows.2.1`) with `jump_slide` on `W 15` and `W 255` gives `actN 257 (W 240) (4 + u) = 8 + u` for `u < 4`, so `u_0 · W 4` sends `5 ↦ 9`, `6 ↦ 10`, `7 ↦ 11`.
- **`(2, nStar H)`**: By `act_strictMono`, `16 = (u_2 · j)(2) < (u_2 · j)(3) < (u_2 · j)(4) = step 2 (step 0 2) = step 2 4 = κ₄`.

### 3.2 Exhaustion Barriers on `[0, κ₄)`
- For `i ∈ {0, 1}`, `mod16_reduction` reduces all single `LTerm`s `a` to the 15 residues `r ∈ {1, ..., 15}`.
- For each `r`, `actN 4 (W r) k_r = 4` (verified via kernel-checked `fPrefixesCheck 16`) forces `m < step i k_r` whenever `act (u_i · W r) m < κ₄`.
- For `i = 1`: `r = 15` has `k_15 = 0`, `step 1 0 = 0` (impossible); all `r ∈ {1, ..., 14}` have `actN 8 (u_1 · W r) (step 1 k_r - 1) ≤ 7` (verified via kernel-checked `fPrefixesCheck 256`).
- For `i = 0`:
  - `r = 1, 2` are `u_1, u_2` (max value `< κ₄` is `6, 5 ≤ 12`).
  - `r = 3, 4` have max values `12, 11 ≤ 12` (from the pure-arithmetic computations above).
  - `r = 5, 6, 7` factor mod 16 via `4 ⋆ s = r` (`s = 1, 2, 3`) and `D.ld` as `(u_0 · W 4) · (u_0 · W s)`, giving max values `10, 9, 8 ≤ 12`.
  - `r = 8` has `evalL 8 (u_0 · W 8) = 256`, so it fixes all `m < 8 = step 0 3`.
  - `r = 9, ..., 15` all have `actN 8 (u_0 · W r) (step 0 k_r - 1) ≤ 6 < 8` (via `fPrefixesCheck 256`).
- Finally, `rangeU_boundedBelow_of_single` uses `RealizeLaverLists.induction`, `(RealizeLaverLists.laver _).right`, and `boundedBelow_comp` to lift both barriers from single `LTerm`s to all `f ∈ RangeU (root H) i`.

---

## 4. Verification & `#print axioms` Output

Command run via Desktop Commander:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiTrackAExactTransfer.lean
```

Exact output (`EXIT=0`, zero warnings, zero errors):
```text
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.rangeU_subset_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.app_mem_rangeU' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.uWord_mem_rangeU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.iterU_mem_rangeU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.boundedBelow_comp' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.eval17_u2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_2_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_0_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_2_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_0_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_0_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_0_11_iff_0_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.nStar_gt_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.nStar_lt_kappa4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_2_nStar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.mod16_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.rangeU_0_boundedBelow_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.rangeU_1_boundedBelow_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.no_rangeU_0_transfer_above_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAExactTransfer.no_rangeU_1_transfer_above_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
