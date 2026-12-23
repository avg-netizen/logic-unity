# MIXED-MINIMA Residual 2: Universal Linked-Tape Floor, Unused-Row Audit, and Exact Admissibility Equivalence for `gainLimit`

- **Date**: 2026-12-23 15:25 CST
- **Target**: `lanes/main/BLOCKED-OPUS56.md` item #11 — **MIXED-MINIMA Residual 2 / least copies (the open critical value)** (components 3 and 6; `ROADMAP.md` Queue / Parked-open).
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1511-gemini-mixed-minima-residual2.md`
- **Deliverables**:
  - `/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedMinimaResidual2.lean` (`LogicUnity.CrossRepo.GeminiMixedMinimaResidual2`) — compiles cleanly against the repo (`EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`).
  - `/srv/vault/_Inbox/gemini/logic-unity/2026-12-23-1511-gemini-mixed-minima-residual2.md` (this memo).

---

## 1. Executive Verdict & Honest Status

**Bottom line on Residual 2**: The core existence question — whether `floorChart` is admitted for `BOGainLimit.gainLimit`, or more generally whether `gainLimit` has a pointwise-least chart (and whether the least critical value at address 5 equals `2^(2^2059)`) — **remains open** (`[conj]` / open problem in Dougherty II §8, arXiv `math/9503204`). Nothing in the unused rows `p` and `r` of `gainLimit`, nor any finite-level Laver-table calculation accessible in Lean, decides `(U1)`–`(U4)` at `tower (C2 4) = 2^(2^2059)` and above.

What **is** settled and newly Lean-checked in `GeminiMixedMinimaResidual2.lean`:

1. **Universal linked-tape column-4 floor (removing `Leveled` and extending `RoadMixedMinimaResidualColumns` from `gainLimit` to every legal/parsed Mixed tape)** `[Lean]`:
   - On any valid linked tape `stem ++ U` with `0 < U.length`, the first row of `U` is forced to be `([0,1,2,3,4,5], 3)` (`linked_head_eq`).
   - A computable recursive function `stepList U` assigns an exact column-4 chain length to every address of `stem ++ U`, and `linkedFloor U` turns it into a universal pointwise lower-bound chart matching `floorChart` on `factorRows` (`linkedFloor_factorRows : linkedFloor factorRows = floorChart`).
   - Every admitted chart `ys` of **any** valid linked tape `stem ++ U` satisfies `List.Forall₂ (· ≤ ·) (linkedFloor U) ys` (`linked_floor`), and therefore every legal Mixed tape (`mixed_floor`) and every tape accepted by `Mixed.Parse.decode` (`parsed_floor`) satisfies this floor unconditionally (no `Leveled` hypothesis).
   - Every non-empty valid linked tape — and hence every legal Mixed tape at every supported base — has `256 ≤ ys[4]` and `2^(2^2059) ≤ ys[5]` unconditionally (`linked_fifth_lower`, `mixed_fifth_lower`).
   - Conditionally, if `linkedFloor U` is admitted for `stem ++ U`, it is the pointwise-least chart (`linked_least_of_admitted`).

2. **Exact audit of the two unused rows `p` and `r` of `gainLimit` and unconditional iff characterization of `Admitted gainLimit floorChart` and `Least gainLimit floorChart`** `[Lean]`:
   - `row_link_iff_triple`: Any link-form row `([0,1,2,a,b,c], 3)` on a chart starting `[0,1,2,...]` is witnessed iff `Triple a b c`.
   - `gainLimit_base_iff`: On any strictly increasing 10-point chart `[0,1,2,4,256,x5,x6,x7,x8,x9]`, `Admitted gainLimit` is **equivalent** to the four conditions:
     - `Quad 4 256 x5 x6` (row 4 `q`),
     - `StrideTwo 4 256 x5 x6 x7` (row 5 `r`),
     - `Quad x5 x6 x7 x8` (row 6 `s`),
     - `Triple x6 x8 x9` (row 7 `t`).
   - **Unused row 3 (`p = ([0,1,2,3,4,5], 3)`) is unconditionally redundant** given row 4 (`q`), because `q` already witnesses `Triple 4 256 x5`, which `row_link_iff_triple` lifts to a witness for `p` `[Lean]`. Thus row `p` cannot tighten `floorChart` or create an obstruction beyond `q`.
   - **Unused row 5 (`r = ([3,4,5,6,7], 2)`) is NOT known to be redundant**, and is isolated as the standalone condition `U3a_floor : StrideTwo 4 256 (tower (C2 4)) (tower (C2 8)) (tower (C2 16))` (`[Lean]`). Conversely, rows 4 and 5 together (`q` and `r`) already force `Triple x5 x6 x7` via `r · q` (`strideTwo_implies_triple`, `[Lean]`), which supplies the first triple of row 6 (`s`).
   - `floorChart_admitted_iff` & `floorChart_least_iff`: Unconditionally (using `RoadStem256.triple_two_four`),
     `Least gainLimit floorChart ↔ Admitted gainLimit floorChart ↔ U12_floor ∧ U3a_floor ∧ U3b_floor ∧ U4_floor` `[Lean]`.
   - `four_far_256`: Unconditional lower bound `Triple 4 256 t → 2^(2^2059) ≤ t` `[Lean]`.

3. **Why single-word orbit charts cannot witness `U12_floor` / `floorChart`** `[Lean]` / `[hand]`:
   - `orbit_chart_ge_gen4`: For any single word `v` with `sigN N v = 2`, `actN N v 2 = 4`, `actN N v 4 = 256` and `orbit N .gen 4 ≤ N`, the fifth orbit point satisfies `orbit N .gen 4 ≤ actN N v (actN N v 256)` `[Lean]`.
   - Since `orbit N .gen 4` is the fourth generator iterate `L_4` (already above `2^(2^2059)` if `v` were to step `4 ↦ 256 ↦ 2^(2^2059) ↦ ...`), a single word `v` starting at `2` cannot simultaneously stay at the column-4 floor at `x5` and `x6` unless `orbit N .gen 4 ≤ tower (C2 8)` `[hand]`.

---

## 2. Plain Statement of Limitations & What Remains Open

To avoid overstating what was achieved:
- **`linked_least_of_admitted` and `floorChart_least_iff` are conditional / biconditional**: They do **not** prove `Admitted gainLimit floorChart` or `∃ ys, Least gainLimit ys`.
- **The open core `(U1)`–`(U4)` is untouched as a truth value** `[conj]`:
  - `(U12_floor)`: `Quad 4 256 (tower (C2 4)) (tower (C2 8))` (which includes Dougherty's `(U1)` `Triple 4 256 (2^(2^2059))`).
  - `(U3a_floor)`: `StrideTwo 4 256 (tower (C2 4)) (tower (C2 8)) (tower (C2 16))`.
  - `(U3b_floor)`: `Quad (tower (C2 4)) (tower (C2 8)) (tower (C2 16)) (tower (C2 32))`.
  - `(U4_floor)`: `Triple (tower (C2 8)) (tower (C2 32)) (tower (C2 128))`.
- **Why neither direct computation nor the current column machinery resolves `(U12_floor)`–`(U4_floor)`** `[hand]`:
  - `tower (C2 4) = 2^(2^2059)` is far beyond direct finite-table enumeration.
  - Dougherty's Lemmas 2–5 (`RoadMixedMinimaResidualColumns.lean`) only give **lower bounds** (`Chain.column_count`), not upper-bound realizations (`Triple` / `Quad` / `StrideTwo` witnesses). Realizing `Triple 4 256 (2^(2^2059))` requires either constructing a Laver-table word `q` with exact critical-index jump `4 ↦ 256 ↦ 2^(2^2059)` (still open in Dougherty II §8, arXiv `math/9503204`, where only the column-3 bound `2^2059` and the column-4 bound `2^(2^2059)` are proved as lower bounds) or proving a sharper lower bound that rules out `2^(2^2059)`.
  - Even on the universal linked-tape side, `linkedFloor U` is tight on `stem` (`[0,1,2,4,256]` is admitted by `RoadStem256.stem_least`), and gives a valid lower bound on every `stem ++ U`, but whether `linkedFloor U` is realized on any non-empty `U` (even the 1-row extension `stem ++ [([0,1,2,3,4,5], 3)]`) is equivalent to `(U1)` (`Triple 4 256 (2^(2^2059))`) `[Lean]` (via `row_link_iff_triple`).

---

## 3. Theorem Inventory (`LogicUnity.CrossRepo.GeminiMixedMinimaResidual2`)

| Theorem | Grade | Role |
|---|---|---|
| `ChainAt.push`, `ChainAt.toChain` | `[Lean]` | Fixed-level column-4 chain pushforward and conversion to `Chain` |
| `linkedFloor_factorRows` | `[Lean]` | `linkedFloor factorRows = floorChart` (definitional `rfl`) |
| `linked_head_eq` | `[Lean]` | Forces `U[0] = ([0,1,2,3,4,5], 3)` for every non-empty valid linked tape `stem ++ U` |
| `stepList_strict` | `[Lean]` | Strict monotonicity of `stepList U` from index 3 onward |
| `linked_chainAt` | `[Lean]` | Exact fixed-level chain of length `(stepList U)[j] - (stepList U)[i]` between any `3 ≤ i ≤ j` |
| `linked_columns` | `[Lean]` | `ys[0] + tower (C2 (2 ^ (stepList U)[k])) ≤ ys[k]` for all `3 ≤ k < ys.length` |
| `linked_floor` | `[Lean]` | `List.Forall₂ (· ≤ ·) (linkedFloor U) ys` for every admitted chart of `stem ++ U` |
| `linked_least_of_admitted` | `[Lean]` | `Admitted (stem ++ U) (linkedFloor U) → Least (stem ++ U) (linkedFloor U)` |
| `stepList_five` | `[Lean]` | `(stepList U)[5] = 2` for every non-empty valid linked tape `stem ++ U` |
| `linked_fifth_lower` | `[Lean]` | Unconditional `256 ≤ ys[4] ∧ 2^(2^2059) ≤ ys[5]` for every non-empty valid linked tape |
| `mixed_floor`, `mixed_fifth_lower`, `parsed_floor` | `[Lean]` | Specialization to every legal / parsed `Mixed` tape at every supported base (no `Leveled`) |
| `row_link_iff_triple` | `[Lean]` | Link row `([0,1,2,a,b,c], 3)` on `[0,1,2,...]` is witnessed iff `Triple a b c` |
| `gainLimit_base_iff` | `[Lean]` | Exact iff for `Admitted gainLimit [0,1,2,4,256,x5,x6,x7,x8,x9]` (eliminating row `p`) |
| `floorChart_admitted_iff`, `floorChart_least_iff` | `[Lean]` | Unconditional `Least gainLimit floorChart ↔ U12_floor ∧ U3a_floor ∧ U3b_floor ∧ U4_floor` |
| `four_far_256` | `[Lean]` | Unconditional `Triple 4 256 t → 2^(2^2059) ≤ t` |
| `strideTwo_implies_triple` | `[Lean]` | `Quad 4 256 x5 x6 → StrideTwo 4 256 x5 x6 x7 → Triple x5 x6 x7` |
| `orbit_chart_ge_gen4` | `[Lean]` | Any single-word orbit `2 ↦ 4 ↦ 256` has `orbit N .gen 4 ≤ actN N v (actN N v 256)` |

---

## 4. Verification & `#print axioms` Output

Command executed:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMixedMinimaResidual2.lean
```
Exit code: `0` (zero errors, zero warnings, zero `sorry`, zero `native_decide`).

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.ChainAt.push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.ChainAt.toChain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linkedFloor_factorRows' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_head_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.stepList_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_chainAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_columns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_least_of_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.stepList_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_fifth_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.mixed_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.mixed_fifth_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.parsed_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.row_link_iff_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.gainLimit_base_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.floorChart_admitted_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.floorChart_least_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.four_far_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.strideTwo_implies_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.orbit_chart_ge_gen4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
