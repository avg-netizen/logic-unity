# CROSS-ROOT: Exact One-Call Lower Bound (`ThirdOn`) for `L ≥ 14` and Tightened `TreeIn` One-Call Bound (Row 15)

- **Date:** 2026-12-24 21:49 CST
- **Target:** Row 15 (`BLOCKED-OPUS56.md` / `ROADMAP.md` Queue → `CROSS-ROOT`, sub-item `third-one-call` / `ThirdJoint`): tighten the one-call bound `Q.length + 3 ≤ 2 * P.length` into the recursive class `TreeIn Q`, resolve the open `ThirdOn` one-call gap `14 ≤ L ≤ 21` (`8 ≤ wN eC f.1 ≤ 15`) left by `GeminiCrossRootThirdCallSevenLean.third_one_call`, and analyze what carries over to two calls.
- **Deliverables:**
  - `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdCallExact.lean` (`LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact`, compiles cleanly with exit code 0, zero warnings, zero `sorry`, zero `native_decide`)
  - `/srv/vault/_Inbox/gemini/logic-unity/2026-12-24-2100-gemini-third-call-exact.md` (this memo)
  - `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2100-gemini-third-call-exact.md` (`Status: DONE`)

---

## 1. Summary & Claim Grades

| Claim | Status / Grade | Exact Statement / Scope |
|---|---|---|
| `M_eq_copied_of_le_six` | **Lean-checked** | If `copied P = some P₀`, `M P = some Q`, and every row of `Q` has length `≤ 6`, then `Q = P₀` (no `fullcomp` completion fires). |
| `linked_first_row` | **Lean-checked** | For any valid `Linked` block `stem ++ U` with `0 < U.length`, `U[0] = ([0, 1, 2, 3, 4, 5], 3)`. |
| `linked_call_five` / `treeIn_call_five` | **Lean-checked** | Unconditionally for every `Q` with `TreeIn Q` (flat or not), `Valid P`, and `Calc.Unary P Q`: `Q.length + 5 ≤ 2 * P.length` (improves `call_two` / `narrow_call_all` from `+ 3` to `+ 5`). |
| `third_one_call_ge_14_ne_15` | **Lean-checked** | Unconditionally for every `L = 6 + wN eC f.1 ≥ 14` with `L ≠ 15` (`8 ≤ wN eC f.1`, `wN eC f.1 ≠ 9`): `6 + wN eC f.1 + 16 ≤ 3 * P.length`. Closes 7 of the 8 open gap lengths (`L = 14, 16, 17, 18, 19, 20, 21`) and all `L ≥ 22`. |
| `block_call_not_cutLo_four_top` | **Lean-checked** | At every epsilon rank `ε_ x`, the `cutLo r = 4, cutHi r = C.length + 1` equality case of `Q.length + 5 = 2 * P.length` is impossible: it forces `U = product U₀ U₀` (rank `a * a ≠ ε_ x`) or `U = layer 1 U₀ U₀` (rank `a ^ a ≠ ε_ x`). |
| `block_call_six_or_high_six` | **Lean-checked** | At every epsilon rank `ε_ x` with `10 ≤ (stem ++ U).length` and row lengths `≤ 6`, either `(stem ++ U).length + 6 ≤ 2 * P.length`, OR `(stem ++ U).length + 5 = 2 * P.length` with `cutLo r = 2, cutHi r = C.length - 1` and a 6-entry `Form.upper` row `q ∈ U` with `q.2 = 3` and `3 ≤ q.1.headD 0` (`Shape.Kd.S` row from a `pathBlock` leaf). |
| `third_one_call_of_no_high_six` | **Lean-checked** | Conditional closure of `L = 15` (and all `L ≥ 14`): if `Q.drop 3` has no 6-entry row with step `3` and head `≥ 3`, then `6 + wN eC f.1 + 16 ≤ 3 * P.length` holds for ALL `L ≥ 14`, including `L = 15`. |
| Single remaining subcase (`L = 15`, `P.length = 10`, `Q.length = 15`, `cutLo r = 2`) | **Open** | Not yet ruled out unconditionally when `Q` contains a `Shape.Kd.S` row (`I[2] = ([8, 9, 10, 11, 12, 13], 3)`). See Section 3 for the exact finite witness shape. |
| Two-call carryover analysis | **Hand proof** | `Q = P₀'` and `Q.length + 5 ≤ 2 * P'.length` carry over to the second call `P' → Q` of a two-call chain `P → P' → Q`, but `P'` need not have all row lengths `≤ 6`, so `fullcomp` can fire in the first call `P → P'`. See Section 4. |

### Honest Assessment of Scope
- **What is completely unconditional:** `treeIn_call_five` (`Q.length + 5 ≤ 2 * P.length` for all `TreeIn Q`), `third_one_call_ge_14_ne_15` (`ThirdOn` one-call exact bound for all `L ≥ 14` with `L ≠ 15`), and `block_call_not_cutLo_four_top` (elimination of `cutLo r = 4` at every epsilon rank).
- **What is weaker than a full `∀ L ≥ 14` closure:** The single integer length `L = 15` (`wN eC f.1 = 9`, `P.length = 10`, `Q.length = 15`, where `3 * 10 = 30 < 31 = 15 + 16`) is proved only under the side condition `hnoS` (`∀ q ∈ Q.drop 3, q.1.length = 6 → q.2 = 3 → q.1.headD 0 < 3`), which holds for all tapes without a `Shape.Kd.S` row from `pathBlock` leaves, but is not yet discharged for `TreeIn Q` in general.

---

## 2. Proof Architecture

### 2.1 No `fullcomp` fires into `TreeIn Q` (`M_eq_copied_of_le_six`)
By `GeminiCrossRootThirdCallSevenLean.treeIn_le_six`, every row of `Q` with `TreeIn Q` has length `≤ 6`. By `GeminiCrossRootThirdJoint.fold_low_eq_or_long`, `fold_low` in `M` either leaves `P₀` unchanged or produces a row of length `≥ 7`. Hence `M P = some Q` with `copied P = some P₀` forces `Q = P₀` literally, so `Q = C ++ I` where `P = C ++ [r]`, `I.length = cutHi r - cutLo r`, and every `I[k]` is `remap r C[cutLo r - 1 + k]`.

### 2.2 Tightened one-call bound `Q.length + 5 ≤ 2 * P.length` (`linked_call_five`, `treeIn_call_five`)
For `Q = stem ++ U = C ++ I` with `Linked U`, `6 ≤ Q.length`, and row lengths `≤ 6`, the gap `2 * P.length - Q.length = C.length + 2 - (cutHi r - cutLo r)` is bounded below by `5` (and is `≥ 6` in every case except two):
- `cutLo r = 1` is impossible: `I[0] = remap r C[0] = remap r ([0, 1, 2], 1)` has length `3`, contradicting `Linked U` (every row in `U` has length `≥ 4`).
- `cutLo r ≥ 5` immediately gives `cutHi r - cutLo r ≤ (C.length + 1) - 5`, so `Q.length + 6 ≤ 2 * P.length`.
- `cutLo r = 4` gives `Q.length + 6 ≤ 2 * P.length` unless `cutHi r = C.length + 1` (in which case `Q.length + 5 = 2 * P.length`).
- `cutLo r = 3`: `I[0] = remap r ([0, 1, 2, 3, 4], 2) = ([a, b, c, d, e], 2)` has length `5`, so `I[0]` must be `Form.upper` (`3 ≤ a < b < c`). By `apEntry_up`, `a` must be shifted above `cutHi r`, forcing `cutHi r ≤ C.length - 1` (in fact `c < C.length + 1` via `apEntry_up` forces `cutHi r ≤ C.length - 1`), which yields `Q.length + 6 ≤ 2 * P.length`.
- `cutLo r = 2`: `I[0] = remap r ([0, 1, 2, 3], 1) = ([a, b, c, d], 1)` has length `4`, so `I[0]` is `Form.upper` (`3 ≤ a < b`). By `apEntry_up`, `cutHi r ≤ C.length - 1`, giving `Q.length + 5 ≤ 2 * P.length`, with equality only at `cutHi r = C.length - 1`.

Arithmetic consequence (`third_one_call_ge_14_ne_15`): From `L ≤ Q.length` (via `tapeS_good`) and `Q.length + 5 ≤ 2 * P.length`:
- If `L ≥ 16`: `2 * P.length ≥ L + 5`, so `3 * P.length ≥ 3 * ⌈(L + 5)/2⌉ ≥ L + 16` for all `L ≥ 16`.
- If `L = 14`: `2 * P.length ≥ 19 ⇒ P.length ≥ 10 ⇒ 3 * P.length = 30 = 14 + 16`.
- Only `L = 15` (`P.length = 10, Q.length = 15`, `3 * 10 = 30 < 31 = 15 + 16`) escapes `Q.length + 5 ≤ 2 * P.length`.

### 2.3 Eliminating `cutLo r = 4, cutHi r = C.length + 1` at every epsilon rank (`block_call_not_cutLo_four_top`)
When `cutLo r = 4, cutHi r = C.length + 1`, `C = stem ++ U₀` and `U = U₀ ++ I` with `I.length = U₀.length > 0`.
1. Since `cutHi r = C.length + 1 = fromEnd r.1 2` and `r.1` is strictly increasing, `r.2 = 1`, so `r.1.length ∈ {3, 4}`.
2. By `linked_first_row`, `C[3] = U₀[0] = ([0, 1, 2, 3, 4, 5], 3)`, and `I[0] = remap r C[3]` forces `apEntry r.1 1 3` to be defined.
3. Thus either `r = ([4, C.length + 1, C.length + 2], 1)` or `r = ([3, 4, C.length + 1, C.length + 2], 1)`.
4. Checking `apEntry` against `BOPath.Above.Product.jump` on every entry `z ∈ U₀[k].1` (all `≤ C.length + 1` by `rowAt_entry_le`):
   - `r = ([4, C.length + 1, C.length + 2], 1)` gives `I = relabel 0 U₀.length U₀`, so `U = product U₀ U₀`. By `Block.mul`, `HasRankRaw (stem ++ U) (a * a)` for `a > 1`, contradicting `mul_self_ne_epsilon` (`a * a ≠ ε_ x`).
   - `r = ([3, 4, C.length + 1, C.length + 2], 1)` gives `I = relabel 1 U₀.length U₀`, so `U = layer 1 U₀ U₀`. By `Block.opow`, `HasRankRaw (stem ++ U) (a ^ a)` for `a > 1`, contradicting `opow_self_ne_epsilon` (`a ^ a ≠ ε_ x`).

---

## 3. The Single Remaining Obstruction (`L = 15`, `cutLo r = 2`)

In `block_call_six_or_high_six`, the ONLY surviving case where `Q.length + 6 ≤ 2 * P.length` fails at an epsilon rank `ε_ x` (with `10 ≤ Q.length`) is:
- `P = C ++ [r]`, `Q = stem ++ U = C ++ I`, `cutLo r = 2`, `cutHi r = C.length - 1`.
- At `L = 15`: `C.length = 9`, `P.length = 10`, `I.length = 6`, `Q.length = 15`, `cutLo r = 2`, `cutHi r = 8`.
- `r` has step `l = 3` (since `cutHi r = fromEnd r.1 (l + 1) = 8`, `fromEnd r.1 2 = 10`, `fromEnd r.1 1 = 11`, and `r.1` is strictly increasing), `cutLo r = 2`, and `0, 1, 2` are all remapped in `I[0] = remap r ([0, 1, 2, 3], 1)` to entries `≥ 3`, forcing `r = ([0, 1, 2, 8, 9, 10, 11], 3)`.
- Under this `r`, `I[0] = ([8, 9, 10, 11], 1)`, `I[1] = ([8, 9, 10, 11, 12], 2)`, and `I[2] = remap r C[3] = ([8, 9, 10, 11, 12, 13], 3)` — a 6-entry `Form.upper` row with step `3` and head `8 ≥ 3` (`Shape.Kd.S`).
- To finish `L = 15` unconditionally, one needs only to rule out `Q = C ++ I` having `TreeIn Q` and rank `ε_ f.repr` (for `wN eC f.1 = 9`, `Q.length = 15`) when `I[0..2]` are `([8, 9, 10, 11], 1)`, `([8, 9, 10, 11, 12], 2)`, `([8, 9, 10, 11, 12, 13], 3)` — i.e., a shifted copy of `stem ++ [([0, 1, 2, 3, 4, 5], 3)]` sitting at index `9` inside a `TreeIn` tape of length `15`. Because `TreeIn Q` only produces `Shape.Kd.S` rows inside `pathBlock` leaves (which have `smallG` rank `< ε₀`), checking how a `TreeIn` decomposition `s : Tree U` of length `12` (`U.length = 12`) can contain the consecutive triple `I[0], I[1], I[2]` at `U[6..8]` is a finite structural check on `s` (likely ruling out `L = 15` completely, or exhibiting a counterexample at `L = 15` if `pathBlock` can legally place `([8, 9, 10, 11, 12, 13], 3)` there).

---

## 4. What Carries Over to Two Calls (`P → P' → Q`)

For a two-call chain `P → P' → Q` with `TreeIn Q`:
1. **Second step (`P' → Q`) carries over intact:** Because `TreeIn Q` guarantees `∀ z ∈ Q, z.1.length ≤ 6` and `Linked U`, both `M_eq_copied_of_le_six` (`Q = P₀'`) and `treeIn_call_five` (`Q.length + 5 ≤ 2 * P'.length`) apply unconditionally to the second call `P' → Q`. (And at epsilon ranks, `block_call_six_or_high_six` also applies to `P' → Q`.)
2. **First step (`P → P'`) does NOT inherit the length `≤ 6` invariant:** `P' = C ++ [r]` can already contain a row of length `7` — indeed, the exact `cutLo r = 2` boundary row `r = ([0, 1, 2, C.length - 1, C.length, C.length + 1, C.length + 2], 3)` in Section 3 has length `7`. Consequently:
   - `M_eq_copied_of_le_six` does **not** apply to `P → P'`: `fullcomp` (which creates rows of length `≥ 7`) can fire on the first call `P → P'`.
   - `P'` is also not guaranteed to be `Linked` (`r` itself is not `Form.upper` and has length `7`, so not `Form.link`), so `linked_call_five` does not directly apply to `P → P'`.
   - Therefore, extending to two calls requires bounding `P'.length` in terms of `P.length` on `P'` that may have a single trailing row `r` of length `≥ 7` (from `P' = C ++ [r]` where `C` is a prefix of `Q` and thus every row of `C` still has length `≤ 6` and is `Linked`!). That structural fact — **all rows of `P'.dropLast` (`= C`) have length `≤ 6` and are `Linked`, with only the final row `r` possibly violating `≤ 6`** — is the natural lever for a follow-up two-call proof, since `fold_low` firing on `P → P'` would still have to confine every `≥ 7`-entry row it produces to the single final index of `P'`.

---

## 5. Verbatim `#print axioms` Output

Command run via Desktop Commander:
```
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdCallExact.lean
```
Exit code: `0` (zero errors, zero warnings).

```text
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.M_eq_copied_of_le_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.linked_first_row' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.linked_call_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.treeIn_call_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.third_one_call_ge_14_ne_15' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.block_call_not_cutLo_four_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.block_call_six_or_high_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.third_one_call_of_no_high_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
