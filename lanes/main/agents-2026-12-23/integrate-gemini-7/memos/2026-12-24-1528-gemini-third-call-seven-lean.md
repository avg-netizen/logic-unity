# Row 15 (`third-one-call`) — Lean-Checked Exclusion of 7-Entry Rows in `TreeIn Q` and Unconditional One-Call Lower Bound (`L ≥ 22`)

- **Date**: 2026-12-24
- **Target**: Sub-item of Row 15 (`third-one-call` / `ThirdJoint`) in `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` — discharging the remaining `∀ r ∈ Q, r.1.length ≤ 6` hypothesis of `RoadCrossRoot.Calc.third_of_narrow` (upgrading the earlier hand proof in `2026-12-24-1452-gemini-third-call-seven.md` to a fully compiled, sorry-free Lean 4 module).
- **Lean module**: `LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean` at `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdCallSevenLean.lean` (2,167 lines, zero `sorry`, zero `native_decide`, zero errors, zero warnings).
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1528-gemini-third-call-seven-lean.md` (`Status: DONE`).

---

## 1. Graded Summary of Results

| Claim | Grade | Lean Theorem |
|---|---|---|
| `powerLimit = ε_(ω^ω) < smallVeblenOrdinal = BOCutSeries.gain 1` | **Lean-checked** | `powerLimit_lt_smallVeblenOrdinal` |
| Every `Shape.Lawful` tape with `HasRankRaw` containing a row of length `> 6` has rank `≥ smallVeblenOrdinal` | **Lean-checked** | `lawful_V_ge_smallVeblenOrdinal` |
| Every `pathBlock` tape has all rows of length `≤ 6` | **Lean-checked** | `pathBlock_le_six` |
| Every `Assembled` block has all rows of length `≤ 6` | **Lean-checked** | `assembled_le_six` |
| Every tape in `TreeIn Q` (at any rank) has all rows of length `≤ 6` | **Lean-checked** | `treeIn_le_six` |
| Unconditional one-call doubling bound `Q.length + 3 ≤ 2 * P.length` for all `TreeIn Q`, `Valid P`, `Unary P Q` | **Lean-checked** | `narrow_call_all` |
| Unconditional one-call `ThirdOn` lower bound `6 + wN eC f.1 + 16 ≤ 3 * P.length` for `Att (.low f)`, `16 ≤ wN eC f.1` (i.e. `L ≥ 22`), `TreeIn Q`, `Valid P`, `Unary P Q`, `HasRankRaw P (ε_ f.repr)` | **Lean-checked** | `third_one_call` |

---

## 2. Scope & Honest Limitations

This result is **strictly narrower than full Row 15 (`ThirdJoint`)**:

1. **One-call only**: `third_one_call` applies to a single recursive call `RoadCrossRoot.Calc.Unary P Q` where `TreeIn Q` and `Valid P`. Multi-call compositions (`≥ 2` recursive calls, i.e., full `ThirdJoint`) remain open.
2. **Threshold `L ≥ 22` (`16 ≤ wN eC f.1`)**: Because `third_of_narrow` in `RoadCrossRootThirdCallRows.lean` requires `16 ≤ wN eC f.1`, the finite gap `14 ≤ L ≤ 21` (`8 ≤ wN eC f.1 ≤ 15`) remains open even for one call.

What *is* completely closed (Lean-checked, zero extra hypotheses) is the exact missing lemma flagged in `RoadCrossRootThirdCallRows.lean` and `BLOCKED-OPUS56.md` Row 15: no 7-entry row (`V`-row) can ever occur in `pathBlock`, `Assembled`, or `TreeIn Q`, so `narrow_call` and `third_of_narrow` become unconditional.

---

## 3. Proof Architecture (`GeminiCrossRootThirdCallSevenLean.lean`)

1. **Section 1 — Ordinal Separation (`powerLimit_lt_smallVeblenOrdinal`)**:
   - Proves `ω ^ (Lanes.AstraA6.rangeHierarchy (n + 1) x) ≤ Lanes.AstraA6.rangeHierarchy (n + 1) x` and `ε_ x ≤ rangeHierarchy 1 (x + 1)` via `isNormal_veblen 1` and `nfp_le_fp`.
   - Combines `powerLimit = ε_(ω^ω)` with `rangeHierarchy_stages`, `finiteVeblen_eq_rangeHierarchy`, and `smallVeblenOrdinal = ⨆ n, finiteVeblen (n + 1) 0` (using `ω ^ ω < rangeHierarchy 2 0` and monotonicity of `rangeHierarchy 1`) to obtain `powerLimit < smallVeblenOrdinal` and `powerLimit < BOCutSeries.gain 1`.
2. **Section 2 — Exact `Shape.Lawful` Step Semantics & Prefix Rank Monotonicity**:
   - Establishes exact `Raw.case` and `Raw.M` characterizations for every `Shape.Kd` top row (`R`, `N`, `K` with `F`, `K` non-`F`, `F`, `S`, `V`) on `Shape.tape g (n + 1)` under `Shape.Good g (n + 2)`.
   - Proves `tape_prefix_lt` and `tape_prefix_le`: every lawful prefix of a ranked lawful tape has rank strictly less than (or `≤`) the full tape.
   - Proves `S_to_N`: replacing a top `S t z` row with `N z` yields a lawful tape of rank `≤` the original.
3. **Section 3 — Lawful Tape Embeddings (`Emb`, `EmbLe`) and `emb_rank`**:
   - Defines order-preserving embeddings `EmbData g₁ n₁ g₂ n₂` (and `EmbLe` with `φ n₁ ≤ n₂`) preserving `Match φ (g₁ i) (g₂ (φ i))` (with `N` allowed to match `N` or `S`) and preserving the 2-step adjacency `φ (i - 1) = φ i - 1 ∧ φ (i - 2) = φ i - 2` at `V`-rows.
   - Proves preservation under glue steps (`EmbData.step_glue`), round steps (`EmbLe.step_round`), and iterated `Eiter` (`EmbLe.step_Eiter`).
   - Proves `emb_rank`: `Emb g₁ n₁ g₂ n₂ → HasRankRaw (Shape.tape g₁ n₁) α → HasRankRaw (Shape.tape g₂ n₂) β → α ≤ β` by induction on `HasRankRaw`.
4. **Section 4 — Witness `g_t8` and `lawful_V_ge_smallVeblenOrdinal`**:
   - Defines the 8-row lawful witness `g_t8` (`B, B, R, N 3, K 4, F 5, S 5 6, V`), proves `g_t8_good : Shape.Good g_t8 9`, and verifies `Raw.M (BOGainLimit.compact 1) = some (Shape.tape g_t8 8)` (`by decide`), giving `t8_rank : HasRankRaw (Shape.tape g_t8 8) (BOCutSeries.gain 1)`.
   - Shows any `Shape.Good` tape with `g m = .V` admits an embedding `emb_t8_of_V : Emb g_t8 8 g m`.
   - Since every non-`V` `Shape.row` has length `≤ 6`, any lawful tape with a row of length `> 6` has a `V`-row at some index `i + 1`, hence rank `≥ BOCutSeries.gain 1 = smallVeblenOrdinal`.
5. **Section 5 — Structural Induction for `pathBlock`, `Assembled`, and `TreeIn Q`**:
   - `pathBlock_le_six`: `pathBlock_ok` gives `HasRankRaw (stem ++ U) x` with `x < powerLimit < smallVeblenOrdinal`, while `Shape.cone_lawful` gives `Shape.Lawful (stem ++ U)`; by `lawful_V_ge_smallVeblenOrdinal`, no row of `U` can exceed length 6.
   - `assembled_le_six`, `Le6.expo`, `Le6.leaf`, and mutual structural induction `Le6.tree` / `Le6.stepS` / `Le6.word` propagate `Le6` through `blocks.Builds`, `Mixed.rows`, `Src.im4`, `Tr`, `Sp`, and `Gen.Wd` to `treeIn_le_six`, immediately yielding `narrow_call_all` and `third_one_call`.

---

## 4. Verification (`#print axioms`)

Compiled cleanly with:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdCallSevenLean.lean
```

Exact output (exit code 0, zero warnings, zero `sorry`, zero `native_decide`):
```
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean.powerLimit_lt_smallVeblenOrdinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean.lawful_V_ge_smallVeblenOrdinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean.treeIn_le_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean.narrow_call_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean.third_one_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
