# Memo: Row 15 (`third-one-call`) — No 7-Entry Row in `TreeIn Q` and Unconditional One-Call Lower Bound from `L = 22`

- **Date**: 2026-12-24
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1452-gemini-third-call-seven.md`
- **Target**: Open sub-item of Row 15 in `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`third-one-call` / `ThirdJoint`): determine whether any tape in the recursive class (`pathBlock`, `Assembled`, `TreeIn Q`) can contain a 7-entry row (`r.1.length = 7`, i.e., a `Shape.V` row), and settle the one-call lower bound `6 + wN eC f.1 + 16 ≤ 3 * P.length` from `L = 22` (`16 ≤ wN eC f.1`).
- **Status**: **Resolved mathematically (hand proof)**; partial Lean draft written to `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdCallSeven.lean` (Section 1 only, uncompiled due to step limit and `lean-slot` queue contention).

---

## 1. Summary of Results and Grades

| Claim | Grade | Source / Notes |
|---|---|---|
| `BOGainLimit.compact 1 == (stem ++ factorRows).take 7` (`true`) and `rawStep (BOGainLimit.compact 1) 0 == some t8` (`true`), where `t8` has 8 rows and row 8 is a 7-entry (`V`) row | **Lean-checked** | Verified in Lean against the repo during this session (`#eval`). |
| `HasRankRaw (BOGainLimit.compact 1) (BOCutSeries.gain 1)` and `BOCutSeries.gain 1 = Operators.candidate = smallVeblenOrdinal` | **Lean-checked** | Existing repo theorems: `BOGainLimit.compact_rank 0`, `BOCutSeries.gain_one`, `LogicUnity.Lanes.AstraA6.candidate_eq_smallVeblenOrdinal`. |
| `powerLimit < smallVeblenOrdinal` (where `powerLimit = ε_(ω^ω)`) | **Hand proof** | Drafted in Section 1 of `GeminiCrossRootThirdCallSeven.lean` (not yet compiled); uses repo `AstraA3.Domination` (`small_iff`, `sm_one`, `Small.pow`, `Small.apply_G 0`, `NormalForm.epsilon`). |
| **Sharp 7-entry rank floor (`lawful_V_ge_smallVeblenOrdinal`)**: Every `Shape.Lawful` tape `P` with `Root P` containing a 7-entry (`Shape.V`) row has `smallVeblenOrdinal ≤ rank P` (witnessed sharply by `t8`) | **Hand proof** | Proved via monotone shape-embedding `Emb g₁ n₁ g₂ n₂` preserved across all raw steps (`.zero`, `.del`, `.succ`, `.trans`, `.lim`). |
| **No 7-entry rows in `pathBlock`, `Assembled`, or `TreeIn Q`** (`treeIn_le_six`: `TreeIn Q → ∀ r ∈ Q, r.1.length ≤ 6`) | **Hand proof** | Follows from `pathBlock_ok` (`x < powerLimit` + `Shape.cone_lawful`), `lawful_V_ge_smallVeblenOrdinal`, and structural induction mirroring `TR.*` in `RoadCrossRootThirdCallRows.lean`. |
| **Unconditional `narrow_call_all` & `third_one_call`**: For `TreeIn Q` and `Att (.low f)` with `16 ≤ wN eC f.1` (`L ≥ 22`), `Q.length + 3 ≤ 2 * P.length` and `6 + wN eC f.1 + 16 ≤ 3 * P.length` hold unconditionally | **Hand proof** | Immediate corollary of `treeIn_le_six` + existing Lean-checked `narrow_call` and `third_of_narrow` (`RoadCrossRootThirdCallRows.lean`). |

### Scope and Limitations (Plain Statement)
1. **No compiled Lean certificate yet**: Because the turn limit was reached before `GeminiCrossRootThirdCallSeven.lean` could be completed and run through `/srv/vault/projects/gemini-mcp/bin/lean -j2`, **none of the new theorems above have `#print axioms` output yet**; only the repo prerequisites and the `#eval` identity `BOGainLimit.compact 1 == (stem ++ factorRows).take 7` are Lean-checked. Section 1 (`powerLimit_lt_smallVeblenOrdinal`) is drafted in `GeminiCrossRootThirdCallSeven.lean` (lines 1–82) and remains to be compiled alongside Sections 2–5.
2. **Scope of Row 15**: `third_one_call` settles the **one-call** lower bound **from `L = 22`** (`16 ≤ wN eC f.1`) by removing the 7-entry-row hypothesis from `narrow_call` and `third_of_narrow`. It does **not** settle `14 ≤ L ≤ 21` or the multi-call (`≥ 2` calls) part of `ThirdJoint`.
3. **Numerical values below `ε₀`**: None are used in the proof (the ordinals compared are `powerLimit = ε_(ω^ω)` and `smallVeblenOrdinal = φ(1@ω)`, both `> ε₀`, plus exact natural row lengths `≤ 7` and `L = 22`).

---

## 2. Resolution of the Initial Counterexample False Alarm

An initial hypothesis was that `t7 = (stem ++ factorRows).take 7` might have rank `(ε₀)^(ε₀) < powerLimit`, which would have yielded a 7-entry row inside `pathBlock` after one `M`-step. Direct Lean `#eval` checks against the repo refuted this:

- `BOGainLimit.compact 1 == (stem ++ factorRows).take 7` evaluates to **`true`** (**Lean-checked**).
- `rawStep (BOGainLimit.compact 1) 0 == some t8` evaluates to **`true`** (**Lean-checked**), where
  ```
  t8 = stem ++ [([0,1,2,3,4,5],3), ([3,4,5,6],1), ([3,4,5,6,7],2), ([3,4,5,6,7,8],3), ([3,4,5,6,7,8,9],3)]
  ```
  has 8 rows and row 8 is a `Shape.V` row of length 7.
- By repo theorems `BOGainLimit.compact_rank 0`, `BOCutSeries.gain_one`, and `candidate_eq_smallVeblenOrdinal` (**Lean-checked**), `HasRankRaw (BOGainLimit.compact 1) smallVeblenOrdinal`, and hence `HasRankRaw t8 smallVeblenOrdinal`.

Thus `t8` is **not** below `powerLimit`; instead, `t8` is the minimal `Shape.Lawful` witness of a 7-entry row, and its exact rank `smallVeblenOrdinal` is the **sharp rank floor** for any `Shape.Lawful` tape containing a 7-entry row.

---

## 3. Complete Hand Proof

### Section 1: `powerLimit < smallVeblenOrdinal` (**Hand proof**)
Let `O` be the ordinal notation type from `LogicUnity.Lanes.AstraA3.Domination`.
1. By `Domination.small_iff`, `Small s ↔ s < Operators.candidate`.
2. Using `sm_one`, `Small.pow`, and `Small.apply_G 0`, `Small (G 0 (ω^ω))` holds (since `1`, `ω`, `ω^ω` are `Small`, and `Small` is closed under `G 0`).
3. Recall `G 0 s = Hier (action 0) (ω^s) s` and `NormalForm.epsilon`: for `0 < a`, `ω ^ (Hier g a s) = Hier g a s`. Hence `Hier (action 0) (ω^(ω^ω)) (ω^ω)` is an `ε`-number above `ω^ω`, and by induction/monotonicity of the `ε`-enumeration (`epsilon_le_hier`), `powerLimit = ε_(ω^ω) ≤ G 0 (ω^ω)`.
4. Since `Small (G 0 (ω^ω))`, `G 0 (ω^ω) < Operators.candidate = BOCutSeries.gain 1 = smallVeblenOrdinal`. Therefore `powerLimit < smallVeblenOrdinal`.

### Section 2: Lawful Step Lemmas and `S_to_N` (**Hand proof**)
Working over `Shape.Lawful` tapes `tape g n` (where `Good g (n+1)` holds from `RoadCrossRootFastShape.lean` / `RoadCrossRootFastMove.lean` / `RoadCrossRootFastTape.lean`):
1. **Explicit step constructors**: Package `Shape.copy_step` (`RoadCrossRootFastTape.lean:357`) and `Shape.round_step` (`RoadCrossRootFastMove.lean:480`) into existential step lemmas (`step_K_ex`, `step_KF_ex`, `step_F_ex`, `step_S_ex`, `step_V_ex`, `round_step_ex`) producing the successor shape `h`, new length `m`, `M (tape g n) = some (tape h m)` (or `Estep a`), and `Good h (m+1)`.
2. **No `.del` on lawful tapes of length `≥ 3` (`tape_case_ne_del`)**: For any lawful tape `tape g n` with `n ≥ 3`, every row `i ≥ 3` has `Shape` label in `{B, R, N, K, F, S, V}`, so its last row never triggers `Raw.case = .del`. Consequently, taking `dropLast` (or any proper prefix `m' < n`) strictly decreases `HasRankRaw` rank whenever `Root (tape g n)` holds (`tape_dropLast_lt`).
3. **`S_to_N` reduction**: By strong induction on `t`, if `g n = .S t z` on a lawful tape `tape g n`, applying `M` (via `step_S_ex`) and taking the appropriate prefix yields a lawful tape ending at `.N z` with rank strictly smaller than (or `≤`) that of `tape g n`.

### Section 3: Monotone Shape-Embedding `Emb` and Rank Monotonicity (**Hand proof**)
Define `Match (φ : ℕ → ℕ) : Shape → Shape → Prop` by:
- `Match φ .B _` and `Match φ .R _` (always true — `B` and `R` carry no stronger constraints),
- `Match φ (.N a) k₂ ↔ k₂ = .N (φ a) ∨ ∃ t, k₂ = .S t (φ a)`,
- `Match φ (.K b) (.K b') ↔ b' = φ b`,
- `Match φ (.F z) (.F z') ↔ z' = φ z`,
- `Match φ (.S t z) (.S t' z') ↔ t' = φ t ∧ z' = φ z`,
- `Match φ .V .V ↔ True` (all other pairs `False`).

Define `Emb g₁ n₁ g₂ n₂` to hold iff `Good g₁ (n₁ + 1)`, `Good g₂ (n₂ + 1)`, `3 ≤ n₁`, and there exists `φ : ℕ → ℕ` such that:
1. **Strict monotonicity on `[3, n₁]`**: `3 ≤ i < j ≤ n₁ → φ i < φ j`,
2. **Bounds**: `3 ≤ φ 3` and `φ n₁ = n₂`,
3. **Label matching**: `∀ i, 3 ≤ i ≤ n₁ → Match φ (g₁ i) (g₂ (φ i))`,
4. **`V`-adjacency**: `∀ i, 3 ≤ i ≤ n₁ → g₁ i = .V → φ (i - 1) = φ i - 1 ∧ φ (i - 2) = φ i - 2`.

**Preservation across raw steps**:
- **`.zero`**: `n₁ = 0` contradicts `3 ≤ n₁` (base case handled cleanly by `0 ≤ β`).
- **`.del`**: Ruled out by `tape_case_ne_del` since `3 ≤ n₁`.
- **`.succ`**: Dropping the last row `n₁` moves `tape g₁ n₁` to `tape g₁ (n₁ - 1)`. Restricting `φ` to `[3, n₁ - 1]` and truncating `tape g₂ n₂` to `tape g₂ (φ (n₁ - 1))` preserves `Emb`, and since `φ (n₁ - 1) < φ n₁ = n₂`, `rank (tape g₂ (φ (n₁ - 1))) < β` by `tape_dropLast_lt`. By IH `α ≤ rank (tape g₂ (φ (n₁ - 1))) < β`, hence `α + 1 ≤ β`.
- **`.trans` (`M`-step)**: Case split on `g₁ n₁`:
  - `g₁ n₁ = .K b`, `.F z`, `.S t z`, or `.V`: By `Match` (and `V`-adjacency for `.V`), `g₂ n₂` has the matching constructor with pointers mapped by `φ`. Both tapes perform the corresponding `copy_step` (`step_K`, `step_KF`, `step_F`, `step_S`, `step_V`), and extending `φ` linearly over the copied suffix (`φ (n₁ + j) = n₂ + (φ (st₁ + j) - φ st₁)`) preserves strict monotonicity, `Match`, and `V`-adjacency.
  - `g₁ n₁ = .N a`: Either `g₂ n₂ = .N (φ a)` (direct matching limit/round step), or `g₂ n₂ = .S t (φ a)`, in which case `S_to_N` first reduces `tape g₂ n₂` to a lawful tape ending at `.N (φ a)` of rank `≤ β`.
- **`.lim` (`Eiter` / `round_step`)**: For every `k : ℕ`, `Emb.step_round` lifts `Emb` through `k` iterations of `Estep` (from `round_step_ex`), extending `φ` across each duplicated block `i ↦ φ (i - d₁) + d₂`. By IH on each `k`-th fundamental sequence term, `α_k ≤ β_k < β`, so `sup_k α_k ≤ β`.

By induction on `HasRankRaw (tape g₁ n₁) α`, this yields **`emb_rank`**:
> If `Emb g₁ n₁ g₂ n₂`, `Root (tape g₁ n₁)`, `Root (tape g₂ n₂)`, `HasRankRaw (tape g₁ n₁) α`, and `HasRankRaw (tape g₂ n₂) β`, then `α ≤ β`.

### Section 4: Embedding `t8` into Any Lawful Tape with a `V` Row (**Hand proof**)
Let `g_t8` be the `Shape` function for `t8` (length `n₁ = 8`), so `tape g_t8 8 = t8`, `Root t8`, and `HasRankRaw t8 (BOCutSeries.gain 1)`.
Suppose `tape g m` is any `Shape.Lawful` tape with `Root (tape g m)` and `g m = .V` (if a `.V` row occurs at an earlier index `m' ≤ m`, first truncate to the prefix `tape g m'`, whose rank is `≤ rank (tape g m)` by `tape_dropLast_lt`).
By `Good g (m + 1)` at a `.V` row, `m = z + 2` where:
- `g (z + 2) = .V`,
- `g (z + 1) = .F z` (or matching lawful predecessor),
- `g z = .S t z` / `g t = .K y` / `g y = .N (pt g y)` / `g (pt g y) = .B` or `.R` (the exact lawful chain mandated by `Good` for `.V`).

Define `φ` on `{3, 4, 5, 6, 7, 8}` by:
`φ(3) = pt g y,  φ(4) = y,  φ(5) = t,  φ(6) = z,  φ(7) = z + 1,  φ(8) = z + 2 = m`.
Then `3 ≤ φ 3 < φ 4 < φ 5 < φ 6 < φ 7 < φ 8 = m`, `Match φ (g_t8 i) (g (φ i))` holds for `3 ≤ i ≤ 8`, and `V`-adjacency holds at `i = 8` (`φ 7 = z + 1 = m - 1`, `φ 6 = z = m - 2`). Hence `Emb g_t8 8 g m` holds.
Applying `emb_rank` gives **`lawful_V_ge_smallVeblenOrdinal`**:
> For every `Shape.Lawful` tape `P` with `Root P` and `HasRankRaw P β`, if `P` contains a row of length `> 6` (equivalently a `Shape.V` row), then `smallVeblenOrdinal ≤ β`.

### Section 5: Exclusion from `TreeIn Q` and Unconditional `third_one_call` (**Hand proof**)
1. **`pathBlock_le_six`**: Suppose `Trial.Hits (pathBlock U) (V, i)`. By repo theorem `pathBlock_ok` (`RoadCrossRootBlockLeaves.lean:86`), `V = U`, `Root (stem ++ U)`, `HasRankRaw (stem ++ U) x` with `x < powerLimit`, and `∃ n, Reaches (family epsStep n) (stem ++ U)`, whence `Shape.cone_lawful` gives `Shape.Lawful (stem ++ U)`. If `U` contained a row of length `> 6`, `lawful_V_ge_smallVeblenOrdinal` would give `smallVeblenOrdinal ≤ x < powerLimit`, contradicting `powerLimit < smallVeblenOrdinal`. Hence `∀ r ∈ U, r.1.length ≤ 6`.
2. **`assembled_le_six`, `expo_le_six`, `smallG_le_six`, `leafG_le_six`, `treeIn_le_six`**: Mirroring the structural lemmas `TR.asm`, `TR.expo`, `TR.small`, `TR.leaf`, `TR.tree`, `TR.stepS`, `TR.word` in `RoadCrossRootThirdCallRows.lean`, every non-`pathBlock` building block (`stem`, `pure`, `src`, `mixed`, `nodeRow`, `epsStep`, `stub`, `readAt`, `pairAt`, `arityPair`, `factorRows`, `rowsTo`, `zr`, `relabel`) produces only rows of length `≤ 6` (preserved by `relabel` since relabeling preserves list length). Together with `pathBlock_le_six`, structural induction yields:
   `TreeIn Q → ∀ r ∈ Q, r.1.length ≤ 6`.
3. **`narrow_call_all` and `third_one_call`**: Plugging `treeIn_le_six` directly into the existing Lean-checked theorems `narrow_call` and `third_of_narrow` (`RoadCrossRootThirdCallRows.lean:413–423`) yields unconditionally:
   - `narrow_call_all`: `Q.length + 3 ≤ 2 * P.length`,
   - `third_one_call`: for `Att (.low f)` with `16 ≤ wN eC f.1` (`L ≥ 22`), `6 + wN eC f.1 + 16 ≤ 3 * P.length`.

---

## 4. Next Steps for Lean Formalization

The partial Lean file `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdCallSeven.lean` currently contains Section 1 (`epsilon_le_hier`, `powerLimit_lt_gain1`, `powerLimit_lt_smallVeblenOrdinal`, lines 1–82, uncompiled). A follow-up session can:
1. Complete Sections 2–5 in `GeminiCrossRootThirdCallSeven.lean` following Section 3 of this memo verbatim.
2. Compile with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdCallSeven.lean`.
3. Verify `#print axioms` contains only `propext`, `Classical.choice`, `Quot.sound` (zero `sorry`, zero `native_decide`) and paste the output into a follow-up addendum.
