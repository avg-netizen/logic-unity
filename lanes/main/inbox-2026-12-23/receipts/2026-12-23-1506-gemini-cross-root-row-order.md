# CROSS-ROOT (Item #18): `gap_rows` Tree Orders on Valid Tapes — Decidable WQO and Rank-Monotonicity Failures on `TreeBase`, `OrdZ`, `OrdP`, and `OrdW`

- **Date:** 2026-12-23
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1506-gemini-cross-root-row-order.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRowOrder.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootRowOrder`)
- **Target:** Item #18 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (Queue target `CROSS-ROOT` in `ROADMAP.md`):
  > *"with `gap_rows` every way to read a tape as a labelled tree gives a decidable well-quasi-order on all valid tapes. On which classes is such a relation monotone for the rank? Known: `liftC` in the chain cones below C; `cov`, `covP`, `covW`, `covL` use descriptions or terms, not the rows. Here: the recursive class first, then OrdZ, OrdP, OrdW; a proof, or a pair of tapes that shows where it fails."*

---

## Summary of Results and Claim Grades

| # | Claim | Grade | Lean Theorem(s) |
|---|---|---|---|
| 1 | Every `gap_rows` tree-reading `(e, l, d, D)` with `Nest.Gr (e P) P.length`, decidable well-ordered edge labels `Λ`, and decidable WQO marks `D` yields a **decidable well-quasi-order** `GapRel e l d D` on all valid tapes. | **Lean-checked** | `gapRel_wqo_valid`, `gapRel_decidable` |
| 2 | The canonical monotone-stack depth `stackDep P` built from `goal P` satisfies `Nest.Gr (stackDep P) P.length` on **every** tape of length `≥ 2`, giving concrete decidable WQOs `StackGapRel` (edge labels `(kind, level)` in `FormKey`) and `StackGapRowRel` (adding `rowLe` row marks) on all valid tapes. | **Lean-checked** | `stackDep_gr`, `stackGapRel_wqo`, `stackGapRowRel_wqo`, `stackGapRel_decidable`, `stackGapRowRel_decidable` |
| 3 | **Recursive class (`TreeBase`) — non-preorder `goal`:** The raw `goal` pointer graph on `TreeBase` does **not** form a preorder tree (`Nest.Gr` / `Nest.Up` fails on `P_cap`), so `gap_rows` cannot be applied directly to raw `goal`-depths on `TreeBase`. | **Lean-checked** | `goal_not_preorder_on_treeBase` |
| 4 | **Recursive class (`TreeBase`) — failure of `StackGapRel` and `StackGapRowRel`:** The 12-row vs 13-row `TreeBase` pair `P_cap` (`capL1`) and `Q_cls` (`clsL1`), both with `NoV`, satisfies `StackGapRowRel P_cap Q_cls` and `StackGapRel P_cap Q_cls`, yet `rank P_cap > rank Q_cls`. | **Lean-checked** | `treeBase_stackGap_not_rank_monotone` |
| 5 | **`OrdZ`, `OrdP`, `OrdW` — Pair A (`P2` vs `P3`, 4 rows, ranks $\omega^\omega > \omega$):** Both in `OrdZ` (hence `OrdP`, `OrdW`), both `NoV`, identical `goal`-tree (`= stackDep`) and identical column lists at every row, with `PlainMore.Embeds P2 P3`, `StackGapRel P2 P3`, `StackGapRowRel P2 P3`, and even `GapRel` with exact column-list equality (`a.1 = b.1`), yet $\omega < \omega^\omega$. | **Lean-checked** | `ordZ_pairA_fails` |
| 6 | **`OrdZ`, `OrdP`, `OrdW` — Pair B (`E4` vs `F4`, 4 rows, finite ranks $2 > 1$):** Both in `OrdZ` (hence `OrdP`, `OrdW`), both `NoV`, identical length, `goal`, `stackDep`, `kind`, `level`, and pointer at every row; **two-way** `PlainMore.Embeds` and `StackGapRel`, **forward** `StackGapRowRel E4 F4` (`rowLe` / column sublist), yet $1 < 2$. | **Lean-checked** | `ordZ_pairB_fails`, `E4_F4_same_local_shape` |
| 7 | **Universal local-failure barrier on `OrdZ`, `OrdP`, `OrdW`:** Any `gap_rows` relation `(e, l, d, D)` whose tree depths agree on `E4, F4`, whose edge labels satisfy `l E4 i ≤ l F4 i` (`i = 3, 4`), and whose row marks satisfy `D (d E4 i) (d F4 i)` (`i = 2, 3, 4`) holds from `E4` to `F4` via `f = id`, hence fails rank monotonicity on `OrdZ`, `OrdP`, and `OrdW`. | **Lean-checked** | `ordZ_pairB_universal_fails` |
| 8 | Whether `PlainMore.Embeds` itself (which follows raw `goal` pointers rather than a `Nest.Gr` preorder tree, so is *not* a `gap_rows` instance on `TreeBase`) is rank-monotone or a WQO on `TreeBase`, and whether some non-`stackDep` purely row-local `Nest.Gr` tree encoding could be rank-monotone on `TreeBase`, remain open. | **Open / Conjecture** | — (0 rank-reversing hits across 100+ tested `TreeBase` pairs for `PlainMore.Embeds`) |

---

## 1. General `gap_rows` Decidable WQO on All Valid Tapes (Lean-checked)

Given a preorder depth assignment `e : Pat → ℕ → ℕ` with `∀ P, 2 ≤ P.length → Nest.Gr (e P) P.length`, edge labels `l : Pat → ℕ → Λ` in a decidable well-order `(Λ, ≤)`, and row marks `d : Pat → ℕ → β` with a decidable WQO `D`, define:
```lean
def GapRel (e : Pat → ℕ → ℕ) (l : Pat → ℕ → Λ) (d : Pat → ℕ → β)
    (D : β → β → Prop) (P Q : Pat) : Prop :=
  2 ≤ P.length ∧ 2 ≤ Q.length ∧
    ∃ f, WqoGord.BMap D (e P) (l P) (d P) P.length (e Q) (l Q) (d Q) Q.length f
```
- **WQO (`gapRel_wqo_valid`):** Immediate from `WqoGord.gap_rows` and `Valid.base_len`.
- **Decidability (`gapRel_decidable`):** `WqoGord.BMap` depends only on `f 2, ..., f P.length ∈ {2, ..., Q.length}` (`exists_bmap_iff_fin`), reducing to a bounded search over `g : Fin (P.length + 1) → Fin (Q.length + 1)` with a kernel-reducible `Decidable` instance (`decBMapFin`).
- **Canonical stack tree (`stackDep`, `stackDep_gr`):** Maintain a monotone stack initialized to `[2]`; for row `r ≥ 3`, pop entries strictly greater than `goal P r` (keeping `2` at the bottom), push `r`, and set `stackDep P r = (rowStack P r).length - 1`. This satisfies `Nest.Gr (stackDep P) P.length` on **all** tapes of length `≥ 2` (and agrees with the `goal`-tree whenever `goal` is already a preorder tree, e.g., on `InCh` and on our 4-row `OrdZ` tapes).
- **Concrete instances:** Using `formLbl P r := ⟨kind P r, level P r⟩` in the lexicographic well-order `FormKey` (matching `PlainMore.FormLe`) gives `StackGapRel` (no marks) and `StackGapRowRel` (with `rowLe` marks, WQO via `rowLe_wqo`), both proved decidable WQOs on all valid tapes.

---

## 2. Failure on the Recursive Class `TreeBase` (Lean-checked)

### 2.1 Raw `goal` is not a preorder tree on `TreeBase` (`goal_not_preorder_on_treeBase`)
Let `L1 := .leaf (Product.advance [([0,1,2,3,4,5], 3)]) 0` (the 3-row leaf of rank $\varepsilon_0$), and define:
- `capL1 := .row .cls L1 .eps (.cap .eps (.cat (.one .eps) (.one .eps)))` → `P_cap := stem ++ capL1.rows` (12 rows).
- `clsL1 := .row .cls L1 .eps (.cat (.one .eps) (.cat (.one .eps) (.one .eps)))` → `Q_cls := stem ++ clsL1.rows` (13 rows).

In `P_cap`, rows 7 and 9 both have `goal = 4` (`goalDep = 3`), and then row 11 (the `.cap` closing) jumps back to `goal = 7` (`goalDep = 4`). Because row 9 (`goalDep = 3`) sits between 7 and 11, `¬ Nest.Up (goalDep P_cap) 7 11`: the `goal` graph is **not** a preorder tree on `TreeBase`, so `gap_rows` cannot be applied directly to raw `goal`-depths.

### 2.2 `StackGapRel` and `StackGapRowRel` fail rank monotonicity on `TreeBase` (`treeBase_stackGap_not_rank_monotone`)
Rows 1–10 of `P_cap` and `Q_cls` are identical. The suffixes are:
- **`P_cap` (12 rows):**
  - Row 11: `([0,1,2,7,11,12], 3)` (`goal=7`, `stackDep=3`, `kind=0, level=1`)
  - Row 12: `([0,1,2,7,12,13], 3)` (`goal=7`, `stackDep=3`, `kind=0, level=1`)
- **`Q_cls` (13 rows):**
  - Row 11: `([3,4,11,12], 1)` (`goal=4`, `stackDep=3`, `kind=1, level=0`)
  - Row 12: `([0,1,2,11,12,13], 3)` (`goal=11`, `stackDep=4`, `kind=0, level=1`)
  - Row 13: `([0,1,2,7,13,14], 3)` (`goal=7`, `stackDep=3`, `kind=0, level=1`)

Both `capL1` and `clsL1` belong to `TreeBase` and have `NoV` (no `kind = 2` rows). The explicit map `g_cap` (`2..10 ↦ 2..10`, `11 ↦ 12`, `12 ↦ 13`) witnesses **both** `StackGapRowRel P_cap Q_cls` (preserving `stackDep` ancestry, GCA, `(kind, level)` gap condition—since `(0,1) ≤ (1,0)` at the intervening row 11—and `rowLe` at every row!) and `StackGapRel P_cap Q_cls`. Yet `cmpG` on their descriptions proves `rank P_cap > rank Q_cls` (`treeBase_cap_gt_cls`).

**Mechanism:** Closing a `.cap` jumps back to an earlier row `7` that has already been popped from the monotone stack by row `9` (`goal = 4 < 7`). The stack tree therefore attaches row 11 as a sibling under row 4, allowing it to embed into the deeper open step at row 12 of `Q_cls` even though `.cap` strictly increases the ordinal rank over three unclosed `.eps` steps.

---

## 3. Failure on `OrdZ`, `OrdP`, and `OrdW` at 4 Rows (Lean-checked)

Since `OrdZ ⊆ OrdP ⊆ OrdW` (`ordZ_to_ordP`, `ordZ_to_ordW`), every counterexample in `OrdZ` simultaneously refutes rank monotonicity on `OrdZ`, `OrdP`, and `OrdW`. On all four tapes below, `goal` **is** a valid `Nest.Gr` preorder tree (`2 → 3 → 4`, depths `0, 1, 2`) and equals `stackDep`, and all four tapes satisfy `NoV`. All ordinal ranks are verified directly by the kernel via `Tool.wide_yes` and `Ot.val`.

### 3.1 Pair A: `P2` (rank $\omega^\omega$) vs `P3` (rank $\omega$) (`ordZ_pairA_fails`)
- `P2 := base ++ [([0,1,2,3,4], 2), ([0,1,2,3,4,5], 2)]` — `OrdZ P2`, `HasRankRaw P2 (ω ^ ω)`.
- `P3 := base ++ [([0,1,2,3,4], 2), ([0,1,2,3,4,5], 3)]` — `OrdZ P3`, `HasRankRaw P3 ω`.

With `f = id`, `P2` and `P3` have the **exact same column lists** at every row (`a.1 = b.1`), the same `goal`/`stackDep` tree, `kind = 0` on rows 3–4, and `level P2 4 = 0 < 1 = level P3 4` (pointer `2 < 3`). Thus `PlainMore.Embeds P2 P3`, `StackGapRel P2 P3`, `StackGapRowRel P2 P3`, and even `GapRel stackDep formLbl rowAt (fun a b => a.1 = b.1) P2 P3` all hold, yet $\omega < \omega^\omega$.
This rules out any `gap_rows` reading on the `goal`/`stack` tree whose edge label is monotone in `level` (or pointer), even under exact column-list equality.

### 3.2 Pair B: `E4` (rank $2$) vs `F4` (rank $1$) (`ordZ_pairB_fails`, `ordZ_pairB_universal_fails`)
- `E4 := base ++ [([0,1,2,3,4], 2), ([3,4,5], 1)]` — `OrdZ E4`, `HasRankRaw E4 2`.
- `F4 := base ++ [([0,1,2,3,4], 2), ([0,3,4,5], 1)]` — `OrdZ F4`, `HasRankRaw F4 1`.

`E4` and `F4` have identical length (`4`), `goal`, `stackDep`, `kind`, `level`, and pointer at **every** row (`E4_F4_same_local_shape`); they differ only in the presence of column `0` in row 4 (`[3,4,5]` vs `[0,3,4,5]`), where adding column `0` *increases* the row under `rowLe` / sublist while *decreasing* the rank from `2` to `1`.
- Concrete failures: `PlainMore.Embeds E4 F4`, `PlainMore.Embeds F4 E4`, `StackGapRel E4 F4`, `StackGapRel F4 E4`, and `StackGapRowRel E4 F4` all hold while $1 < 2$.
- Universal failure (`ordZ_pairB_universal_fails`): **Every** `gap_rows` relation `(e, l, d, D)` whose depths agree on `E4, F4`, whose edge labels satisfy `l E4 i ≤ l F4 i` (`i = 3, 4`), and whose mark relation holds row-wise from `E4` to `F4` satisfies `GapRel e l d D E4 F4` (via `f = id`), hence fails rank monotonicity on `OrdZ`, `OrdP`, and `OrdW`.

---

## 4. Scope and Limitations (Stated Plainly)

1. **What `ordZ_pairB_universal_fails` does and does not exclude:** It rules out *every* `gap_rows` reading on `OrdZ`/`OrdP`/`OrdW` whose tree and labels depend only on `(goal, pointer, kind, level)` (or whose marks are monotone under `rowLe` / column inclusion). It does *not* exclude a degenerate `gap_rows` reading that smuggles global description/term comparisons (such as `covP` or `covW`) into the root mark `d P 2`, nor an ad-hoc column-set WQO that is anti-monotone in column inclusion.
2. **What remains open on `TreeBase`:**
   - `treeBase_stackGap_not_rank_monotone` refutes `StackGapRel` and `StackGapRowRel` (the canonical stack-based `gap_rows` orders), and `goal_not_preorder_on_treeBase` shows raw `goal`-depths do not form a preorder tree (`Nest.Gr`).
   - `PlainMore.Embeds` (which follows raw `goal` pointers directly, hence is *not* a `gap_rows` instance on `TreeBase`) returned `false` on `P_cap` vs `Q_cls` and had 0 rank-reversing hits across 100+ tested `TreeBase` pairs. Whether `PlainMore.Embeds` itself is rank-monotone (or a WQO) on `TreeBase`, and whether any *other* purely row-local `Nest.Gr` tree reading (distinct from `stackDep`) is rank-monotone on `TreeBase`, remain open.

---

## 5. Verification and `#print axioms` Output

Compiled cleanly against the repository as-is with:
```
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRowOrder.lean
```
Zero errors, zero warnings, zero `sorry`, zero `native_decide`. Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.gapRel_wqo_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.gapRel_decidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackDep_gr' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackGapRel_wqo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackGapRowRel_wqo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackGapRel_decidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackGapRowRel_decidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.goal_not_preorder_on_treeBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.treeBase_stackGap_not_rank_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.ordZ_pairA_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.ordZ_pairB_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrder.ordZ_pairB_universal_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
