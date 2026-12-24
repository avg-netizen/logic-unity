## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CROSS-ROOT: Constructive Walk-Name Compiler for Low-Part Closings and Nested Low-Part Steps (`low-part-names`)

- **Date:** 2026-12-23 (20:20 CST)
- **Target:** Item #9 (`low-part-names`, `claims/2026-12-22-2035-claude-opus56-low-part-names.md`) of `lanes/main/BLOCKED-OPUS56.md`; Queue target `CROSS-ROOT` in `ROADMAP.md` (components 3, 4, 6).
- **Lean Deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLowPartNames.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootLowPartNames`, 770 lines, compiles cleanly with `EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`).
- **Claim File:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-2009-gemini-cross-root-low-part-names.md` (`Status: DONE`).

---

## 1. Summary of Results

Previously, `GeminiCrossRootNonExprParts.lean` built the one-level non-expression-part descriptor `PDesc` and walk-name compiler `nameP`, but two restrictions remained:
1. `partName_hits` and `PDesc.Nameable` required `coreBound ≤ Dp.rank` solely to invoke `RoadCrossRootWalkCompile.choose_specR`. As a result, `witnessLowPos` (`Dp = .low 0 < C`, `Dq = pureD .seed = C`, `k = 0`) had `witnessLowPos_ok` and `witnessLowPos_outside`, but **no** constructive walk-naming theorem (`witnessLowPos_named`).
2. `PDesc` required `PartsGeCore Dp Dq` (`coreBound ≤ Dp.rank ∨ coreBound ≤ Dq.rank`), excluding both-low-part closings (`Dp.rank < C ∧ Dq.rank < C`) over a base `U` of rank `≥ C`, as well as nested low-part steps (depth `≥ 2`).

This deliverable removes both restrictions for all ranks above `coreBound` (`C`):

| Claim | Grade | Lean Theorem(s) |
|---|---|---|
| `chooseBaseR` succeeds for arbitrary `(a, b)` — including `a < C` — whenever `C < y`, via `core_diag` at `factorRows`. | **Lean-checked** | `choose_specR_any` |
| Every `PDesc.part` with `Ok` has `C < rank`, and `partName` / `nameP` compiles every stage-compatible `PDesc` (without `C ≤ Dp.rank`) soundly to `denotesE epsStep` with `Some'` totality (zero `Far` gap). | **Lean-checked** | `part_gt_core`, `partName_hits_any`, `nameP_sound_full`, `nameP_total_full` |
| The previously uncompiled witness `witnessLowPos` (`Dp = .low 0 < C`, `Dq = C`) is constructively named by `nameP`. | **Lean-checked** | `witnessLowPos_named` |
| When both `Dp, Dq < C`, `C` is fixed by `sectionAfter (stage εF k) Dp.rank Dq.rank`, and `idxBothLowD` extracts a valid `IdxK` index `≥ C` for any described base `D` with `C ≤ D.rank`, giving an exact rank law and `Block` theorem for closing/interior words (`o ≠ .opn`). | **Lean-checked** | `core_section_fixed`, `offset_congr_ge_core`, `offset_lead_bothLow`, `idxBothLow_spec`, `idxBothLowD_spec`, `bothLow_rank_law`, `bothLow_word_row` |
| Nested low-part descriptors `LDesc` (arbitrary depth of `.part` with `Dp < C`, `Dq < C`, both `< C`, or nested `.part`s, whenever `C < rank`) compile via `lowBlock` / `nameL` to `denotesE epsStep` with `Some'` totality (zero `Far` gap). | **Lean-checked** | `lowBlock_hits`, `lowName_hits`, `nameL_sound`, `nameL_total` |
| Unified closing-row naming: for **any** `Gen.Reads U D` (`C ≤ D.rank`) and **any** `Gen.Reads P Dp`, `Gen.Reads Q Dq` (`FineDesc k Dp`, `FineDesc k Dq`) — covering `Dp < C`, `Dq < C`, both `< C`, and `≥ C` uniformly — the closing row `opRows .cls U (Wrd.one.den (inscribe (atBlock P) Q (lifted epsStep k)) (slot U))` is constructively named by `nameL`. | **Lean-checked** | `lowPart_closing_named` |
| Concrete both-low witness (`Dp = Dq = .low 0 < C`, base `factorRows` of rank `C`, `J = C + ω`) is the exact block of `opRows .cls factorRows ...`, lies strictly outside `Gen.Reads`/`Gen.Desc` (`small_parts_outside`), and is constructively named by `nameL`. | **Lean-checked** | `witnessBothLow_ok`, `witnessBothLow_block`, `witnessBothLow_outside`, `witnessBothLow_named` |
| Concrete depth-2 nested low-part witness (`Dp = .low 0 < C`, `Dq = witnessBothLow > C`, `J = ω`) is valid and constructively named by `nameL`. | **Lean-checked** | `witnessNestedLow_ok`, `witnessNestedLow_named` |

---

## 2. Core Mathematical Mechanism

1. **Removing `C ≤ Dp.rank` (`choose_specR_any`):**
   `RoadCrossRoot.Calc.from_axis` requires only `(∀ r : a < z, Diag a F z = z)` — not `C ≤ a`. When `z = coreBound` (`factorRows`), `GeminiCrossRootLowPartTerms.core_diag` proves `Diag a (stage εF i) coreBound = coreBound` for every `a < coreBound`. Hence `factorRows` is a valid `Origin` for **any** `(a, b)` whenever `coreBound < y`. Since `History.bounds`, `History.move`, `Logged`, and `run_moveR` require only `coreBound ≤ z`, `0 < b` (`1 < b` for `run_moveR`), and `a, b, x, coreBound < y`, the entire walk-compilation pipeline works verbatim for `a < C` and `b < C`.

2. **Both-low index extraction (`idxBothLow` / `idxBothLowD`):**
   When `a < C` and `b < C`, `core_section_fixed` shows `sectionAfter (stage εF k) a b C = C` (via `sectionAfter_cmp_of_diag` and `core_diag`). Therefore `offset (sectionAfter (stage εF k) a b)` on ordinals `≥ C` depends only on membership of `sectionAfter (stage εF k) a b c` for `c ≥ C` (`offset_congr_ge_core`). For any `Expr` `w`:
   - `w = .seed`: `offset` is `C` (`[(some .seed, 0)]`).
   - `w = .move i u v s` with `k ≤ i`: `Diag a (stage εF k) (headVal ...) = headVal ...` and `b < headVal ...`, so `diag_index` yields `IdxK.self` with `[(some w, 0)]`.
   - `w = .move i u v s` with `i < k`: `i < k` forces `lower_fixed` against `sectionAfter (stage εF k) a b c` for all `c ≥ C`, reducing `offset` to `topE u v s` by well-founded recursion on `w.wt`.
   Moreover, `coreBound ≤ cnfVal εF (idxBothLowD k D)` always holds, so adding any positive non-empty `d` gives `C < cnfVal εF J` and hence `C < sectionAfter (stage εF k) a b (cnfVal εF J)`, automatically supplying the `coreBound < y` condition needed by `choose_specR_any`.

3. **Nested `LDesc` compilation (`lowBlock` / `nameL`):**
   Replacing the non-recursive `PDesc` with the inductive `LDesc` (`.base (D : GDesc) | .part (k : ℕ) (Dp Dq : LDesc) (J : Cnf)`) and stage-compatibility `LFine` (`LFine k (.base D) := FineDesc k D`, `LFine k (.part j _ _ _) := k ≤ j`), `lowBlock_hits` proves by structural induction that every `L.Ok` builds a `Here` block and `History` in `ceilingRows epsStep n` (for `L.last ≤ n`), using `History.move` and `History.weaken`.

---

## 3. Limitations & Scope (Where This Result Is Weaker Than It Looks)

1. **Base rank and target rank must stay `≥ C` / `> C`:**
   `lowPart_closing_named` requires `coreBound ≤ D.rank` for the base `U`, and `LDesc.Ok` requires `coreBound < rank` for every `.part` node (needed so `choose_specR_any` can start from `factorRows` of rank `C`). Closings over a low base `U < C` with both parts `< C` stay strictly below `C` (`GeminiCrossRootLowPartTerms.core_point`) and are not handled by `chooseBaseR` / `LDesc` (they fall in the `< C` regime handled directly by low tapes / `LTm` rather than `factorRows`-anchored `Origin`s).
2. **Epsilon-rank `GDesc` parts only (not general `LTm` powers `ω^e`):**
   `lowPart_closing_named` takes `Gen.Reads P Dp` and `Gen.Reads Q Dq`, so `P` and `Q` have epsilon ranks (`ε_ α`, either `< C` or `≥ C`). Non-epsilon low terms `ω^e` (`e` not an epsilon number) from `GeminiCrossRootLowPartTerms.LTm` are not yet wired into `lowBlock`.
3. **Constructive Lean function vs. Mathlib `Partrec`:**
   `nameL : ℕ → LDesc → Option CutAddr` is a constructive, computable Lean function with `Some'` totality (zero `Far` gap), matching the exact interface of `GeminiCrossRootNonExprParts.nameP` and `RoadCrossRootMainOpen`. A formal Mathlib `Partrec` proof on a Gödel-numbered `ℕ` encoding of `LDesc` is not included here.
4. **No decidable comparison `cmpL` on nested `LDesc`:**
   This file delivers walk-name compilation and rank laws for `LDesc`, not a total decidable order `cmpL : LDesc → LDesc → Ordering` (which would extend `GeminiCrossRootNonExprParts.cmpP` to nested `.part`s and `BothLow` steps).
5. **Open steps (`o = .opn`):**
   `bothLow_word_row` requires `o ≠ .opn`, and `lowPart_closing_named` is stated for closing rows (`o = .cls`, `Wrd.one`); arbitrary closing/interior words with `Fine k` increment `c` follow by the same `bothLow_word_row` + `nonExpr_word_row` pattern.

---

## 4. Verification & `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLowPartNames.lean; echo "EXIT=$?"
```

Exact output:
```text
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.choose_specR_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.partName_hits_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.nameP_sound_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.nameP_total_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessLowPos_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.bothLow_rank_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.bothLow_word_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.lowBlock_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.nameL_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.nameL_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.lowPart_closing_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessBothLow_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessBothLow_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessBothLow_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessBothLow_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessNestedLow_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessNestedLow_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
```
