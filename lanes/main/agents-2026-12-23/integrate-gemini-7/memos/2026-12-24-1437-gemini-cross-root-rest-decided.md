# CROSS-ROOT: `RestDecided` — Mathlib-Computable Decision Procedure for `RestK` and `OrdR` (Row 14)

- **Date:** 2026-12-24
- **Target:** `BLOCKED-OPUS56.md` Row 14 (`CROSS-ROOT`: deciding the limit clauses over chain bases `RestK`) and the open statement `RoadCrossRoot.Open.RestDecided` in `RoadCrossRootMainOpen.lean` (Queue target `CROSS-ROOT` in `ROADMAP.md`).
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1437-gemini-cross-root-rest-decided.md`
- **Deliverable module:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRestDecided.lean` (`LogicUnity.CrossRepo.GeminiCrossRootRestDecided`, 3,181 lines)
- **Status:** **RESOLVED [Lean-checked]** — `RoadCrossRoot.Open.RestDecided` is proved unconditionally in Lean with zero `sorry`, zero `native_decide`, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`.

## 1. Main Results (all Lean-checked)

All theorems below are in namespace `LogicUnity.CrossRepo.GeminiCrossRootRestDecided`:

1. **`restKB : Pat → Bool`** and **`c_restKB : Computable restKB`** `[Lean-checked]`: a total Boolean predicate on all tapes `Pat` proved `Computable` in Mathlib's sense.
2. **`restKB_iff (P : Pat) : restKB P = true ↔ RestK P`** `[Lean-checked]`: exact equivalence for *every* tape `P : Pat` (no `Valid P` or `Ranked P` hypothesis needed).
3. **`restK_computable : ComputablePred RestK`** `[Lean-checked]`: `RestK` is a Mathlib-computable predicate on `Pat`.
4. **`restDecided : Open.RestDecided`** `[Lean-checked]`: proves the exact open statement `RoadCrossRoot.Open.RestDecided` from `RoadCrossRootMainOpen.lean`:
   ```lean
   ∃ f : Pat → Bool, Computable f ∧ ∀ P, True → Valid P → Ranked P → (f P = true ↔ RestK P)
   ```
5. **`leafR : Pat → Bool`**, **`c_leafR : Computable leafR`**, **`clsR_iff (P : Pat) : Cls leafR P ↔ OrdR P`**, and **`ordR_test`** `[Lean-checked]`:
   ```lean
   ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧
     ∀ P, ∀ b ∈ f P, b = true ↔ OrdR P
   ```
   A single partial recursive (`Partrec`) test that halts on every valid ranked tape and decides membership in `OrdR`.

## 2. How It Was Built & What Was Repaired

This module completes the unfinished 3,193-line draft `processed/not-filed-2026-12-24/GeminiCrossRootRestComp.lean` (analyzed in `lanes/main/agents-2026-12-23/rest-computable/NOTE.md`). The draft already contained the full Mathlib computability proof:
- **Section A:** `Primcodable (SegE Unit)`, `Primcodable (SegE ι)` for `[Full ι]`, and `@[rcomp]`/`@[rcomb]` lemmas for all segment/source/fuel helpers.
- **Section B:** `findOpt` + `findOpt_comp` (via `search_comp`) giving total computable `CompositeInput` testing, canonical `CutAddr` naming, and rank comparison on `CompositeInput` tapes.
- **Section C:** Computable Boolean predicates for all 18 non-twin-limit clauses (`selfClosingB`, `indexClosingB`, `readerClosingB`, `exprClosingB`, `sameGB`, `wordGB`, `epsGB`, `innerGB`, `epsCB`, `innerCB`, `fixGB`, `allWB`, `innerWB`, `chainInB`, `readInB`, etc.).
- **Section D:** Inlined `t`-elimination, `limBase p m` layer-exit upper bound, and computable `(m, k)` bounding for `ClosingG`, `ExprG`, and `IndexG` (matching the mathematics of `GeminiCrossRootRestDecide3`).
- **Section E:** Computable `mBoundOpt`, `kBoundOpt`, `validMKB`, `existsMKB`, `closingGB`, `exprGB`, `indexGB`, `twiceClosingB`, `covered13B`, `restKB`, `restDecided`, and `ordR_test`.

The draft failed to build on 7 errors at two sites (`compositeInput_to_ordK` and `clsR_iff`), both caused by referencing `JointInput` (from `RoadCrossRoot.Joint`) instead of `Cls` / `cls_joint` (from `RoadCrossRootLeafCls` / `RoadCrossRootLeafJoin`):
1. **`compositeInput_to_ordK`**: replaced the broken `JointInput` reference with direct induction on `hc : Cls compLeaf P := compositeInput_iff_cls.mp h` (clearing `h` before `induction hc`) into `Cls leafK P` via `compLeaf_iff` and `leafK_iff`, followed by `cls_iff.mp`.
2. **`clsR_iff`**: removed the broken `jointInput_bind` helper and proved `Cls leafR P ↔ OrdR P` directly in three lines via `cls_joint`, `leafK_iff`, and `restKB_iff` (the same pattern as `RoadCrossRootLeafJoin.decOrdR`).

## 3. Honest Scope & Caveats

- **What this closes:** Row 14 of `BLOCKED-OPUS56.md` and `RoadCrossRoot.Open.RestDecided` in `RoadCrossRootMainOpen.lean`, plus a `Partrec` membership test for `OrdR` on valid ranked tapes (`ordR_test`).
- **What this does *not* close:** As noted in `lanes/main/agents-2026-12-23/rest-computable/NOTE.md`, `RestDecided` gives nothing directly for `NamesC`, `NamesA`, or `MainQuestion` (none of those statements depend on deciding `RestK`, and `nameR` already answers on `OrdR` at ranks below `H` without deciding `RestK`).
- **Lean runtime vs. Mathlib `Computable`:** `restKB` is declared `noncomputable` in Lean because `findOpt` uses `Nat.find` inside a `dif` for totalization on `CompositeInput` tapes, while proving Mathlib's `Computable restKB` (recursive/Turing-computable, which is what `Open.RestDecided` requires). For an executable Lean `DecidablePred RestK`, see `GeminiCrossRootRestDecide3.decRestK`.

## 4. Verification & `#print axioms`

Compiled cleanly against the current repo with:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRestDecided.lean
```
Exit code: `0` (0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`).

Exact `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiCrossRootRestDecided.c_restKB' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecided.restKB_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecided.restK_computable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecided.restDecided' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecided.ordR_test' depends on axioms: [propext, Classical.choice, Quot.sound]
```
