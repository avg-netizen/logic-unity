# CROSS-ROOT: Full Recursive Elimination of `ptr`, `nst`, and `hi` (`AllPlain`)

- **Date:** 2026-12-22 23:55 CST
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2346-gemini-cross-root-all-plain.md`
- **Deliverable Lean file:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootAllPlain.lean` (`LogicUnity.CrossRepo.GeminiCrossRootAllPlain`)
- **Base repo HEAD:** `d052ba4` (`RoadCrossRootSamePlain.lean`)
- **Roadmap lane:** Queue — `CROSS-ROOT` (components 3, 4, 6)

## Motivation & Summary

`RoadCrossRootSamePlain.lean` (`d052ba4`) proved `plain_row`: for a described base `B` and a closed or shut `FineW` word `e`, there is a described tree whose *last word* `e'` avoids `Wd.ptr`, `Wd.nst`, and `Wd.hi`, while leaving words inside the base `B`, inscribed steps `Sp.ins i p q`, letters `Wd.put s X`, and `Tr.big` witnesses untouched.

This note closes that recursive gap by:
1. Proving **exact `Desc` uniqueness** (`desc_eq_of_rank_eq`, `desc_eq_of_rows_eq`): two valid descriptions of equal rank are identical, so two described trees with the same raw tape `rows` have the **exact same `desc`** (not merely the same `rank`). This is the key ingredient that lets recursive rewrites of `p, q` inside `Sp.ins i p q` and `X` inside `Wd.put s X` preserve `Sp.key`, `Wd.inc`, `Wd.FineW`, and `Tr.desc` identically.
2. Defining **full recursive plainness** (`TrAllPlain`, `SpAllPlain`, `WdAllPlain`): zero occurrences of `Wd.ptr`, `Wd.nst`, or `Wd.hi` anywhere in the tree at any nesting depth (base, inscribed steps, letters, `big` witnesses, and words).
3. Upgrading `plain_top` / `plain_same` / `plain_mark` / `plain_amount` / `plain_row` to preserve `AllPlain` everywhere (`allPlain_top`, `allPlain_amount`, `allPlain_row_from_sub`).
4. Proving **full recursive elimination** (`allPlain_of_plainable`) for every described `TrPlainable` tree, preserving both exact `rows` and exact `desc`, together with closure of `TrAllPlain` under arbitrary closed/shut `FineW` rows over `TrPlainable` bases (`allPlain_row`).

## Graded Claims

1. **`[Lean-checked]` Exact `Desc` uniqueness (`desc_eq_of_rank_eq`, `desc_eq_of_rows_eq`).**
   For any `D E : Desc`, if `D.Ok`, `E.Ok`, and `D.rank = E.rank`, then `D = E`. Consequently, for any `t t' : Tr` with `t.rows = t'.rows`, `t.desc = some D`, and `t'.desc = some E`, we have `D = E`.
2. **`[Lean-checked]` Full recursive `AllPlain` upgrade of `plain_top` and `plain_row` (`allPlain_top`, `allPlain_same`, `allPlain_mark`, `allPlain_amount`, `allPlain_row_from_sub`).**
   Whenever `e : Wd` is plain, small over `D`, and has `WdSubAllPlain e` (all leaf steps and letter trees are `AllPlain`), `allPlain_top` produces `e'` and its largest step `s` with `Top D e e' s k c`, `WdAllPlain e'`, and `SpAllPlain s`. Consequently, `allPlain_row_from_sub` produces a completely `TrAllPlain` tree (including any `Tr.big` witness `X` selected by `max_exists`).
3. **`[Lean-checked]` Full recursive elimination across `Tr`, `Sp`, and `Wd` (`allPlain_of_plainable`, `allPlain_sp_of_plainable`, `subAllPlain_of_fineW`, `allPlain_wd_of_plain`).**
   Every described `TrPlainable` tree `t` (`t.desc = some D`) has a `TrAllPlain` tree `t'` with `t'.rows = t.rows` and `t'.desc = some D`. Here `TrPlainable` holds for all `.leaf`, `.src`, `.stub`, `.big` (with `w.FineW` or already-plain `w`), and `.row o U s w` where either `(o ≠ .opn ∨ w.shut = true) ∧ w.FineW` or `w.Plain` (recursively through bases, inscribed steps, and letters). Every `TrAllPlain` tree is unconditionally `TrPlainable` (`trAllPlain_plainable`).
4. **`[Lean-checked]` Recursive closure (`allPlain_row`).**
   Over any described `TrPlainable` base `B` (not assumed `TrAllPlain`), any closed or shut `FineW` word `e` with `WdSubPlainable e` yields a `TrAllPlain` described tree with `t.rows = opRows o B.rows (e.den (slot B.rows))`.
5. **`[Lean-checked]` Concrete nested example (`nestedPtrTree_not_allPlain`, `nestedPtrTree_desc_isSome`, `nestedPtrTree_plainable`, `nestedPtrTree_allPlain`).**
   `nestedPtrTree := .row .cls (.row .cls sd .eps ptrWord) .eps ptrWord` contains `Wd.ptr` in both the base and the last word (`¬ TrAllPlain nestedPtrTree`), has `nestedPtrTree.desc.isSome = true` (checked by `decide +kernel`), and `nestedPtrTree_allPlain` produces a `TrAllPlain` tree with identical `rows` and `desc`.

## Plain Statement of Scope & Limitations

- **What `TrPlainable` does NOT cover (honest boundary):**
  `allPlain_of_plainable` does **not** eliminate `ptr`/`nst`/`hi` from an arbitrary described tree `t` without `TrPlainable`. Two specific edges are excluded:
  1. **Non-`FineW` absorbed steps:** `Tr.desc` (`finish`) only checks `fineB` on the outermost step `s` of a row, not on lower steps absorbed to `[]` inside `w`. `plain_top` / `allPlain_top` rely on `w.FineW` so every absorbed step is small over `max(D, w.trees)`.
  2. **Open non-shut rows `.row .opn U s w` containing `nst`/`hi` with an unbounded letter (`[hand]`):** `Tr.desc` for `.big .opn` requires `w.shut = true`, so an open non-shut `.row .opn U s (.cat a b)` cannot fall back to `.big` when `w` contains a letter `X` with `X.rank > D_U.rank`. Because `under D_U u v w` allows `w < u` or `w < v` even when `w > D_U`, a nested `nst`/`hi` inside an open `.cat` can succeed under a high step `k1` via `under D_U u1 v1 X` while its rewritten inner `.cap s_inner (.cat y z)` has no valid mark `s_inner` over `D_U` (too high gives empty sum; too low fails `under`). Thus eliminating `ptr`/`nst`/`hi` from arbitrary open non-shut `.row .opn` trees without `Bounds D_U w.trees` is genuinely obstructed at the current `Tr.desc` syntax unless `.big .opn` is relaxed or `w.Plain` / `Bounds D_U w.trees` holds.
- **Non-constructive witnesses:** `allPlain_of_plainable` is existential (using `max_exists` and `allPlain_top`), not a computable normalizer function `Tr → Tr`.

## Verification & `#print axioms`

Compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootAllPlain.lean` (exit 0, zero errors, zero warnings, no `sorry`, no `native_decide`).

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiCrossRootAllPlain.desc_eq_of_rank_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootAllPlain.desc_eq_of_rows_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootAllPlain.allPlain_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootAllPlain.allPlain_amount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootAllPlain.allPlain_row_from_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootAllPlain.allPlain_of_plainable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootAllPlain.allPlain_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootAllPlain.nestedPtrTree_allPlain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
