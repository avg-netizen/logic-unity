# Row 18: `covE` and `covA` disagree on `OrdA`

**Date**: 2026-12-25  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0721-gemini-cove-cova-disagree.md`  
**Lean module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootCovECovADisagree.lean` (`LogicUnity.CrossRepo.GeminiCrossRootCovECovADisagree`)

## Main Lean statements [Lean]

```lean
theorem covE_ne_covA_on_ordA :
    ∃ (P Q : Pat) (p : OrdA P) (q : OrdA Q),
      covA P Q p q = true ∧ covE P Q (ordA_ordE p) (ordA_ordE q) = false

theorem not_covE_eq_covA_on_ordA :
    ¬ ∀ (P Q : Pat) (p : OrdA P) (q : OrdA Q),
        covE P Q (ordA_ordE p) (ordA_ordE q) = covA P Q p q

theorem not_covA_imp_covE_on_ordA :
    ¬ ∀ (P Q : Pat) (p : OrdA P) (q : OrdA Q),
        covA P Q p q = true → covE P Q (ordA_ordE p) (ordA_ordE q) = true
```

All hypotheses are shown above (none omitted); concrete witnesses are `P1` (7 rows) and `P3` (9 rows) with `p1_ordA : OrdA P1`, `p3_ordA : OrdA P3`, `covA_p1_p3 : covA P1 P3 p1_ordA p3_ordA = true`, `covE_p1_p3 : covE P1 P3 (ordA_ordE p1_ordA) (ordA_ordE p3_ordA) = false`, and `treeE_p3_not_leaf : ∀ a, treeE P3 (ordA_ordE p3_ordA) ≠ .leaf a` [Lean].

**Scope verdict**: This settles Row 18 (`lanes/main/agents-2026-12-23/cove-computable/NOTE.md` §Missing #1, §2) completely in the negative: `covE` and `covA` do **not** agree on all pairs of tapes in `OrdA`, and even `covA → covE` fails on `OrdA` [Lean].

## What is still open

1. **Converse direction on `OrdA`**: Does `covE P Q (ordA_ordE p) (ordA_ordE q) = true → covA P Q p q = true` hold for all `P, Q ∈ OrdA`? Not settled here [conj].
2. **Exact agreement boundary**: `RoadCrossRootWqoECompAgree.lean` proves `covE = covA` on `OrdA` tapes where `prsE` finds no parse before `parseA` (including `ordA` tapes parsed at budget `≤ 3`, chain cones, and `BlkA`) [source]. Here `P3` has `parseA` budget 5 and `prsE` budget 5; whether budget 4 already admits a divergence on `OrdA` is open [conj].
3. **Full valid-tape WQO**: Extending a computable rank-monotone WQO beyond `OrdE` to all valid tapes remains open [source].

## `#print axioms` output [Lean]

```text
'LogicUnity.CrossRepo.GeminiCrossRootCovECovADisagree.covA_p1_p3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCovECovADisagree.covE_p1_p3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCovECovADisagree.treeE_p3_not_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCovECovADisagree.covE_ne_covA_on_ordA' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCovECovADisagree.not_covE_eq_covA_on_ordA' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCovECovADisagree.not_covA_imp_covE_on_ordA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Mechanism & counterexample construction

- Let `U1 := [([0,1,2,3,4,5],3), ([0,1,2,3,5,6],3), ([4,5,6,7],1)]`, `P0 := stem ++ U1` (6 rows), and `omStep P := omegaPointer (P.drop 2)` [Lean].
- `Compose.childOf P0 = some Q0` where `Q0` is a 3-row `BlkA` block over `stem`, so `P0 ∈ OrdA` via `JointInput.back` + `JointInput.extra` [Lean]. Applying `JointInput.times` three times yields `P1 := omStep P0` (7 rows), `P2 := omStep P1` (8 rows), and `P3 := omStep P2` (9 rows) in `OrdA` [Lean].
- **Why `covA P1 P3 = true`**: `parseA` peels off each `omegaPointer` at cost 1 per step, first succeeding on `P0` at budget 2 (`a0`), `P1` at budget 3 (`.times a0`), and `P3` at budget 5 (`.times (.times (.times a0))`). Since `ATree.le (.times a0) (.times³ a0) = true`, `covA P1 P3 = true` [Lean].
- **Why `covE P1 P3 = false`**: By `prsE_of`, the leaf parse `.leaf (treeA P3)` only appears at budget 6 [source]. However, the 3-step `omegaPointer` suffix appended to `P0` is a shifted `BlkA` block (`relabel 0 3` of 3 copies of `oneRow`), which `overE` / `rdCut` reads at constant budget 4 in `rd`, so `prsE 5 P3` succeeds at budget 5 as a non-leaf `.app` term (`treeE_p3_not_leaf`) [Lean][hand]. Meanwhile `treeE P1 = .leaf (treeA P1)` appears at budget 4, and `tl Lf.le (.leaf (treeA P1)) (treeE P3) = false` [Lean].
- **Infinite family**: The same constant-budget `rdCut` shortcut holds for `P_m := omStep^[m] P0` for every `m ≥ 3` (checked by `#eval` for `(P2, P3)` as well: `covAL 6 P2 P3 = some true`, `covEL 6 P2 P3 = some false`) [hand][computation].
