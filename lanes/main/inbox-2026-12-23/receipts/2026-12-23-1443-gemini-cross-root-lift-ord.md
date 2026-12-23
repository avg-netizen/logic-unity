# CROSS-ROOT (Item #19): Structural Reduction, `Lw` Insufficiency, and `red5` Analysis for `LiftOrd`

- **Date**: 2026-12-23
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1443-gemini-cross-root-lift-ord.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLiftOrd.lean` (`LogicUnity.CrossRepo.GeminiCrossRootLiftOrd`)
- **Target**: `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.LiftOrd` (`RoadCrossRootOpsHighOrd.lean`):
  $$\forall P, Q : \mathrm{Pat},\; \mathrm{InCh}\;P \to \mathrm{InCh}\;Q \to \mathrm{LiftEmb}\;P\;Q \to \mathrm{Dl}\;Q\;P \to \mathrm{Shape.VStep}\;P\;Q.$$
- **Outcome**: **Partial / Structural (full `LiftOrd` remains open).** Full `LiftOrd` was neither proved nor refuted. We deliver Lean-checked structural reductions (`P = X a` prefix reduction and `f = id`-prefix chain theorem), a Lean-checked counterexample proving that `Shape.Lw` alone is strictly too weak to imply `LiftOrd`, and an empirically clean 3-clause opening-`N^` reduction (`red5`) together with the exact remaining obstruction (`ZFAIL`) to lifting `UpMap` through `red5`.

---

## 1. Graded Summary of Claims

| # | Claim | Grade | Scope / Plain Caveat |
|---|-------|-------|----------------------|
| 1 | `inCh_take`: Every prefix `P.take k` (`2 ≤ k ≤ P.length`) of `P ∈ InCh` is reached from `P` and lies in `InCh`. | **Lean-checked** | Unconditional for all `P ∈ InCh`. |
| 2 | `liftOrd_of_prefix_noVInit`: For `P ∈ InCh` with no interior `V` row (`NoVInit P`), `LiftOrd` reduces to pairs `(P, Q)` whose first difference in `Dl Q P` occurs at the final row `P.length` (`DlAtEnd Q P`, i.e. `P = X a`). | **Lean-checked** | Conditional on `NoVInit P` (we did not formalize the `InCh → NoVInit` step-induction in this file, though `RoadCrossRootOpsHighStep` only creates `V` at the top row `b + 2`). |
| 3 | `lw_not_sufficient_for_liftOrd`: `Shape.Lw` alone does not imply `LiftOrd`, witnessed by `pFake = B B R N3 K4 F5 K6 N6 K4 F9` (`Lw`, `¬ InCh`) and `qReal = rootKd[1..11]` (`InCh`), with `LiftEmb pFake qReal`, `Dl qReal pFake`, and `¬ VStep pFake qReal`. | **Lean-checked** | Unconditional refutation of any proof attempting to derive `LiftOrd` from `Lw` alone. |
| 4 | `upMap_id_prefix_chain`: For `DlAtEnd Q P` (`Q ∈ InCh`) and `UpMap` `f` equal to `id` on `[2, P.length - 1]`, we must have `f P.length > P.length`, `pt P P.length < P.length`, and `Chn (kno P P.length) Q (pt P P.length) (f P.length)`. | **Lean-checked** | Applies only to maps `f` that are the identity on the shared prefix `[2, k - 1]`, not arbitrary `UpMap`s. |
| 5 | `isDrop5` / `red5` reduction: Dropping every row `i` (`3 ≤ i < n`) of form `N u` (`g u = K y`) immediately followed by (a) `F u`, (b) `u < pt (i+1) < i`, or (c) `N u` with a child `pt (i+2) = i+1` yields a reduced tree satisfying `Dp`, `Rt`, `SL`, `SU` (for `num > 0`) and strict step/prefix monotonicity `red5(Q) <_{Lx} red5(P)`. | **Conjecture** (with **Lean-checked** predicate `isDrop5` and `rootKd` witnesses `rootKd_drop5_10`, `rootKd_drop5_12`) | Empirically tested on 300,000 `InCh` tapes up to `L = 36` (3 seeds × 100k steps), 133,989 multi-round rule-3 steps (`r = 1, 2, 3`), and 434 `V`-tapes: **0 violations** of `Dp`, `Rt`, `SL`, `SU`, `step_lx`, and `pref_lx`. Not yet proved in Lean. |
| 6 | `ZFAIL` obstruction: `UpMap P Q` does **not** unconditionally induce `UMap (red5 P) (red5 Q)` on arbitrary `P, Q ∈ InCh`. | **Hand proof** (empirically witnessed) | Concrete witness: `P = B B R N3^13` (16 rows, 0 dropped) embeds into `Q = B B R N3 K4 F5 K6 N6 K4 N9 F9 N9 S9,11 N9 S9,13 N9 F9 N9 S9,17 N9` (20 rows, 5 dropped `N9`s → `red5(Q)` has 15 rows < 16). Note that in this witness `Dl P Q` holds, not `Dl Q P`. |
| 7 | Full `LiftOrd` holds on all `InCh` tapes. | **Conjecture** | Remains open. Consistent with `hir.log` (~1.89M tests, `bad 0`) and our `red5` diagnostics, but unproved. |

---

## 2. Why `Lw` Alone Fails (and Why the Naive `LiftL` Laws Fail Above `C`)

Below `coreBound` (`C`), `lift_ord_below` (`RoadCrossRootOpsHighOrd.lean`) proves `LiftOrd` by passing through `Nest.UMap.not_lx` (`RoadCrossRootOpsLiftMap.lean`), which requires four laws on the `(dep, nc)` tree:
- `Dp` (preorder), `Rt` (root law), `SL` (sibling monotonicity), and `SU` (subtree monotonicity for `num > 0`).

Above `C`, `rootKd` introduces rows `N u` whose parent `u` is a `K` row (denoted `N^`), starting at row 10 (`N 9`) before row 11 (`F 9`). As already shown in `RoadCrossRootOpsHighRel.lean` (`base_first`, `base_refs`), `SL` fails at 11 rows and `CoreL`/preorder fails at 13 rows.

To test whether `Shape.Lw` (`Good ∧ JL`, currently the strongest invariant proved for all `InCh` tapes in `RoadCrossRootOpsHighStep.lean`) could suffice for `LiftOrd`, we constructed:
- `pFake = B B R N3 K4 F5 K6 N6 K4 F9` (10 rows; `gFake` replaces `rootKd 10 = N 9` with `F 9`),
- `qReal = B B R N3 K4 F5 K6 N6 K4 N9 F9` (11 rows; `rootKd[1..11] ∈ InCh`).

In `GeminiCrossRootLiftOrd.lean`, `lw_not_sufficient_for_liftOrd` proves:
- `Shape.Lw gFake 10` (`gFake_lw`),
- `InCh qReal` (`qReal_inCh`),
- `LiftEmb pFake qReal` via `f i = if i ≤ 9 then i else 11` (`liftEmb_pFake_qReal`),
- `Dl qReal pFake` (`dl_qReal_pFake`, first difference at row 10: equal depth, `kno (N 9) = (0, 1) < (1, 0) = kno (F 9)`),
- `¬ Shape.VStep pFake qReal` (`not_vstep_pFake_qReal`),
- `¬ InCh pFake` (`not_inCh_pFake`, because every chain base `family epsStep i = tape rootKd (16 + 6 * i)` satisfies `Dl (family epsStep i) pFake`, contradicting `Reaches (family epsStep i) pFake` via `reach_dl` and `Dl.asymm`).

Therefore, any proof of `LiftOrd` must establish an invariant of `InCh` strictly stronger than `Lw`.

---

## 3. Exact Repair of `op.cpp`: The `red5` Reduction and Remaining Gap

Inspecting 198,879 `InCh` tapes (`L = 30`, no `V`) on the original `(dep, num)` tree showed that **every** `Dp`, `SL`, and `SU` (`num > 0`) violation involves an `N^` row (`N u` with `g u = K y`).

The earlier scratch script `op.cpp` dropped `N^` rows followed by `F u` or `pt(i+1) ∈ (u, i)`. That eliminated all `Dp` and `SL` violations, but left tens of thousands of `SU` violations starting at a leaf `N^`—specifically when `17: F 9` in `... 16: N9, 17: F9` steps under rule 4 to `... 16: N9, 17: N9, 18: K17`, leaving the opening `16: N9` followed by a sibling `17: N9` that has a child `18: K17`.

On the other hand, dropping *all* leaf `N^` rows (or all `N^` with `pt(i+1) ≥ u`) breaks `SU` and `step_lx` on stepped `N^` runs like `... K4 N11 N11 N11 N4` (where none of the `N11` rows has a child).

The exact 3-clause rule **`isDrop5` / `red5`** drops `i` (`3 ≤ i < n`, `g i = N u`, `g u = K y`) iff:
1. `g (i + 1) = F u`, or
2. `u < pt g (i + 1) < i`, or
3. `g (i + 1) = N u` and `i + 2 ≤ n` and `pt g (i + 2) = i + 1`.

### Empirical verification of `red5` (C++ harness in `/tmp`, compiled against `su.cpp`/`base.h`)
- **3 seeds × 100,000 steps at `L = 36`** (298,586 non-`V` tapes checked):
  - `Dp` (preorder), `Rt` (root law), `SL` (sibling order), `SU` (`num > 0`): **0 violations**.
  - Strict step monotonicity `red5(Q) <_{Lx} red5(P)`: **0 failures**.
  - Strict prefix monotonicity `red5(P.take(n-1)) <_{Lx} red5(P)`: **0 failures**.
- **Multi-round rule 3 (`r = 1, 2, 3`) and `V`-tapes (`L = 24`, 100,000 steps)**:
  - 133,989 rule-3 steps (`r = 1, 2, 3`): **0 failures** of `red5(Q) <_{Lx} red5(P)`.
  - 434 `V`-tapes: **0 violations** of `Dp`.

### Exact remaining gap to prove full `LiftOrd`
Two non-trivial pieces remain open:
1. **Step-invariance of `red5` on `InCh`**: Proving `Dp`, `Rt`, `SL`, `SU`, and `step_lx` for `red5` across all `rawStep` cases on `InCh` (roughly analogous in scale to the ~4,400-line `Nest*` + `Lift*` stack for `lift_ord_below`).
2. **Bypassing `ZFAIL` for `DlAtEnd Q P`**: Because `UpMap P Q` does not unconditionally induce `UMap (red5 P) (red5 Q)` (witnessed by `P = B B R N3^13` into `Q` with 5 dropped `N9`s), one cannot naively factor `UpMap` through `red5`. Instead, one must either (a) show that when `DlAtEnd Q P` holds (`P = X a`, so `P` and `Q` agree on `1 .. k-1`), an `UpMap` `f : P → Q` still induces a `UMap (red5 P) (red5 Q)` (or fails at the first collision), or (b) adapt the `UMap.not_lx` induction directly to `(P, Q)` with `isDrop5`-marked opening `N^` rows.

---

## 4. Lean Verification and `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLiftOrd.lean
```

Exact output (exit status 0, zero warnings, zero `sorry`, zero `native_decide`):
```text
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.inCh_take' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.liftOrd_of_prefix_noVInit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.lw_not_sufficient_for_liftOrd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.upMap_id_prefix_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.rootKd_drop5_10' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.rootKd_drop5_12' depends on axioms: [propext, Quot.sound]
```
