# Round O5 — Push `N` and `r KPRoot ≤ gain 2` Against `Λ 2 0`, `towerMinimum 2`, and `howardThreshold` (BHO)

Read `lean/LogicUnity/CrossRepo/O4Gain2PinN.lean`, `lean/LogicUnity/CrossRepo/O4Gain2OpAction.lean`, `lean/LogicUnity/CrossRepo/LevelReachOps.lean`, `lean/LogicUnity/CrossRepo/Gain2Level2.lean`, `lean/LogicUnity/CrossRepo/Gain2Level2Upper.lean`, `lean/LogicUnity/CrossRepo/Gain2ClosedTypes.lean`, and `lean/LogicUnity/CrossRepo/Gain2CalibNest.lean` (plus `Howard.lean` / wherever `towerMinimum` and `howardThreshold` are defined).

Note: `O1Gain2PrefixAction`, `O2Gain2Simulation`, `O3Gain2KidsAction`, `O3Gain2Bound`, `O4Gain2PinN`, and `O4Gain2OpAction` (plus all host `LogicUnity` `.olean`s) are **already pre-seeded** in your `olean_cache` — you can `import LogicUnity.CrossRepo.O4Gain2OpAction` directly!

## Landmark achieved in Round O4 (both Lean-checked, standard axioms)
- **`O4Gain2PinN`:** Proved **`nextType (Λ 1) 0 ≤ W 1 < N < N^(ω^ω) ≤ r KPRoot ≤ gain 2`** unconditionally! (Also `D ω f0 0 < nextType (Λ 1) 0 < N` and `¬ Invariant (D ω f0 0)`.)
- **`O4Gain2OpAction`:** Built the compositional item lower-reading semantics `Read : Items → O → Prop` with `Read.sound`, `Read.node`, `read_evq`, `read_N` (`Read (iterLx (n+1)) N`), `Read.unit0`, and `Read.unitLeaf` (`Read i x → Read (.unit i (.node .nil .nil)) (nextEps x)`).

## Your task for Round O5 (General laws proved in Lean — zero enumeration)

Attack the decisive calibration question for `gain 2` on TWO fronts:

1. **Part 1 — How high does `N` itself climb in `LevelReachOps` (`lean/LogicUnity/CrossRepo/O5Gain2Level2.lean`)?**
   - In `O4Gain2PinN`, `rebase` showed `W 1` is already `ClosedOver (Λ 1)`, giving `nextType (Λ 1) 0 ≤ W 1 < N` using ONLY `K = 1`!
   - Now iterate `rebase` across **`K = 1, 2, 3, ...`** (and across `LevelReachOps.Λ k`, `nextType` iterates, `towerMinimum 2`, `howardThreshold`):
     - Does `W (K + 1)` satisfy `ClosedOver` for the next closed-type operator over `W K`, pushing `N` past **every finite iterate of `nextType` over `Λ 1`**, all the way to **`Λ 2 0 ≤ N`** (and/or `Λ k 0 ≤ N` for all `k : ℕ`, or `towerMinimum 2 ≤ N`, or **`howardThreshold ≤ N`**, which would prove **`BHO < gain 2`** unconditionally in Lean!)?
     - OR if `W K` hits a sharp ceiling below `Λ 2 0` or below `howardThreshold`, prove the exact upper/lower placement of `N` against `Λ 2 0`, `towerMinimum 2`, and `howardThreshold`!

2. **Part 2 — Cash in `O4Gain2OpAction.Read` on `KPRoot` (`lean/LogicUnity/CrossRepo/O5Gain2NextEps.lean`):**
   - Show cleanly in Lean that `iterLx (n+2)` / `KPRoot` strictly beats `N^(ω^ω)` using `Read.unitLeaf` (`nextEps N ≤ r KPRoot` — or iterated `nextEps^[k] N` / higher `Read` closure above `N`!).

## Deliverables & Constraints

- Write new Lean modules ONLY under `lean/LogicUnity/CrossRepo/O5Gain2*.lean`. Do not edit `O1–O4` or existing repo modules.
- Verify EVERY new Lean file with `check_lean` (`build_olean: true` when multi-file) and include `#print axioms` on every main theorem (zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).
- Reserve your last few turns to write `lanes/openai/O5-gain2-lambda2/REPORT.md` cleanly before the turn limit!
