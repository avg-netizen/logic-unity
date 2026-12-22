# Round O2 — Complete Weak Simulation for Nested K′ Exposure & Break `N · ω^(ω²)` toward `nextType (Λ 1) 0`

Read `I1-PROGRAMME.md` ("Priority" and "Method"), `lean/LogicUnity/CrossRepo/O1Gain2PrefixAction.lean` (verified in Round O1!), and `lean/LogicUnity/CrossRepo/O1Gain2Simulation.lean` (Round O1's draft that stopped at turn 45 right before finishing `move` and `lim`).

## What Round O1 already proved (Lean-checked, standard axioms)
In `O1Gain2PrefixAction.lean`:
- `root_action` & `append_eq`: exact root prefix action `r (.node t k) = r t + r (.node .nil k)` (proving plain root-appending only adds).
- `simulate`: general weak-simulation soundness with silent `Step0` steps (`V b ≤ r a` for any `SubLawful P V` and `Good a`, with NO rankedness assumption on `b`!).

In `O1Gain2Simulation.lean` (draft):
- `expose`, `Sim` (with `Sim.nest`), `Sim.refl`, `Sim.lift`, `Sim.X`, `unpack`, `Aligned`, `Aligned.push`, `Aligned.last`, `Sim.node_inv`, `Sim.req_inv`, `Sim.om_inv` are written; `theorem move` was drafted (commented out at turn 45) and `theorem lim` + the `gain 2` payoff remain.

## Your task for Round O2
1. **Create `lean/LogicUnity/CrossRepo/O2Gain2Simulation.lean`** (importing `LogicUnity.CrossRepo.O1Gain2PrefixAction`, leaving `O1Gain2Simulation.lean` untouched):
   - Port the clean simulation infrastructure from `O1Gain2Simulation.lean`.
   - **Prove `move` AND `lim` simulation** for `Sim` (so `Sim 0 true a b` satisfies the `step` and `leaf` hypotheses of `O1Gain2PrefixAction.simulate`!).
   - **Pay off via `O1Gain2PrefixAction.simulate`:** Instantiate `a = KPRoot` (or `child n` / `groupRoot n m`) against a simulated target term `b` whose `K′` units have been replaced by `Nx d m` nests — and apply a `SubLawful` valuation (e.g., `evq` / `Gain2PtOmegaValue` or a clean new `SubLawful` valuation in `O2Gain2Bound.lean`) to prove a **strictly stronger Lean lower bound on `rank(KPRoot) ≤ gain 2`** than `N · ω^(ω²)`!
2. **Compare directly against `nextType (Λ 1) 0` and `Λ 2 0`** (from `Gain2CalibNest.lean` / `Gain2Level2.lean` / `LevelReachOps.lean`):
   - Goal: prove **`nextType (Λ 1) 0 ≤ rank(KPRoot) ≤ gain 2`** (or `D (ω + 1) f0 0` / `Λ 2 0`), OR if `evq` caps out below `nextType (Λ 1) 0`, identify the exact higher valuation needed for Round O3!

## Important Lean & tool notes
- To compile files importing `O1Gain2PrefixAction`, pass `["lean/LogicUnity/CrossRepo/O1Gain2PrefixAction.lean", "lean/LogicUnity/CrossRepo/O2Gain2Simulation.lean", ...]` to `check_lean` with `build_olean: true` (the session's `olean_cache` starts empty, so include `O1Gain2PrefixAction.lean` first on your initial `check_lean` call; after that its `.olean` stays cached!).
- Write new Lean modules ONLY under `lean/LogicUnity/CrossRepo/O2Gain2*.lean`. Do not edit `O1Gain2*` or existing repo modules.
- Include `#print axioms` on every main theorem; zero `sorry`/`admit`/`native_decide`/custom axioms.
- End by writing `lanes/openai/O2-gain2-sim/REPORT.md` with exact file paths, theorem names/statements, `check_lean` + `#print axioms` output, and the clearest next step for Round O3.
