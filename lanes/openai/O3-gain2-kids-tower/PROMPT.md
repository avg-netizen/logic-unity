# Round O3 — Kids-Prefix Action Law & Pushing `rank(KPRoot) ≤ gain 2` Past `N · ω^(ω²)` Toward `nextType (Λ 1) 0`

Read `lanes/openai/O2-gain2-sim/REPORT.md`, `lean/LogicUnity/CrossRepo/O1Gain2PrefixAction.lean`, `lean/LogicUnity/CrossRepo/O2Gain2Simulation.lean`, `lean/LogicUnity/CrossRepo/Gain2KPrimeProduct.lean`, `lean/LogicUnity/CrossRepo/Gain2PtOmegaValue.lean`, and `lean/LogicUnity/CrossRepo/Gain2CalibNest.lean` / `Gain2CalibPosition.lean` (for `N`, `D_ω f0 0`, `nextType (Λ 1) 0`, `Λ 2 0`).

Note: `O1Gain2PrefixAction.olean` and `O2Gain2Simulation.olean` (plus all host `LogicUnity` `.olean`s) are **already pre-seeded** in your `olean_cache` — you can `import LogicUnity.CrossRepo.O2Gain2Simulation` directly on your very first `check_lean` call!

## Goal (General laws proved in Lean — zero enumeration)

Round O2 completed and verified `O2Gain2Simulation.lean` (`expose`, `Sim.lift`, `move`, `Sim.leaf`, `lim`, `step`, `bound`). Now cash it in on `KPRoot` / `gain 2`:

1. **Prove the kids-prefix action lower bound (`lean/LogicUnity/CrossRepo/O3Gain2KidsAction.lean`):**
   - Prove the general kids-prefix inequality proposed in O2's report (or its sharpest clean generalization):
     for a `Good (.node .nil (.node k a))` source, `Sim 0 true a i`, and scoped `i`,
     prove `r (.node .nil k) * ω ^ (ω ^ ((evq i []).val 0)) ≤ r (.node .nil (.node k a))`
     (or even better: a general operator `r (.node .nil k) * ω ^ (V i)` / `F (r (.node .nil k)) (V i)` for any `SubLawful` item/forest valuation `V`, using `O1Gain2PrefixAction.down_below` induction on the source with prefix `k` fixed, `O2Gain2Simulation.move`/`lim` in `(ZCtx.root.node .nil).node k`, and `Gain2KPrimeProduct.repeat_bound` at nil).
2. **Apply it to `groupRoot`, `child n`, and `KPRoot` (`lean/LogicUnity/CrossRepo/O3Gain2Bound.lean`):**
   - Varying the simulated tail of `groupRoot 1 2` (and `groupRoot n (m+1)`, `child n`, `KPRoot`) over all nests `Nx 0 m` with the prefix fixed, prove an **unconditional Lean lower bound on `rank(KPRoot) ≤ gain 2` strictly beating `N · ω^(ω²)`** — e.g., `N * ω ^ (ω ^ N) ≤ rank(KPRoot) ≤ gain 2` (and iterate across `m` groups / `child n` / `KPRoot` as far as this law carries cleanly!).
   - Explicitly compare your new lower bound against `N * ω^(ω²)`, `D_ω f0 0`, `nextType (Λ 1) 0`, and `Λ 2 0` in Lean (proving strict inequality over `A-R1093`'s `N * ω^(ω²)` and stating clearly where it lands relative to `nextType (Λ 1) 0`!).

## Deliverables & Constraints

- Write new Lean modules ONLY under `lean/LogicUnity/CrossRepo/O3Gain2*.lean`. Do not modify `O1Gain2*`, `O2Gain2*`, or existing repo modules.
- Verify EVERY new Lean file with `check_lean` (`build_olean: true` when multi-file) and include `#print axioms` on every main theorem (zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).
- End by writing `lanes/openai/O3-gain2-kids-tower/REPORT.md` with exact file paths, theorem names/statements, `check_lean` + `#print axioms` output, honest grading, and the single sharpest next step for Round O4.
