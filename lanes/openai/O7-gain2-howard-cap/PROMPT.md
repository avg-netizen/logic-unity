# Round O7 — Close `N ≤ towerMinimum 2 < howardThreshold` & Decide Strictness + Higher `block` Descendants

Read `lanes/openai/O6-gain2-bho/REPORT.md`, `lean/LogicUnity/CrossRepo/O6Gain2Spine.lean`, `lean/LogicUnity/CrossRepo/O6Gain2Trace.lean`, `lean/LogicUnity/CrossRepo/O5Gain2NextEps.lean`, `lean/LogicUnity/CrossRepo/IntersectionScale.lean`, and `lean/LogicUnity/CrossRepo/HowardThreshold.lean`.

Note: `O1`–`O6` `.olean`s (`O6Gain2Trace`, `O6Gain2Cost`, `O6Gain2Depth`, `O6Gain2Spine`, plus `O1`–`O5` and all host `LogicUnity` `.olean`s) are **already pre-seeded** in your `olean_cache` — you can `import LogicUnity.CrossRepo.O6Gain2Spine` and `import LogicUnity.CrossRepo.O5Gain2NextEps` directly!

## Landmark achieved in Round O6 (all 4 modules Lean-checked, standard axioms)
`O6Gain2Spine.Z_cost (K : ℕ) : Pays 0 (bill K) (Z K kfop)` + `bill_code K : Code 0 (bill K)`, uniformly in `K`, with `key_lt (e : E a) (j : ℕ) : R (key j) a < a ^ ω`.

## Your task for Round O7 (General laws proved in Lean — zero enumeration)

1. **Part 1 — Close `N ≤ towerMinimum 2 < howardThreshold` unconditionally (`lean/LogicUnity/CrossRepo/O7Gain2HowardCap.lean`):**
   - Prove `bill_lt_bandTower (e : E a) (K : ℕ) : bill K a < bandTower a 2` (using `key_lt`, `bandTower a 1 = a^ω`, additive principality, and `double_lt`).
   - Deduce `Invariant (towerMinimum 2)` (via `towerMinimum_least 2`, `down`, `bill_code`, `Z_cost`), hence:
     - **`(⨆ n, LevelReachOps.Λ n 0) < N ∧ N ≤ towerMinimum 2 ∧ N < howardThreshold`** (by `O3Gain2Bound.N_least.2` and `towerMinimum_strictMono`)!
   - Also check **strictness** (`N < towerMinimum 2` vs `N = towerMinimum 2` — notice `towerMinimum 2` reflects `bill K` strictly below `bandTower (towerMinimum 2) 2`, so can `reflect` / `bill_code` show `∃ b < towerMinimum 2, ...` or does `towerMinimum 2` reflect each individual `K` while `N` could still equal `towerMinimum 2`? Prove whichever holds — e.g., if `towerMinimum 2` is NOT `bill K`-cofinal vs IS!).
   - Also place `O5Gain2NextEps`'s `⨆ j, jump^[j] N` relative to `towerMinimum 2` and `howardThreshold` (e.g., if `N < towerMinimum 2`, since `towerMinimum 2` is a limit of epsilon numbers — in fact a limit of `Λ 1` / `nextEps` fixed points — prove `⨆ j, jump^[j] N < towerMinimum 2 < howardThreshold`, OR if `N = towerMinimum 2`, prove `towerMinimum 2 < nextEps N ≤ r KPRoot ≤ gain 2`!! WAIT — notice how huge EITHER outcome is: if `N = towerMinimum 2`, then `O5Gain2NextEps` IMMEDIATELY gives **`towerMinimum 2 < r KPRoot ≤ gain 2`**!!).

2. **Part 2 — Can `r KPRoot` or a deeper `block` descendant cross `towerMinimum 2` (`lean/LogicUnity/CrossRepo/O7Gain2BeyondTower2.lean`)?**
   - If Part 1 proves `N = towerMinimum 2`, immediately harvest `towerMinimum 2 < nextEps N < r KPRoot ≤ gain 2` (and test `towerMinimum 3`)!
   - If Part 1 proves `N < towerMinimum 2`, diagnose cleanly (and prove in Lean if feasible) whether `O5Gain2NextEps`'s `Read` / `KPRoot` (or a deeper `block` descendant with two nested copy heads / deeper `spine`) can cross `towerMinimum 2`, OR isolate the exact higher operator needed to reach `towerMinimum 2` and `howardThreshold`.

## Deliverables & Constraints

- Write new Lean modules ONLY under `lean/LogicUnity/CrossRepo/O7Gain2*.lean`. Do not edit `O1–O6` or existing repo modules.
- Verify EVERY new Lean file with `check_lean` (`build_olean: true` when multi-file) and include `#print axioms` on every main theorem (zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).
- Reserve your last few turns to write `lanes/openai/O7-gain2-howard-cap/REPORT.md` cleanly with exact file paths, theorem names/statements, `check_lean` + `#print axioms` output, honest grading, and the single sharpest next step for Round O8.
