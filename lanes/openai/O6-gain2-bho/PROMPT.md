# Round O6 — Decide `towerMinimum 2` and `howardThreshold` (BHO) vs. `N` and `gain 2`

Read `lean/LogicUnity/CrossRepo/O5Gain2Level2.lean`, `lean/LogicUnity/CrossRepo/O5Gain2Spine.lean`, `lean/LogicUnity/CrossRepo/O5Gain2NextEps.lean`, `lean/LogicUnity/CrossRepo/HowardThreshold.lean`, and `lean/LogicUnity/CrossRepo/IntersectionScale.lean`.

Note: `O1`–`O5` `.olean`s (`O5Gain2Level2`, `O5Gain2Spine`, `O5Gain2NextEps`, plus all host `LogicUnity` `.olean`s) are **already pre-seeded** in your `olean_cache` — you can `import LogicUnity.CrossRepo.O5Gain2NextEps` and `import LogicUnity.CrossRepo.O5Gain2Spine` directly!

## Landmark achieved in Round O5 (all 3 modules Lean-checked, standard axioms)
- **`O5Gain2Level2`:** Proved `(⨆ n, Λ n 0) < N` (`sup_Λ_lt_N`), and `(nextType^[j] common) 0 < N` for all `j : ℕ`.
- **`O5Gain2Spine`:** Defined `base K := enumOrd {w | Stable K w}` with `base K 0 = W K`, `base_fine`, `W K < nextType (base K) 0 ≤ W (K+1)` (`W_strict`), `N = derivFamily base 0` (`N_eq`), and exact cut criteria:
  - `tower_cut : towerMinimum 2 ≤ N ↔ ∀ x < towerMinimum 2, ∃ K, x < base K 0`
  - `howard_cut : howardThreshold ≤ N ↔ ∀ n, ∃ K, towerMinimum n < base K 0`.
- **`O5Gain2NextEps`:** Proved `(⨆ n, Λ n 0) < N < N^(ω^ω) < nextEps N < jump N < (⨆ j, jump^[j] N) ≤ r KPRoot ≤ gain 2`.

## Your task for Round O6 (General laws proved in Lean — zero enumeration)

Settle the comparison of **`towerMinimum 2`**, **`towerMinimum k`**, and **`howardThreshold` (BHO)** against **`N`**, **`r KPRoot`**, and **`gain 2`** in Lean (`lean/LogicUnity/CrossRepo/O6Gain2Howard.lean` + any clean helper `O6Gain2*.lean`):

1. **Check the exact definitions of `towerMinimum k` (`IntersectionScale.lean`) and `howardThreshold` (`HowardThreshold.lean`)** against `O5Gain2Level2` / `O5Gain2Spine` (`Tracks`, `promotes_up`, `Z_step`, `W_strict`, `base K`, `N = derivFamily base 0`).
2. **Prove whichever direction actually holds in Lean:**
   - **Case A (`towerMinimum 2 ≤ N` / `howardThreshold ≤ N`):** Show how `towerMinimum 2` (and inductively `towerMinimum k` for all `k : ℕ`) is dominated by `base K 0 = W K` (via `O5Gain2Level2`'s `Tracks` / `promotes_up` / `Z_restart` + `IntersectionScale`), concluding **`towerMinimum 2 < N`** and (via `O5Gain2Spine.howard_cut`) **`howardThreshold ≤ N < r KPRoot ≤ gain 2`** — i.e., **unconditional `BHO < gain 2`** in Lean!
   - **Case B (`N < towerMinimum 2` or `N < howardThreshold`):** If `towerMinimum 2` (or some `towerMinimum k`) is closed under every `Z K kfop` (`O3Gain2Bound.Invariant`), prove **`N ≤ towerMinimum k`** (or `N < howardThreshold`) unconditionally via `N_least`, and test whether `O5Gain2NextEps`'s `jump` / `Read` machinery or a stronger `block` descendant crosses `towerMinimum k` / `howardThreshold`!

## Deliverables & Constraints

- Write new Lean modules ONLY under `lean/LogicUnity/CrossRepo/O6Gain2*.lean`. Do not edit `O1–O5` or existing repo modules.
- Verify EVERY new Lean file with `check_lean` (`build_olean: true` if multi-file) and include `#print axioms` on every main theorem (zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).
- Reserve your last few turns to write `lanes/openai/O6-gain2-bho/REPORT.md` cleanly with exact file paths, theorem names/statements, `check_lean` + `#print axioms` output, honest grading, and the single sharpest next step for Round O7.
