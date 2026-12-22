# Round O13 — Transfinite `Hier jump` Lower Bound and Exact / Upper Calibration of `Φ x y`, `seq 2`, and `r KPRoot`

## Verified starting state (O1–O12 all Lean-checked and seeded in `olean_cache`)
Do NOT modify O1–O12 files; import them directly.
- `LogicUnity.CrossRepo.O12Gain2First` & `O12Gain2Beyond` (ALL verified, zero `sorry`, standard axioms only):
  - **`first : ht (O10Gain2.seq 1) = howardThreshold`**
  - **`firstFeed : r (rootI (feed 0)) = howardThreshold`**
  - **`firstChild : r (child 1) = howardThreshold`**
  - **`jump a := nextEpsLevel hQ a 1`**, `jumpLt`, `jumpMono`
  - **`zeroExact (x : S) : ht (Φ x .z) = jump (ht x)`**
  - **`square (u : D) (x : S) : ht (run u (run u x)) ≤ ht (run (send u .z) x)`**
  - Upper-bound machinery in `O12Gain2Caps` & `O12Gain2Nodes` (`Safe`, `Cap`, `Nodes`, `dialog`, `pulseCap`, `pulseSafe`, `finitePulse`, `towerPulse`, `zeroUpper`, `nodeEq`).
- `LogicUnity.CrossRepo.O10Gain2Power`:
  - `feedEq (n : ℕ) : r (rootI (feed n)) = mass (ht (seq (n+1)))`
  - `parentEq : r KPRoot = ⨆ n : ℕ, mass (ht (seq (2^(n+1))))`

## Objective for O13
Calibrate `ht (run (send .z v) x)`, `ht (Φ x y)`, `ht (seq n)`, and **`r KPRoot`** ABOVE `howardThreshold` — aiming for BOTH sharp transfinite lower bounds AND an honest upper-bound / exactness test!

1. **Part 1 — Transfinite `Hier jump` lower bound (building directly on `O12`):**
   - Note: `firstStep` and `doubles` in `O12Gain2Beyond` were private, so re-establish (or state cleanly in `O13Gain2`) the public lemmas needed for `run (send u v)`.
   - Prove the transfinite lower bound for `run (send .z v) x` along `ht v` (e.g., `Hier jump i (ht x) ≤ ht (run (send .z v) x)` for `i < ht v`, or the sharpest exact `Hier`-based formula on `ht v` and `ht x`!).
   - Deduce explicit post-Howard lower bounds for:
     - `ht (Φ x y)` (since `ht (addNode .z y) = ω ^ ht y`),
     - `ht (seq 2)` = `r (child 2)` (e.g., `Hier jump howardThreshold howardThreshold` or higher!),
     - `ht (seq n)` for all `n : ℕ`, and
     - **`r KPRoot ≤ BOCutSeries.gain 2`** (e.g. `⨆ n, iterJump n ≤ r KPRoot` / fixed point of `α ↦ Hier jump α α`!).
2. **Part 2 — Decide the exact ceiling / nature of `run (send .z v)` and `r KPRoot`!**
   - **CRITICAL MATHEMATICAL QUESTION:** Does `ht (run (send .z v) x)` (and therefore `ht (seq n)` and `r KPRoot`):
     - **(A) Match a closed-form ordinal hierarchy built ONLY from `jump` (`nextEpsLevel hQ · 1`, i.e., `level 1` reflection)?**
       If YES: extend `O12Gain2Caps` (`Safe`) from `zeroUpper` (`v = .s .z`) to arbitrary `v : S` (e.g., proving `ht (run (send .z v) x) ≤ ...` or `ht (Φ x y) = ...` for all `x, y : S`) — which would give an **UNCONDITIONAL INFORMATIVE UPPER BOUND ON `r KPRoot` (strictly below `ω₁`, and potentially the EXACT VALUE of `r (child n)` and `r KPRoot`!!)**!
     - **(B) Or break past `Hier jump` into `level 2` (`nextEpsLevel hQ · 2` / `canon (· ≤ 1) true 2` / higher reflection levels in `Proofs.N61` or `canon (· ≤ 2)`)?**
       If YES: prove in Lean that `ht (run (send .z v) x)` (or `ht (seq 2)` / `r KPRoot`) crosses `level 2` (or whatever higher reflection threshold it actually hits)!

## Practical guidance (finish cleanly with REPORT.md!)
- Keep modules focused (2–4 clean files under `O13Gain2*.lean`, namespace `LogicUnity.CrossRepo.O13Gain2`, ~100–250 lines each) and run `check_lean` with `build_olean: true` after each file.
- Reserve the last ~8 turns to run `#print axioms` on every final public theorem and write `lanes/openai/O13-gain2-hier-howard/REPORT.md` BEFORE turn 65!
- Do NOT modify O1–O12 or any existing repo files. Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- Grade every claim honestly (`[Lean]`, `[paper]`, `[open]`) and give a crisp single next step for `O14`.
