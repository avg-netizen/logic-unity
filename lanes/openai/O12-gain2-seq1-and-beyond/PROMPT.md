# Round O12 — Exactness of `seq 1` (`ht (seq 1) = howardThreshold`?) and Post-Howard Calibration of `seq n` / `r KPRoot`

## Verified starting state (O1–O11 all Lean-checked and seeded in `olean_cache`)
Do NOT modify O1–O11 files; import them directly.
- `LogicUnity.CrossRepo.O10Gain2Power`:
  - `feedEq (n : ℕ) : r (rootI (feed n)) = mass (ht (seq (n+1)))`
  - `parentEq : r KPRoot = ⨆ n : ℕ, mass (ht (seq (2^(n+1))))`
- `LogicUnity.CrossRepo.O11Gain2Howard` (ALL verified, zero `sorry`, standard axioms only):
  - `seqStrict : StrictMono (fun n => ht (O10Gain2.seq n))`
  - `towerFirst (k : ℕ) : towerMinimum k ≤ ht (O10Gain2.seq 1)`
  - `howardFirst : howardThreshold ≤ ht (O10Gain2.seq 1)`
  - `howardSecond : howardThreshold < ht (O10Gain2.seq 2)`
  - `allBills (i : ℕ) : liftBill i < ht (O10Gain2.seq 1)`
  - `parent : howardThreshold < r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2`
  - `calibration : (⨆ t : Roots, (evq t []).val 0) < liftBill 0 ∧ liftBill 0 < towerMinimum 2 ∧ towerMinimum 2 < howardThreshold ∧ howardThreshold < r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2`

## Objective for O12
Now that **`howardThreshold < r KPRoot ≤ gain 2`** is proved unconditionally, push in BOTH directions on the exact syntax-free `O10Gain2` recurrence `seq`:

1. **Part 1 — Exact calibration of the first feed `ht (O10Gain2.seq 1)` vs `howardThreshold`:**
   - Test `ht (O10Gain2.seq 1) ≤ howardThreshold` (using `O11`'s strategy: construct a matching reflection upper-bound family for `K`, `base`, `delta`, `copy`, and each finite `pulse n` at a sufficiently high finite `towerMinimum k`!).
   - If true: prove **`ht (O10Gain2.seq 1) = howardThreshold`** AND **`r (child 1) = howardThreshold`** (and `r (rootI (feed 0)) = howardThreshold`), the first exact `KPRoot` child rank!
   - If false (if `copy delta (head .z) K .z` actually strictly exceeds `howardThreshold`): prove **`howardThreshold < ht (O10Gain2.seq 1)`** cleanly in Lean and identify the exact source of the extra growth.
2. **Part 2 — Post-Howard calibration of `ht (O10Gain2.seq n)` and `r KPRoot`:**
   - Inspect what post-Howard ordinal / reflection landmarks exist in the repository (e.g., transfinite `bandTower`, iterated Howard / `howardThreshold` closure under `canon (· ≤ 1) true 1`, or pure `R₂` / `presents (· ≤ 2) false` / `coreBound` / `canonicalAnswer 2`, or `O11Gain2Band` `Form` / `Ground` / `dialogues` beyond finite `pulse n`).
   - Either:
     - **Upper bound on `r KPRoot` (or `ht (seq n)`):** If your Part 1 upper-bound semantics extends from `seq 1` to `seq n` (e.g., via transfinite reflection or pure `R₂` / `Π¹₁` / higher-type closure), prove an informative upper bound on `ht (seq n)` and `r KPRoot` (better than `< ω₁`!), OR
     - **Post-Howard lower bound on `seq 2` / `seq n` / `r KPRoot`:** Show how far `seq 2 = Φ (seq 1) (seq 1)` and `⨆ n, ht (seq n)` climb strictly above `howardThreshold` (e.g., reaching an explicit post-Howard fixed point / reflection hierarchy in `canon (· ≤ 1) true 1` or `presents (· ≤ 2) false`!).

## Practical guidance (finish cleanly with REPORT.md!)
- Keep modules focused (2–4 clean files under `O12Gain2*.lean`, namespace `LogicUnity.CrossRepo.O12Gain2`, ~100–250 lines each) and run `check_lean` with `build_olean: true` after each file.
- Reserve the last ~8 turns to run `#print axioms` on every final public theorem and write `lanes/openai/O12-gain2-seq1-and-beyond/REPORT.md` BEFORE turn 65!
- Do NOT modify O1–O11 or any existing repo files. Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- Grade every claim honestly (`[Lean]`, `[paper]`, `[open]`) and give a crisp single next step for `O13`.
