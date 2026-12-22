# Round O11 — Calibrating the Exact `O10Gain2` Dialogue Recurrence `seq` vs `liftBill 0`, `towerMinimum 2`, and `howardThreshold`

## Verified starting state (O1–O10 all Lean-checked and seeded in `olean_cache`)
Do NOT modify O1–O10 files; import them directly.
- `LogicUnity.CrossRepo.O10Gain2Dialogue` & `O10Gain2Power` (ALL verified, zero `sorry`, standard axioms only):
  - Completely syntax-independent higher-order recurrence on countable ordinal presentations `S` (with `ht : S → Ordinal.{0}`) and dialogues `D` (adding `ask : (S → D) → D`):
    - `addNode : S → S → S`, `base x := addNode x x`
    - `forest : F → S → F`, `body : B → S → B`, `delta g x := forest g x x`
    - `hang : D → S → D`, `request : D → D → D`, `send : D → S → D`
    - `copy : B → D → B` (with `copy b (.ask v) g x = copy b (v x) g x`)
    - `K x := copy delta (hang .z x) base x`, `head y := send .z (addNode .z y)`, `Φ x y := copy delta (head y) K x`
    - `seq 0 := .z`, `seq (n+1) := Φ (seq n) (seq n)`
  - **Exact rank identities:**
    - `feedEq (n : ℕ) : r (rootI (feed n)) = mass (ht (seq (n+1)))`
    - `parentEq : r KPRoot = ⨆ n : ℕ, mass (ht (seq (2^(n+1))))`
- `LogicUnity.CrossRepo.O8Gain2Point`:
  - `pointBarrier : (⨆ i : Term z, (evq i []).val 0) < liftBill 0 < towerMinimum 2`
- `LogicUnity.CrossRepo.O7Gain2HowardCap` & `O7Gain2BeyondTower2`:
  - `liftBill_strict`, `liftBill_sup : (⨆ i, liftBill i) = towerMinimum 2`, `tower_lt_howard : towerMinimum k < howardThreshold`
  - `parent_cut`, `parent_strict_cut`, `howard_cut`

## Objective for O11
Now that `r KPRoot = ⨆ n, mass (ht (seq (2^(n+1))))` is **100% syntax-free**, calibrate `ht (seq n)` (and hence `r KPRoot` and `gain 2`) against **`liftBill 0`**, **`liftBill i`**, **`towerMinimum 2`**, and **`howardThreshold`** (BHO)!

Follow the cleanest mathematical route (building directly on `O10`'s suggested next step, while staying open to BOTH lower bounds and upper bounds):
1. **Closure-point & reflection calculus on `S` and `D`:**
   - First establish the basic monotonicity / expansiveness / closure-point laws for `addNode`, `forest`, `body`, `delta`, `copy`, `hang`, `request`, `send`, `K`, `Φ`, `seq` (working with closure predicates on `a : Ordinal.{0}`, e.g. `Closed g a := ∀ x, ht x < a → ht (g x) < a` or cofinal-below-`a` closure, without needing false extensionality on `ht`).
   - Prove the **closure-point successor / reflection lemma** for `forest g .z`, `forest g y`, `body b y`, and `copy b d` using `Proofs.Dec8.rowOne_succ_of_cofinal_bandTerms` (and `O6Gain2` / `O7Gain2` band-term machinery: `Hit`, `bandTower`, `stage`, `bill`, `liftBill`, `towerMinimum`).
2. **Target milestones (prove as far up the ladder as cleanly possible in Lean!):**
   - **Milestone 1 (Breaking `pointBarrier` / `liftBill 0`):**
     Prove `liftBill 0 ≤ r KPRoot` (or `liftBill 0 < ht (seq n)` for some `n`), which immediately gives the landmark unconditional theorem:
     `(⨆ t : Roots, (evq t []).val 0) < liftBill 0 ≤ r KPRoot ≤ BOCutSeries.gain 2`!
   - **Milestone 2 (Reaching / crossing `towerMinimum 2`):**
     Prove `∀ i, ∃ n, liftBill i < ht (seq n)` (or `towerMinimum 2 < ht (seq n)` for a fixed `n`, e.g., `n = 1` or `n = 2`!), giving **`towerMinimum 2 ≤ r KPRoot ≤ BOCutSeries.gain 2`** (or strict `towerMinimum 2 < r KPRoot`)!
   - **Milestone 3 (Testing `howardThreshold` / BHO!):**
     Check whether `copy delta (head y)` / `send` / `seq` actually climbs through `towerMinimum k` for ALL `k : ℕ`, yielding **`howardThreshold ≤ r KPRoot ≤ BOCutSeries.gain 2`** (via `O7Gain2.howard_cut` / `towerMinimum`)!
   - **Honest check for the reverse direction:** If instead you discover a genuine reflection ceiling on `ht (seq n)` (e.g., `ht (seq n) < liftBill k` or `ht (seq n) < towerMinimum 2` or `< howardThreshold`), prove THAT upper bound cleanly in Lean!

## Practical guidance (finish cleanly with REPORT.md!)
- Keep modules focused (2–4 clean files under `O11Gain2*.lean`, namespace `LogicUnity.CrossRepo.O11Gain2`, ~100–250 lines each) and run `check_lean` with `build_olean: true` after each file.
- Reserve the last ~8 turns to run `#print axioms` on every final public theorem and write `lanes/openai/O11-gain2-seq-calib/REPORT.md` BEFORE turn 65!
- Do NOT modify O1–O10 or any existing repo files. Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- Grade every claim honestly (`[Lean]`, `[paper]`, `[open]`) and give a crisp single next step for `O12`.
