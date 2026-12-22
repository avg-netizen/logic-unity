# Round O14 — Exact Identification of `r KPRoot` vs `psi (band Ω) 0` (`O13Gain2Collapse`)

## Verified starting state (O1–O13 all Lean-checked and seeded in `olean_cache`)
Do NOT modify O1–O13 files; import them directly.
- `LogicUnity.CrossRepo.O12Gain2First` & `O12Gain2Beyond`:
  - `first : ht (seq 1) = howardThreshold`, `firstChild : r (child 1) = howardThreshold`, `zeroExact : ht (Φ x .z) = jump (ht x)`.
- `LogicUnity.CrossRepo.O13Gain2Collapse` (ALL verified, zero `sorry`, standard axioms only):
  - `Ω := ω₁`, `band i := ε_(Ω + i)`, `Hull a`, `Reflect a t`, `psi t x := sInf {a | x < a ∧ Reflect a t}`
  - `psiSpec (t : O) (l : x < Ω) : x < psi t x ∧ psi t x < Ω ∧ Reflect (psi t x) t`
- `LogicUnity.CrossRepo.O13Gain2Bounds` (ALL verified, zero `sorry`, standard axioms only):
  - `childEq (n : ℕ) : r (child (n+1)) = ht (seq (n+1))`
  - `rootEq : r KPRoot = ⨆ n : ℕ, ht (seq n)`
  - `sendUpper`, `phiUpper`, `seqUpper (n : ℕ) : ht (seq n) < ceiling` where `ceiling := psi (band Ω) 0`
  - `strictTest : (⨆ n, iterJump n) < ht (seq 2) ∧ ht (seq 2) < r KPRoot`
  - **`sandwich : (⨆ n, iterJump n) ≤ r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2 ∧ r KPRoot ≤ ceiling ∧ ceiling < Ω`**

## Objective for O14
Close (or sharply tighten) the gap between the lower bound and the unconditional upper bound **`ceiling = psi (band Ω) 0`** on **`r KPRoot`**!

Specifically, test and prove the sharpest exact characterization of `r KPRoot` (and `ht (seq n)`) in terms of `O13Gain2.Reflect` and `O13Gain2.psi`:
1. **First check the exact base calibration of `psi`:**
   - What is `psi (band 0) 0` vs `howardThreshold`? (Since `band 0 = ε_Ω`, every `u < band 0` with `Hull a u` is built from `< a`, `Ω`, `+`, `ω^·`, matching finite `bandTower a k` — check whether `Reflect a (band 0) ↔ E a ∧ ∀ k, Hit a (bandTower a k)` and hence `psi (band 0) 0 = howardThreshold`!)
   - More generally, for `i < Ω`, compare `Reflect a (band i)` with `O11Gain2` / `O12Gain2` / `O13Gain2` closure of `run (send .z v)`!
2. **Test the exact equality conjecture `r KPRoot = ceiling` (`= psi (band Ω) 0`):**
   - Notice a key structural lemma about `Hull`: if `c` is a limit ordinal with `c < Ω`, every `u` with `Hull c u` satisfies `u < band i` for some `i < c` (since `band i` is an epsilon number closed under `+` and `ω^·`).
   - Therefore, if `r KPRoot = ⨆ n, ht (seq n)` satisfies **`∀ i < r KPRoot, ∀ x < r KPRoot, ∃ b, x < b ∧ b < r KPRoot ∧ Reflect b (band i)`** (for instance, by proving a `Reflect`-lower-bound theorem for `run (send .z v)` matching `O13Gain2Bounds.sendSafe`, e.g., `∀ v x, Reflect (ht (run (send .z v) x)) (band ...)` or `psi (band i) (ht x) ≤ ht (run (send .z v) x)`!), then **`Reflect (r KPRoot) (band Ω)` holds immediately**, giving `ceiling = psi (band Ω) 0 ≤ r KPRoot` — and combined with `O13Gain2Bounds.sandwich`, proving the **EXACT IDENTITY `r KPRoot = psi (band Ω) 0`**!!
   - **Check carefully for a lower exact ceiling!** If `run (send .z v)` actually only reflects up to a strictly smaller `band`-cost (say `band i` with `i < ht v` or `psi (band (ω^...))` or a smaller `Hull` without `band` nesting), then:
     - Prove BOTH the matching lower `Reflect` bound AND the tightened upper bound, pinning `r KPRoot` (or `ht (seq 2)` and `r KPRoot`) as tightly as possible — ideally to an **exact equality** `r KPRoot = ...`!
3. **Bonus (if exact `r KPRoot` finishes cleanly with turns to spare):**
   - Check whether `O13Gain2Collapse`'s unconditional `Reflect`/`psi` calculus also compares with `BOCutSeries.gain 2` (or `blockRoot` outside `KPRoot`).

## Practical guidance (finish cleanly with REPORT.md!)
- Keep modules focused (2–4 clean files under `O14Gain2*.lean`, namespace `LogicUnity.CrossRepo.O14Gain2`, ~100–250 lines each) and run `check_lean` with `build_olean: true` after each file.
- Reserve the last ~8 turns to run `#print axioms` on every final public theorem and write `lanes/openai/O14-gain2-exact-kproot/REPORT.md` BEFORE turn 65!
- Do NOT modify O1–O13 or any existing repo files. Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- Grade every claim honestly (`[Lean]`, `[paper]`, `[open]`) and give a crisp single next step for `O15`.
