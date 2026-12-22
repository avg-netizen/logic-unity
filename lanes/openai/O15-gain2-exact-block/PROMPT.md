# Round O15 (Final Round) — Comparing `BOCutSeries.gain 2` (`blockRoot`) with `r KPRoot = psi (band Ω) 0`

## Verified starting state (O1–O14 all Lean-checked and seeded in `olean_cache`)
Do NOT modify O1–O14 files; import them directly.
- `LogicUnity.CrossRepo.O13Gain2Collapse` & `O13Gain2Bounds`:
  - Unconditional ZFC collapsing function `psi (t x : O)` (`Ω := ω₁`, `band i := ε_(Ω + i)`, `Hull a`, `Reflect a t`, `psiSpec`).
  - `childEq : r (child (n+1)) = ht (seq (n+1))`, `rootEq : r KPRoot = ⨆ n, ht (seq n)`.
- `LogicUnity.CrossRepo.O14Gain2Exact` (ALL verified, zero `sorry`, standard axioms only):
  - `howard : psi (band 1) 0 = howardThreshold`
  - `howardStep : psi (band 1) (ht x) = jump (ht x)`
  - `phiExact : 0 < ht y → ht y ≤ ht x → ht (Φ x y) = psi (band (ω^(ω^ht y))) (ht x)`
  - `seqExact : ht (seq (n+2)) = psi (band (ht (seq (n+1)))) (ht (seq (n+1)))`
  - `secondExact : r (child 2) = psi (band howardThreshold) howardThreshold`
  - **`rootReflect : Reflect (r KPRoot) (band Ω)`**
  - **`rootExact : r KPRoot = psi (band Ω) 0`**
  - **`gainLower : psi (band Ω) 0 ≤ BOCutSeries.gain 2`**

## Objective for O15 (Grand Finale — crisp, self-contained, finish cleanly before turn 55!)
Now that **`r KPRoot = psi (band Ω) 0`** (`= ψ₀(ε_{Ω+Ω})`) is proved **EXACTLY**, inspect the path from **`blockRoot`** (`BOCutSeries.gain 2`) to **`KPRoot`** (`Gain2KPrimePath`, `DeepRequests.Block`, `BOCutSeries`) and prove the sharpest unconditional comparison between **`BOCutSeries.gain 2`** and **`psi (band Ω) 0`**!

Focus on whichever of the following two (or both!) yields the cleanest unconditional Lean theorem within this round:
1. **Strict lower separation `psi (band Ω) 0 < BOCutSeries.gain 2` (and higher `psi`-lower bound if accessible):**
   - Look at `Gain2KPrimePath.lean` (how `blockRoot` descends to `KPRoot`, and what prefix/outer frames/copies exist between `blockRoot` and `KPRoot`).
   - Even a single retained prefix, strict move, or `unitLeaf`/`copy` outside `KPRoot` gives **`psi (band Ω) 0 < BOCutSeries.gain 2`** (and possibly `r KPRoot + ... < gain 2` or `psi (band (Ω + 1)) 0 ≤ gain 2` / `psi (band (Ω + Ω)) 0 ≤ gain 2` or a second `KPRoot`-level iteration!).
   - If you can prove `psi (band Ω) 0 < BOCutSeries.gain 2` (or an even stronger lower bound on `gain 2`!), do that FIRST as a clean milestone!
2. **Unconditional informative upper bound on `BOCutSeries.gain 2` (`BOCutSeries.gain 2 < ω₁` sharpened!):**
   - Remember: `gain_two_lt_omega_one` is currently the ONLY unconditional upper bound on `BOCutSeries.gain 2` in the entire repo!
   - Check whether `O13Gain2Collapse` (`Reflect` / `psi` — possibly with a slightly larger `Hull` closed under `band` or `ε`-numbers above `Ω`, or an explicit ordinal `t` above `band Ω`) can bound ALL of `blockRoot` (not just `KPRoot`) via `O9Gain2Exact.Tree` / `O10Gain2Dialogue` / `O13Gain2Caps`, giving an **unconditional ZFC upper bound `BOCutSeries.gain 2 ≤ psi ... 0 < ω₁`** (or proving an exact formula for `r blockRoot` / `gain 2`)!
   - If bounding all of `blockRoot` hits a genuine structural wall (like higher-level `unit`/`om` redexes outside `KPRoot`), prove the strict separation `psi (band Ω) 0 < BOCutSeries.gain 2` (plus the strongest clean lower bound on `blockRoot`'s next layer!) AND diagnose precisely what `blockRoot` has above `KPRoot`!

## Practical guidance (IMPORTANT: `--max-turns 55`, finish cleanly with REPORT.md!)
- Keep modules small (1–3 focused files under `O15Gain2*.lean`, namespace `LogicUnity.CrossRepo.O15Gain2`) and run `check_lean` with `build_olean: true` after each file.
- Reserve the last ~8 turns to run `#print axioms` on every final public theorem and write `lanes/openai/O15-gain2-exact-block/REPORT.md` BEFORE turn 55!
- Do NOT modify O1–O14 or any existing repo files. Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- Grade every claim honestly (`[Lean]`, `[paper]`, `[open]`).
