# Round O10 — Request-Owned Action `A` and Exact Rank of `feed n` vs `liftBill 0` and `towerMinimum 2`

## Verified starting state (O1–O9 all Lean-checked and seeded in `olean_cache`)
Do NOT modify O1–O9 files; import them directly.
- `LogicUnity.CrossRepo.O9Gain2Exact` (ALL verified, standard axioms only):
  - `Tree : Items → O → Prop`, `mass x := ω ^ ω ^ x`, `massStrict : StrictMono mass`
  - `Tree.rank : Tree a x → Good (slot k a) → r (slot k a) = r (box k) * mass x`
  - `exactSlot : Good (slot k a) → ∃ x, Tree a x`
  - `rootRank : Good (rootI a) → Tree a x → r (rootI a) = mass x`
  - `complete : Good (rootI a) → (Read a x ↔ mass x ≤ r (rootI a))`
- `LogicUnity.CrossRepo.O9Gain2Replay` (ALL verified, standard axioms only):
  - `W (fs : List Cap) : Items → O → Prop`, `Tree.w`, `W.read`, `W.weaken`
  - `W.replay : W [] i x → ∀ u : List Cap, W u (i.lift 0 u.length) x`
  - `replayMove`, `replayLim`
- `LogicUnity.CrossRepo.O9Gain2Action` (ALL verified, standard axioms only):
  - `frame (i : Items) : List Cap := [⟨none, i⟩]`
  - `A (i : Items) : Items → O → Prop` (request-owned reading interface with `Term.Move (frame i) (some 0)`)
- `LogicUnity.CrossRepo.O8Gain2Point` & `O8Gain2Feed`:
  - `pointBarrier : (⨆ i : Term z, (evq i []).val 0) < liftBill 0 < towerMinimum 2`
  - `liveBarrier` (all funded live-continuation stacks stay `< liftBill 0`)
  - `feed (n : ℕ) : Items := .unit (iterLx n) (.mark .kf (.copy .nil (.unit .nil (.node .nil (iterLx n)))))`
  - `feedRank : r (child (n+1)) = r (rootI (feed n))`, `feedCut : x < r KPRoot ↔ ∃ m, x < r (rootI (feed (2^(m+1)-1)))`
- `LogicUnity.CrossRepo.O7Gain2BeyondTower2`:
  - `liftBill_strict`, `liftBill_sup : (⨆ i, liftBill i) = towerMinimum 2`
  - `read_target`, `read_one_target`, `parent_cut`, `parent_strict_cut`, `howard_cut`

## Objective for O10
Complete the `O9Gain2Action` program on `A i` and `feed n`:
1. **Compute the exact (or tight lower/upper) action of `feed n` = `.unit i (.mark .kf (.copy .nil (.unit .nil (.node .nil j))))`** (with `i = j = iterLx n`) on `Tree` / `W` / `A` / `Read`!
   - Using `O9Gain2Exact.exactSlot` + `O9Gain2Replay.W.replay`, an item `j` with `Tree j y` (equivalently `r (rootI j) = mass y`) replays inside the copy head over `frame i`.
   - Derive the exact operational action of:
     (a) `A i k y` inside `.copy .nil k` under `.mark .kf _` inside `.unit i _` (relating `A i` and `W []` / `Read`), and
     (b) `Feed i j := .unit i (.mark .kf (.copy .nil (.unit .nil (.node .nil j))))` as an operator `Φ` on the `Tree` heights `(x, y)` of `(i, j)` (or directly on `Read i x`, `Read j y`!).
2. **Evaluate the iterated sequence `feed n` (and hence `r KPRoot` via `feedRank` & `feedCut`) against `liftBill 0`, `liftBill i`, and `towerMinimum 2`:**
   - **Check BOTH directions honestly:**
     - **If `Feed i j` breaks past `liftBill 0` / `pointBarrier`:** prove `liftBill 0 ≤ r KPRoot` (giving `(⨆ t : Roots, (evq t []).val 0) < liftBill 0 ≤ r KPRoot ≤ gain 2`!) and push as far up `liftBill i` / `towerMinimum 2` / `howardThreshold` as the exact `Φ(x, y)` formula allows!
     - **If `Feed i j` is STILL bounded by a closed-form ordinal operator below `liftBill 0` or `towerMinimum 2`** (e.g., if `r (rootI (feed n))` turns out to be an iterated `H 0` / `nextEps` / `jump` or finite-`cost` operator on `x` and `y`!): prove that **EXACT upper bound on `r (rootI (feed n))` and `r KPRoot`** in Lean (e.g., `r KPRoot < liftBill 0` or `r KPRoot ≤ towerMinimum 2` or `r KPRoot < towerMinimum 2`)! Notice how HUGE either answer is: `exactSlot` + `rootRank` gives us the power to prove **exact equality or upper bounds** on `r (rootI (feed n))`, not just lower bounds!!

## Practical guidance (finish cleanly with REPORT.md!)
- Keep modules small (2–4 focused files under `O10Gain2*.lean`, namespace `LogicUnity.CrossRepo.O10Gain2`, ~100–250 lines each) and run `check_lean` with `build_olean: true` after each file.
- Reserve the last ~8 turns to run `#print axioms` on every final public theorem and write `lanes/openai/O10-gain2-feed-power/REPORT.md` BEFORE turn 65!
- Do NOT modify O1–O9 or any existing repo files. Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- Grade every claim honestly (`[Lean]`, `[paper]`, `[open]`) and give a crisp single next step for `O11`.
