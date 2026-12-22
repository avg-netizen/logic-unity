# Round O9 — Raw Operational Semantics of `feed n` vs `liftBill 0`, `liftBill i`, and `towerMinimum 2`

## Verified starting state (O1–O8 all Lean-checked and seeded in `olean_cache`)
Do NOT modify O1–O8 files; import them directly.
- `LogicUnity.CrossRepo.O7Gain2HowardCap` & `O7Gain2BeyondTower2`:
  - `placement`: `(⨆ n, Λ n 0) < N < (⨆ j, jump^[j] N) < towerMinimum 2 < howardThreshold`
  - `liftBill_strict`, `liftBill_sup : (⨆ i, liftBill i) = towerMinimum 2`
  - `parent_cut`, `parent_strict_cut`, `howard_cut`, `read_target`, `read_one_target`
- `LogicUnity.CrossRepo.O8Gain2Point` (ALL verified, standard axioms only):
  - `pointBarrier : (⨆ i : Term z, (evq i []).val 0) < liftBill 0` (the ENTIRE `evq` valuation over ALL terms in `Term z` is strictly below `liftBill 0 < towerMinimum 2`!)
  - `nestBelow : N < liftBill 0`
  - `liveBarrier`: all funded stacks with live continuations, even at `N` and iterated by `jump`, stay strictly below `liftBill 0 < towerMinimum 2`.
- `LogicUnity.CrossRepo.O8Gain2Feed` (ALL verified, standard axioms only):
  - `blockClean`, `zeroContinuation`: every reachable term from `blockRoot` has `Clean t`, so body continuations in front of `.copy` heads always have `evq` value `0`.
  - `feed (n : ℕ) : Items := .unit (iterLx n) (.mark .kf (.copy .nil (.unit .nil (.node .nil (iterLx n)))))`
  - `readFeed (n : ℕ) : O4Gain2OpAction.Red (iterLx (n+1)) (feed n)`
  - `feedRank (n : ℕ) : r (child (n+1)) = r (rootI (feed n))`
  - `feedCut : x < r KPRoot ↔ ∃ m : ℕ, x < r (rootI (feed (2^(m+1)-1)))`
  - `escape`: any `x` with `liftBill 0 ≤ x < r KPRoot` witnesses `(⨆ t : Roots, (evq t []).val 0) < x < r (rootI (feed (2^(m+1)-1)))`.

## Objective for O9
Determine the actual rank behavior of **`feed n`** (i.e. `r (rootI (feed n))` = `r (child (n+1))`, and hence `r KPRoot`) against **`liftBill 0`**, **`liftBill i`**, and **`towerMinimum 2`** using the actual raw `Move`/`Lim` rules of `DeepRequests` (NOT `evq`, which is now permanently capped below `liftBill 0` by `pointBarrier`!).

Specifically:
1. **Analyze the raw `Move`/`Lim` dynamics of the binary form**
   `Feed i j := .unit i (.mark .kf (.copy .nil (.unit .nil (.node .nil j))))`
   (and its nested copies / `Lim.copyLeaf` / `Move.copy` / `Move.kf` / `Move.unit0` / `Move.mark0` / `Move.reqLeaf` steps).
   Notice what happens when you reduce `.copy .nil (.unit .nil (.node .nil j))` inside `.unit i (.mark .kf _)`:
   - `Lim.copyLeaf` replicates `.copy` `2^k` times!
   - Each `.copy` brings a lifted copy of the enclosing frame `i` into the body, while inside the copy sits `.unit .nil (.node .nil j)` — where `j` itself is `iterLx n` (which reduces to `feed (n-1)`, and has its own `.unit`/`.mark`/`.copy`/`.req` structure)!
   - Furthermore, `.mark .kf _` itself can be triggered (`Move.kf`, `Lim.markLeaf`) after the inner copy reduces to `.nil`!
2. **Prove the sharpest unconditional Lean theorem you can achieve** (under `O9Gain2*.lean`, namespace `LogicUnity.CrossRepo.O9Gain2`):
   - **First milestone (breaking `pointBarrier` / crossing `liftBill 0`):**
     Can `Read` (or a stronger compositional lower semantics / weak simulation directly on raw `Cursor` / `Items`, extending `O4Gain2OpAction.Read` with a rule for `Feed i j` or `.mark .kf (.copy .nil _)`) derive a genuinely higher rank operator on `iterLx n` / `feed n`?
     - Target 1: Cross `liftBill 0` — prove `liftBill 0 ≤ r KPRoot` (or `liftBill 0 < r (rootI (feed n))`), which immediately gives the landmark separation **`(⨆ t : Roots, (evq t []).val 0) < liftBill 0 ≤ r KPRoot ≤ gain 2`**!
     - Target 2: Climb through `liftBill i` for ALL `i : ℕ` (e.g., `∀ i, ∃ n, liftBill i < r (rootI (feed n))` or `Read (iterLx n) (liftBill i)`), immediately yielding **`towerMinimum 2 ≤ r KPRoot ≤ gain 2`** (or strict `towerMinimum 2 < r KPRoot` if uniform `n`)!
     - Target 3 (if you cross `towerMinimum 2`): test whether `feed n` reaches `towerMinimum k` for all `k` (`howardThreshold ≤ r KPRoot`).
   - **Alternative (if `feed n` has a genuine upper bound / reflection cap):**
     If analyzing the exact raw transitions of `feed n` reveals that `r (rootI (feed n))` (or even `r KPRoot`) actually obeys a clean reflection / ordinal upper bound (e.g. `r (rootI (feed n)) < liftBill k` or `r KPRoot ≤ towerMinimum 2`), prove THAT upper bound / barrier cleanly in Lean — with NO unproved hypotheses!

## Practical guidance (important for finishing cleanly within 65 turns!)
- Keep modules small (2–4 focused files, ~100–250 lines each) and run `check_lean` with `build_olean: true` after each file so every finished lemma is preserved.
- Reserve the last ~8 turns to finalize `#print axioms` and write `lanes/openai/O9-gain2-feed-action/REPORT.md` so you complete cleanly before turn 65!
- Create ONLY new files with prefix `O9Gain2` under `lean/LogicUnity/CrossRepo/`. Do not edit O1–O8 or any existing repo files.
- Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- Grade every claim honestly (`[Lean]`, `[paper]`, `[open]`) and give a crisp single next step for `O10`.
