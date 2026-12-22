# Round O8 — Live Continuations on `KPRoot` / `iterLx` vs `liftBill` and `towerMinimum 2`

## Verified starting state (from O1–O7, all Lean-checked and seeded in `olean_cache`)
Do NOT modify O1–O7 files; import them directly.
- `LogicUnity.CrossRepo.O7Gain2HowardCap` (`O7Gain2.placement`):
  `(⨆ n, LevelReachOps.Λ n 0) < N < (⨆ j : ℕ, jump^[j] N) < towerMinimum 2 < howardThreshold`
- `LogicUnity.CrossRepo.O7Gain2BeyondTower2`:
  - `liftBill_strict : StrictMono liftBill`, `liftBill_sup : (⨆ i, liftBill i) = towerMinimum 2`, `below_lift : N < liftBill 1`.
  - `stack_barrier`: any countable family of zero-continuation `Heads` stacks (closed under `Delta` and `S ↦ H j S (fun _ => 0)`) stays strictly below `liftBill 3 < towerMinimum 2`, even after `jump` iteration.
  - `parent_eq : r KPRoot = ⨆ m : ℕ, r (child (2^(m+1)))`.
  - `read_target (h : ∀ i, ∃ n, Read (iterLx n) (liftBill i)) : towerMinimum 2 ≤ r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2`.
  - `read_one_target {n} (h : Read (iterLx n) (towerMinimum 2)) : towerMinimum 2 < r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2`.
- `LogicUnity.CrossRepo.O4Gain2OpAction` (`Read`, `Read.sound`, `Read.node`, `read_evq`, `read_N`, `Read.unit0`, `Read.unitLeaf`), `LogicUnity.CrossRepo.O5Gain2NextEps` (`jump`, `r KPRoot`), and `LogicUnity.CrossRepo.Gain2KPrimeRetained` (`iterLx`, retained copies).

## Objective for O8
Resolve the live-continuation fork identified in `O7` for `r KPRoot` (and `iterLx n` / deeper `KPRoot` or `block` descendants) versus `liftBill i` and `towerMinimum 2`:

1. **Inspect the actual raw copy / `Read` / descendant dynamics** of `iterLx n` and `KPRoot` (check `Gain2KPrimeRetained`, `Gain2KPrimePath`, `Gain2KPrimeLower`, `O4Gain2OpAction`, `O5Gain2NextEps`, and `DeepRequests` / `RawNumericLeaves`) to see what a **live (nonzero) continuation** inside `iterLx n` (or a retained copy / `unitLeaf` / `block` descendant) actually computes.
2. **Determine which side is true and prove it cleanly in Lean** (under `O8Gain2*.lean`, namespace `LogicUnity.CrossRepo.O8Gain2`):
   - **Direction A (Crossing / climbing past `liftBill 3` toward `towerMinimum 2`):**
     - Derive a live-continuation `Read` rule (or stronger compositional lower semantics / weak simulation directly on raw `Cursor` / `Items`) for `iterLx n` (or another explicit `gain 2` / `block` / `KPRoot` descendant).
     - Push past `O7Gain2.stack_barrier` (`liftBill 3`)! Ideally prove `∀ i, ∃ n, Read (iterLx n) (liftBill i)` (giving `towerMinimum 2 ≤ r KPRoot ≤ gain 2` via `read_target`), or uniformly `∃ n, ∀ i, Read (iterLx n) (liftBill i)` (giving `towerMinimum 2 < r KPRoot ≤ gain 2` via `read_one_target`).
     - If you cross `towerMinimum 2`, check whether the same mechanism generalizes to `towerMinimum k` for all `k` (`howardThreshold ≤ r KPRoot` / `gain 2`)!
   - **Direction B (Upper bound / barrier even with live continuations):**
     - If live continuations in `iterLx n` / `KPRoot` (or the `H j S k` algebra with nonzero continuation `k`, or even all `Read` derivations / actual `KPRoot` children) STILL stay bounded below `towerMinimum 2` (or below some `liftBill i` / `towerMinimum k`), prove that stronger barrier or upper bound in Lean (e.g., `r KPRoot ≤ towerMinimum 2` or `∀ n x, Read (iterLx n) x → x < towerMinimum 2` or live-continuation `Heads` rate bound), and pinpoint the exact raw redex (inside `KPRoot` or outside `KPRoot` inside `block` / `gain 2`) where any genuine escape beyond `towerMinimum 2` would have to enter!

## Rules & Verification
- Create ONLY new files with prefix `O8Gain2` under `lean/LogicUnity/CrossRepo/`. Do not edit O1–O7 or any existing repo files.
- Keep modules focused and clean (split into 2–4 small modules if helpful so each compiles in a few seconds).
- Use `check_lean` with `build_olean: true` as you go. Every final theorem must have zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- Run `#print axioms` on every final public theorem and record exact output in `lanes/openai/O8-gain2-live-cont/REPORT.md`.
- Grade every claim honestly (`[Lean]`, `[paper]`, `[open]`) and give a crisp single next step for `O9`.
