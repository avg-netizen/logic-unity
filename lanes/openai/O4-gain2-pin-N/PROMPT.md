# Round O4 — Pin `N = D ω f0 0` Exactly & Test Operator-Composition Action on `KPRoot` Toward `nextType (Λ 1) 0`

Read `lanes/openai/O3-gain2-kids-tower/REPORT.md`, `lean/LogicUnity/CrossRepo/O3Gain2KidsAction.lean`, `lean/LogicUnity/CrossRepo/O3Gain2Bound.lean`, `lean/LogicUnity/CrossRepo/Gain2CalibNest.lean`, `lean/LogicUnity/CrossRepo/Gain2CalibPosition.lean`, and `lean/LogicUnity/CrossRepo/DepthHierarchy.lean`.

Note: `O1Gain2PrefixAction`, `O2Gain2Simulation`, `O3Gain2KidsAction`, and `O3Gain2Bound` (plus all host `LogicUnity` `.olean`s) are **already pre-seeded** in your `olean_cache` — you can `import LogicUnity.CrossRepo.O3Gain2Bound` directly!

## Goal (General laws proved in Lean — zero enumeration)

Round O3 proved unconditionally (`O3Gain2Bound`):
- `D ω f0 0 ≤ N < N * ω^(ω^2) < N * ω^(ω^N) < N^(ω^ω) ≤ r KPRoot ≤ gain 2`
- `N_least : IsLeast {b | Invariant b} N`, where `Invariant b := 0 < b ∧ ∀ K x, x < b → Z K kfop x < b`
- `next_cut : N^(ω^ω) < nextType (Λ 1) 0 ↔ ∃ b < nextType (Λ 1) 0, Invariant b`.

Your two tasks for Round O4 (in order):

1. **Part 1 — Pin `N` exactly (`lean/LogicUnity/CrossRepo/O4Gain2PinN.lean`):**
   - Prove `Invariant (DepthHierarchy.D ω f0 0)` — i.e., `∀ K x, x < D ω f0 0 → Z K kfop x < D ω f0 0` (by finding a finite-depth majorant `D k f0` / `H_succ` layer bound below `D ω f0 0` — OR if `N > D ω f0 0`, prove the exact strict separation!).
   - Combine with `Domega_le_nest` and `O3Gain2Bound.N_least` to deduce **`N = DepthHierarchy.D ω f0 0`** AND (via `next_cut` + `Domega_lt_nextType`) **`N^(ω^ω) < nextType (Λ 1) 0`** unconditionally!
   - Also check whether the exact same method pins `N` relative to `nextType (Λ 1) 0` if `N > D ω f0 0`.

2. **Part 2 — Beyond multiplicative `N^(ω^ω)`: can `KPRoot` / `gain 2` reach `D (ω + 1) f0 0` or `nextType (Λ 1) 0`? (`lean/LogicUnity/CrossRepo/O4Gain2OpAction.lean`):**
   - `O3Gain2KidsAction` acts on a kids prefix `k` by **multiplication** (`r (box k) * V i`), which by `O3Gain2Bound.power_lt_eps` can NEVER cross any epsilon number above `N` (in particular, cannot cross `nextType (Λ 1) 0` once `N < nextType (Λ 1) 0`).
   - Test whether `O2Gain2Simulation` / `Step0` on a retained `K′` prefix actually supports a **non-multiplicative / higher-level action** on `r (box k)` (for example: does a `K′` item / `Nx 0 m` applied over `k` reach `ε`-fixed point `nextEps (r (box k))`, `f0 (r (box k))`, or `D ω f0 (r (box k))` instead of merely `r (box k) * N`, so that `leaf_action` iterates `α ↦ D ω f0 α` → `D (ω + 1) f0 0` → `nextType (Λ 1) 0`?!).
   - Prove whichever general law holds (either a genuine non-multiplicative lower bound pushing `r KPRoot` past the next epsilon number `nextEps N`, OR a crisp structural theorem/diagnosis explaining why `slot k a` in `KPRoot` stays multiplicative / what exact constructor in `block` is needed to break past `nextEps N`!).

## Deliverables & Constraints

- Write new Lean modules ONLY under `lean/LogicUnity/CrossRepo/O4Gain2*.lean`. Do not edit `O1–O3` or existing repo modules.
- Verify EVERY new Lean file with `check_lean` (`build_olean: true` when multi-file) and include `#print axioms` on every main theorem (zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).
- End by writing `lanes/openai/O4-gain2-pin-N/REPORT.md` with exact file paths, theorem names/statements, `check_lean` + `#print axioms` output, honest grading, and the single sharpest next step for Round O5.
