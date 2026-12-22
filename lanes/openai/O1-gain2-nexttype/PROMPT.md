# Round O1 — Gain 2 beyond `N · ω^(ω²)` toward `nextType (Λ 1) 0`

Read `I1-PROGRAMME.md` ("Priority" and "Method"), `tracks/A-reflection-algebra/notes/A-R1093.md`, `lean/LogicUnity/CrossRepo/Gain2KPrimeProduct.lean`, `lean/LogicUnity/CrossRepo/Gain2KPrimeRetained.lean`, `lean/LogicUnity/CrossRepo/Gain2KPrimeLower.lean`, and `lean/LogicUnity/CrossRepo/Gain2CalibNest.lean` (plus `Gain2Level2.lean` / `LevelReachOps.lean` for `nextType (Λ 1) 0` and `Λ 2 0`).

## Goal (General laws proved in Lean — zero enumeration)

`A-R1093` (`Gain2KPrimeProduct.lean`) proved unconditionally:
```
D_ω f0 (0) · ω^(ω²) ≤ N · ω^(ω²) ≤ rank(KPRoot) ≤ gain 2
```
where `N = ⨆ m, nestValue m`, by accumulating copies via ordinal addition (`append_rank`). That leaves `nextType (Λ 1) 0` (and `Λ 2 0` / `howardThreshold`) open.

Your task for Round O1:
1. **Test and prove the substitution / prefix-action mechanism on `DeepRequests` / `KPRoot`:**
   - Look at `A-R1093` §"How the two repetitions enter": instead of merely appending a standalone suffix via `r t + r (.node .nil k) ≤ r (.node t k)`, check what `DeepRequests.rank_ge_append` (or a parametrized `SubLawful` valuation taking a starting base ordinal `α = r t`!) actually yields when a `nest` / `iterLx` / `copy` suffix is evaluated **above an arbitrary ranked stable prefix `t` of rank `α`**!
   - Specifically: does a retained `K′` group or `nest m` over a ranked stable prefix `t` of rank `α` raise the rank from `α` to `nestValue_at m α` / `D ω f0 α` (or `ω ^ α`, `ε`-fixed point above `α`, etc.), turning repetition into **iteration of a fast-growing operator `α ↦ F(α)`** rather than mere addition `α + N`?
2. **Push the Lean lower bound on `rank(KPRoot) ≤ gain 2` as far as this mechanism cleanly carries:**
   - Aim to prove in Lean a **strictly stronger** bound than `N · ω^(ω²)` — ideally reaching `D (ω + 1) f0 0`, `D_S f0 0`, or **`nextType (Λ 1) 0 ≤ rank(KPRoot) ≤ gain 2`** (and comparing explicitly with `nextType (Λ 1) 0` and `Λ 2 0` from `Gain2CalibNest` / `Gain2Level2`!).
   - If the prefix-based `SubLawful` substitution hits a genuine structural barrier in `DeepRequests` (e.g. a copy head reading a base name from `t` vs. `Cursor.root`, or a specific missing lemma), isolate and formalize the exact barrier or maximal general lemma reached!

## Deliverables & Constraints

- Write new Lean modules ONLY under `lean/LogicUnity/CrossRepo/O1Gain2*.lean` (e.g. `O1Gain2PrefixAction.lean`, `O1Gain2NextType.lean`). Do not modify existing modules.
- Verify EVERY new Lean file with `check_lean` (`build_olean: true` if multi-file) and include `#print axioms` on every main theorem. Zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`.
- Stop cleanly once you have either (a) proved `nextType (Λ 1) 0 ≤ gain 2` (or a strictly higher named landmark) in Lean, or (b) proved the strongest general prefix-action lower bound cleanly achievable in one round and pinpointed the exact next lemma for Round O2.
- End by writing `lanes/openai/O1-gain2-nexttype/REPORT.md` with exact file paths, theorem names/statements, `check_lean` + `#print axioms` output, honest grading, and the single clearest next step for Round O2.
