# Lane W1 — Clean-Room Ordinal-Only Formalization of Wilken 2021 (`θ_τ` Collapsing System, Localization, and `Core(R₂) = ψ(Ω_ω)`)

Read `lanes/claudep/RULES.md` first (apply all engineering/Lean/git rules: no `rm`, no `git commit`/`push`/`add`, build only your own modules, zero `sorry`/`native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).

## Context & Goal
We want a **clean-room, ordinal-only** Lean 4 formalization of **Wilken 2021** (*Pure $\Sigma_2$-elementarity beyond the core*, text at `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`) directly inside `projects/logic-unity/lean/LogicUnity/CrossRepo/`, using prefix **`Wilken2021*`** (namespace `LogicUnity.CrossRepo.Wilken2021`).

**Why clean-room instead of finishing the legacy 819-file `Alexander313/Wilken/` directory:**
- Two-thirds of `Alexander313/Wilken/` is primitive-recursive `Nat.Partrec.Code` / `Program` compiler boilerplate for 3-1-3's knowing-machine arithmetic, which `logic-unity` does NOT need.
- Work directly on Mathlib `Ordinal.{0}` and `logic-unity`'s existing pure-`R₂` interface (`presents (· ≤ 2) false rows`, `RnSignedCore313`, `RnCarlson313`, `RnII3Canonical313`, `RnKappaIndex`). You may read pure-ordinal ideas from `Alexander313/Wilken/` if genuinely helpful, but do NOT import legacy `Alexander313/Wilken/` `Partrec`/`Program` files or modify `lakefile.toml` / `check_313_sources.py`.

## Strict Non-Overlap Boundary (CRITICAL — other agents are active concurrently!)
Do **NOT** redo or overlap work owned by other lanes:
- **Do NOT touch `gain 2` / `KPRoot` / `blockRoot` / `O*Gain2*`.**
- **Do NOT redo Gemini Web's pure-$R_2$/$R_3$ deliveries** (already finished in `_Inbox/gemini/logic-unity/` and being integrated separately):
  - `RnCarlsonWilkenTracking` (Wilken 2021 Lemmas 3.1, 3.2(1)-(2), unique greatest `<₂`-predecessor, unique maximal tracking-sequence eq. (1)),
  - `RnKappaRecursion` (abstract `κ`-enumeration normal recursion, hard-wall shifts, pure-$R_1$ calibration),
  - `RnTernaryOmegaSq` / `RnAckermannVeblen` / `RnSmallVeblenOrdinal` (Veblen lower bounds on `canonicalAnswer 2`),
  - `RnBeyondCore*` (`coreBound · ω^ω`, `coreBound · (ω^ω + ω) + 1`, `coreBound · (ω^ω · 2)`).
- **Do NOT touch Claude's lanes:** `RnUpperWitness*`, `HardyVeblen*`, `RnNodeFaithful*`.
- **Write ONLY** new files matching `lean/LogicUnity/CrossRepo/Wilken2021*.lean` and `lanes/wilken2021/W1-theta-core/REPORT.md`.

## Concrete Objectives for Session W1
Build the **ordinal-only foundation of Wilken 2021 §2 & §4** so that subsequent sessions (`W2`, `W3`, ...) plug straight into `RnSignedCore313` to prove **Wilken 2021 Theorem 4.2 (`coreBound = 1^∞ = ψ(Ω_ω)` and `unmarkedOrderType = coreBound`)** and beyond-core tracking-chain calibration:

1. **Read the exact definitions in Wilken 2021 §2** (`2021-pure-sigma2-elementarity-beyond-the-core.txt`: $\Omega_\tau$, Skolem-hull / collapsing functions $\vartheta_\tau$ or Buchholz $\psi_\tau$ over $\Omega_\omega$, cardinal/additive normal forms, $\chi$, localization / fine localization, and $1^\infty = \vartheta_0(\Omega_\omega)$). Cross-check every definition carefully (Wilken's papers occasionally have small slips in examples; follow governing definitions and report any discrepancy honestly).
2. **Formalize the clean-room ordinal collapsing system (`Wilken2021Collapse.lean` / `Wilken2021Theta.lean`):**
   - Construct the ordinal-only $\vartheta_\tau$ (or $\psi_\tau$) hierarchy for finite levels $\tau < \omega$ (cardinals $\Omega_n = \aleph_n$ / $\omega_n$, Skolem hulls $C_\tau(\alpha, \beta)$, collapsing functions $\vartheta_\tau(\alpha)$ / $\psi_\tau(\alpha)$, and the target ordinal `wilkenOneInf := θ 0 (Ω_ω)` / `ψ_0(Ω_ω)`), proving unconditionally in ZFC (`[propext, Classical.choice, Quot.sound]` only):
     - existence & countability / regularity bounds ($\vartheta_0(\alpha) < \Omega_1$, $\vartheta_n(\alpha) < \Omega_{n+1}$),
     - monotonicity / injectivity / comparison laws on normal-form terms (the core arithmetic of Wilken §2 without any `Partrec` coding!),
     - exact structural properties needed for Wilken's localization (`k_τ`, coefficient sets, principal decomposition).
3. **Begin the bridge to pure `R₂` (`Wilken2021R2Bridge.lean`):**
   - Formulate and prove the first clean semantic bridge lemmas connecting `Wilken2021Theta` (its ordinal normal forms / localization / collapse levels) to `presents (· ≤ 2) false rows` and `coreBound` (`RnSignedCore313` / `RnCarlson313`), e.g. characterizing finite `<₂`-chains or level-1/level-2 reflection in terms of $\vartheta_0$/$\vartheta_1$, or proving the first concrete bound/correspondence toward `coreBound = wilkenOneInf`!

## Build & Verification Instructions
- Keep modules focused (~150–400 lines each) and compile each with:
  `cd /home/other/storage/projects/palace2/projects/logic-unity/lean && lake build LogicUnity.CrossRepo.Wilken2021<Name>`
  (if `lake` is not on PATH, use `/home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake`).
- Include `#print axioms` on every final public theorem and verify ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`.
- End by writing `lanes/wilken2021/W1-theta-core/REPORT.md` containing:
  - exact list of created files and compiled theorems,
  - verbatim `#print axioms` output,
  - honest grading (`[Lean]`, `[paper]`, `[open]`),
  - any discrepancy found in Wilken 2021, and
  - a crisp single next step for Session `W2`.
