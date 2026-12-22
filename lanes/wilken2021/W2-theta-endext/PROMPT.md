# Lane W2 — Wilken 2021 §2.1 Completion: `α*`/`Pⁿₘ` Comparison, Theorem 2.13, and End-Extension (Lemma 2.15 / Thm 2.18 / Cor 2.19)

Read `lanes/claudep/RULES.md` first (no `rm`, no `git commit`/`push`/`add`, build only your own modules with `lake build`, zero `sorry`/`native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).

## Verified Starting State (`W1`, integrated as `A-R1104`)
Read `lanes/wilken2021/W1-theta-core/REPORT.md` and import from:
- `LogicUnity.CrossRepo.Wilken2021Hull` (`Ladder`, `Hull`, `Hull.mono`, `Hull.congr`, `Hull.exists_bound`, etc.)
- `LogicUnity.CrossRepo.Wilken2021Theta` (`theta`, `C`, `theta_eq_step`, `lt_theta_iff`, `theta_not_mem`, `theta_principal`, `theta_lt_of_mem`, `theta_zero`, `theta_one`, etc.)
- `LogicUnity.CrossRepo.Wilken2021OneInf` (`bigTheta`, `thetaSup`, `oneInf`, `thetaSup_lt`, `oneInf_lt`, etc.)
- `LogicUnity.CrossRepo.Wilken2021R2Bridge` (`stdLadder`, `stdΩ`, `first_band`)

Do NOT edit the existing `W1` files (`Wilken2021{Hull,Theta,OneInf,R2Bridge}.lean`) unless an API helper is strictly missing; prefer creating new `Wilken2021*.lean` modules importing them.

## Primary Source
`/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — specifically §2.1 (lines 466–788): Lemma 2.3(c), Lemma 2.4, Def 2.9–Lemma 2.11, Theorem 2.13, Lemma 2.15–Cor 2.19.

## Strict Non-Overlap Boundary
- Write ONLY new files matching `lean/LogicUnity/CrossRepo/Wilken2021*.lean` (namespace `LogicUnity.CrossRepo.Wilken2021`) and `lanes/wilken2021/W2-theta-endext/REPORT.md`.
- Do NOT touch `O*Gain2*`, `Rn*`, `HardyVeblen*`, `TransfiniteVeblenCodeOrder`, `EffectiveSelfIndexedEpsilonOrder`, or `lakefile.toml`.
- Keep everything **clean-room, ordinal-only** (no `Partrec`/`Program` boilerplate, no legacy `Alexander313/Wilken/` imports).

## Concrete Objectives for Session W2
Finish **Wilken 2021 §2.1** cleanly so Session `W3` can start directly on §2.2 Localization:
1. **Normal-form & comparison machinery (Def 2.9, Lemma 2.3(c), Lemma 2.10, Lemma 2.11) — e.g. `Wilken2021Compare.lean`:**
   - Lemma 2.3(c): additive normal form closure of `Cⁿₘ(α, β)` (each ANF summand of `x ∈ Cⁿₘ(α, β)` lies in `Cⁿₘ(α, β)`).
   - Def 2.9 & Lemma 2.10: define the finite/bounded parameter sets (`Pⁿₘ` / `kⁿₘ` / `α*` as defined in Wilken 2021 §2.1), prove injectivity of `ϑⁿₘ` on collapsed arguments, and prove the full comparison criterion (Lemma 2.10(c, d): `ϑⁿₘ(α) < ϑⁿₘ(γ) ↔ ...`).
   - Lemma 2.11: `Cⁿₘ(α, β) ∩ Ωₘ₊₁` is an ordinal (or the exact hull-initial-segment / monotonicity property used in Theorem 2.13 and Lemma 2.15).
   - Lemma 2.4 (full version for arbitrary `α`, if needed by Lemma 2.15 / §2.2; otherwise prioritize what Lemma 2.15 and Theorem 2.18 directly consume).
2. **Term/hull closure & End-Extension (Theorem 2.13, Lemma 2.15, Cor 2.16, Theorem 2.18, Cor 2.19) — e.g. `Wilken2021EndExt.lean`:**
   - **Theorem 2.13:** `Tⁿₘ ∩ Ωₘ₊₁ = θⁿₘ` (where `Tⁿₘ := Cⁿₘ(0, Ωₘ₊₁)` or Wilken's exact Def 2.12 set).
   - **Lemma 2.15 (End-extension):** `theta Ω (n+1) m α = theta Ω n m α` and hull agreement on `θⁿₘ₊₁` for `α < thetaSup Ω n (m+1)`.
   - **Cor 2.16, Theorem 2.18, Cor 2.19:** monotonicity of `thetaSup Ω n m` in `n`, definition of the single direct-limit function `ϑₘ` (`thetaLim Ω m`) on `θₘ₊₁ = ⨆ n, thetaSup Ω n (m+1)`, `Tₘ ∩ Ωₘ₊₁ = θₘ`, and `oneInf = ⨆ n, ϑ₀(ϑ₁(⋯ϑₙ(0)⋯))`.

## Build & Verification
- Build each new module with:
  `cd /home/other/storage/projects/palace2/projects/logic-unity/lean && /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build LogicUnity.CrossRepo.Wilken2021<Name>`
- Put `#print axioms` at the bottom of each new module for every public theorem and verify ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`, zero linter warnings.
- Write `lanes/wilken2021/W2-theta-endext/REPORT.md` with exact theorem statements, verbatim `#print axioms`, honest grading (`[Lean]`/`[paper]`/`[open]`), any paper discrepancies noticed, and a crisp single next step for `W3` (targeting §2.2 Localization).
