# Lane W3 — Wilken 2021 §2.2: Limit-Level Comparison (Lemma 2.26), Epsilon Characterization (Lemma 2.29), and Localization (Def 2.32–Lemma 2.42)

Read `lanes/claudep/RULES.md` first (no `rm`, no `git commit`/`push`/`add`, build only your own modules with `lake build`, zero `sorry`/`native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).

## Verified Starting State (`W1`–`W2`, integrated as `A-R1104` & `A-R1107`)
Read `lanes/wilken2021/W2-theta-endext/REPORT.md` and import from:
- `LogicUnity.CrossRepo.Wilken2021Limit` (transitively imports `Hull`, `Theta`, `OneInf`, `Compare`, `Segment`, `EndExt` — ALL of §2.1 through Theorem 2.13, Lemma 2.15, Theorem 2.18, Cor 2.19, Conv 2.20, `TLim_zero_iff_lt_oneInf`!).
- Do NOT edit `W1`–`W2` files unless strictly necessary; create new `Wilken2021*.lean` modules importing `Wilken2021Limit`.

## Primary Source
`/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`:
- §2.1 end: Def 2.21–Lemma 2.26 (lines 715–788)
- §2.2 Localization: Lemma 2.28–Lemma 2.42 (lines 789–933)
- Peek at §2.3 opening (lines 934–980) only to frame `W4`'s handoff cleanly.

## Strict Non-Overlap Boundary
- Write ONLY new files matching `lean/LogicUnity/CrossRepo/Wilken2021*.lean` (namespace `LogicUnity.CrossRepo.Wilken2021`) and `lanes/wilken2021/W3-localization/REPORT.md`.
- Keep everything **clean-room, ordinal-only** (no `Partrec`/`Program` boilerplate, no legacy `Alexander313/Wilken/` imports). Keep leveraging `W2`'s semantic hull/`star` approach wherever it avoids syntactic term-coding bloat!

## Concrete Objectives for Session W3
Build the complete **limit-level toolkit and §2.2 Localization** (for every `Ladder Ω`):
1. **Limit-level comparison & decomposition (`Wilken2021LimCompare.lean`):**
   - Define `starLim Ω m` (stabilized `star Ω n m` for large `n`) and prove its `n`-invariance on `TLim Ω (m+1)` using `K_agree` + `easy_incl`.
   - Prove **Lemma 2.26** for `thetaLim Ω m` on `TLim Ω (m+1) ∩ Ω_{m+2}`:
     - values in `P ∩ [Ωₘ, Ωₘ₊₁)`,
     - injectivity of `thetaLim Ω m`,
     - `starLim Ω m α < thetaLim Ω m α`,
     - exact `starLim`-comparison (`thetaLim Ω m α < thetaLim Ω m γ ↔ ...`),
     - unique principal/ANF decomposition of elements of `TLim Ω m` (every principal element of `TLim Ω m` in `[Ωₘ, Ωₘ₊₁)` has a unique preimage `α` under `thetaLim Ω m`, etc.).
   - Prove **Lemma 2.4** (or **Lemma 2.28 / Lemma 2.29**): `ϑ₀(Δ + η) ∈ E` characterization (and the exact multiplicative/exponential principal characterization needed by §2.2 & §2.3!).
2. **§2.2 Localization & Fine Localization (`Wilken2021Localization.lean`):**
   - Formalize Wilken 2021 §2.2:
     - **Def 2.32** (ordinary localization sequence / operator on `TLim` / `1^∞` — using semantic `starLim` and unique `thetaLim`-preimage instead of syntactic terms!),
     - **Lemmas 2.33–2.35** (monotonicity, termination/descent, path properties, order characterization via localization),
     - **Fine localization (Def 2.36–Lemma 2.42):** `χ` / fine localization / `ζ` and the exact fine-localization order/subsequence theorems used in §2.3 and §3!
   - If §2.2 is larger than one clean session, finish through **Lemma 2.35** (ordinary localization) cleanly and push as far into fine localization (2.36–2.42) as fits with zero `sorry`, leaving a razor-sharp handoff for `W4` (remainder of §2.2 + §2.3 Base transformation).

## Build & Verification
- Build each new module with:
  `cd /home/other/storage/projects/palace2/projects/logic-unity/lean && /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build LogicUnity.CrossRepo.Wilken2021<Name>`
- Put `#print axioms` at the bottom of each new module for every public theorem and verify ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`, zero linter warnings.
- Write `lanes/wilken2021/W3-localization/REPORT.md` with exact theorem statements, verbatim `#print axioms`, honest grading (`[Lean]`/`[paper]`/`[open]`), any paper discrepancies noticed, and a crisp single next step for `W4`.
