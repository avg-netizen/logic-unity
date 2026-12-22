# Lane W4 — Wilken 2021 §2.2 Fine Localization (Lemma 2.30, Def 2.34–Def 2.42) and §2.3 Base Transformation Start

Read `lanes/claudep/RULES.md` first (no `rm`, no `git commit`/`push`/`add`, build only your own modules with `lake build`, zero `sorry`/`native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).

## Verified Starting State (`W1`–`W3`, integrated as `A-R1104`, `A-R1107`, `A-R1109`)
Read `lanes/wilken2021/W3-localization/REPORT.md` (especially its "Single next step for W4" and Remark 2 on `Sub` vs `Parτ`) and import from:
- `LogicUnity.CrossRepo.Wilken2021Localization` (transitively imports `Hull`, `Theta`, `OneInf`, `Compare`, `Segment`, `EndExt`, `Limit`, `LimCompare`, `Subterm` — ALL of §2.1, Lemma 2.26, Def 2.23 / Rem 2.25.3, Lemma 2.29, Lemma 2.31, Def 2.32 `loc`, Lemma 2.33(a,b,c), Lemma 2.35!).
- Do NOT edit `W1`–`W3` files unless strictly necessary; create new `Wilken2021*.lean` modules importing `Wilken2021Localization`.

## Primary Source
`/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`:
- Lemma 2.30 & §2.2 Fine Localization: lines 789–933 (Lemma 2.30, Def 2.34 `ᾱ`, Lemmas 2.36–2.37, Def 2.38 fine localization, Lemmas 2.39–2.41 `log` — pay careful attention to Wilken's note "Lemma 2.41 (corrected 4.10)"!, Def 2.42 `ζ`).
- §2.3 Base transformation, cofinality operators, and translation: lines 934–1150 (read cleanly so you either start §2.3 in W4 or leave an exact blueprint for W5).

## Strict Non-Overlap Boundary
- Write ONLY new files matching `lean/LogicUnity/CrossRepo/Wilken2021*.lean` (namespace `LogicUnity.CrossRepo.Wilken2021`) and `lanes/wilken2021/W4-fine-loc-base/REPORT.md`.
- Keep everything **clean-room, ordinal-only** (no `Partrec`/`Program` boilerplate, no legacy `Alexander313/Wilken/` imports, no `lakefile.toml` edits).

## Concrete Objectives for Session W4
1. **Finish ALL of §2.2 Fine Localization (`Wilken2021FineLoc.lean`):**
   - **Lemma 2.30** at `m = 0` (following W3's exact roadmap: `η = sup_{σ<η} ϑτ(Δ+σ) ↔ η = ϑτ(Γ+ρ)` with `Γ > Δ` and `η > Δ*`).
   - **Def 2.34 (`ᾱ`), Lemmas 2.36–2.37**: upper/fine-localization predecessor and its exact bounds.
   - **Def 2.38 (fine localization)** and **Lemmas 2.39–2.40**: subsequence relation with ordinary localization `loc`, lexicographic order equivalence on fine localizations (using W3's `descent` + `arg_lt_of_between` pattern).
   - **Lemma 2.41 (`log`) & Def 2.42 (`ζ`)**: check Wilken's corrected statement carefully and formalize the exact properties consumed by §2.3 and §3!
2. **If turns/momentum remain cleanly after §2.2, start §2.3 (`Wilken2021BaseChange.lean`):**
   - Define `Parτ` (Def 2.43 / Def 2.23 with proper `< τ` atomicity as flagged by W3 Remark 2) and begin base transformation (`b_τ` / translation between ladders `Ω` with base `τ` and `τ'`) — otherwise stop cleanly at the end of §2.2 with a crystal-clear handoff for `W5` (§2.3 Base transformation, cofinality, and translation).

## Build & Verification
- Build each new module with:
  `cd /home/other/storage/projects/palace2/projects/logic-unity/lean && /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build LogicUnity.CrossRepo.Wilken2021<Name>`
- Put `#print axioms` at the bottom of each new module for every public theorem and verify ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`, zero linter warnings.
- Write `lanes/wilken2021/W4-fine-loc-base/REPORT.md` with exact theorem statements, verbatim `#print axioms`, honest grading (`[Lean]`/`[paper]`/`[open]`), any paper discrepancies noticed (especially around Lemma 2.41!), and a crisp single next step for `W5`.
