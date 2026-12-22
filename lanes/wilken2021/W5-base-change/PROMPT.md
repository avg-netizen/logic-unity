# Lane W5 — Finish Wilken 2021 §2.2 (Lemma 2.40) and Formalize §2.3 Base Transformation, Cofinality Operators, and Translation

Read `lanes/claudep/RULES.md` first (no `rm`, no `git commit`/`push`/`add`, build only your own modules with `lake build`, zero `sorry`/`native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).

## Verified Starting State (`W1`–`W4`, integrated as `A-R1104`, `A-R1107`, `A-R1109`, `A-R1110`)
Read `lanes/wilken2021/W4-fine-loc-base/REPORT.md` (especially its "Single next step for W5") and import from:
- `LogicUnity.CrossRepo.Wilken2021FineLoc` and `LogicUnity.CrossRepo.Wilken2021Log` (transitively import ALL of `W1`–`W4`: 5,230 lines, 346 verified theorems!).
- Do NOT edit `W1`–`W4` files unless strictly necessary; create new `Wilken2021*.lean` modules importing them.

## Primary Source
`/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`:
- Remainder of §2.2: Lemma 2.40 (around lines 870–910).
- All of §2.3 Base transformation, cofinality operators, and translation: lines 934–1180 (Def 2.43 `Parτ`, `Tτ[σ]`, base transformation `π_{σ,τ}`, Lemma 2.44, cofinality operators, translation `t_τ` / `h_τ`, and all lemmas of §2.3 up to §3.1!).

## Strict Non-Overlap Boundary
- Write ONLY new files matching `lean/LogicUnity/CrossRepo/Wilken2021*.lean` (namespace `LogicUnity.CrossRepo.Wilken2021`) and `lanes/wilken2021/W5-base-change/REPORT.md`.
- Keep everything **clean-room, ordinal-only** (no `Partrec`/`Program` boilerplate, no legacy `Alexander313/Wilken/` imports, no `lakefile.toml` edits).

## Concrete Objectives for Session W5
1. **Close Lemma 2.40 (`Wilken2021FineLex.lean`):**
   - Prove `lastSplit` uniqueness, finish `FineGapAt Ω β` in the first case of Def 2.34 (`β̄ = ϑτ(Δ+η') > βₙ₋₁`), and deduce full **Lemma 2.40** (`α < β ↔ FineLocLexLT Ω α β`), completing ALL of §2.2!
2. **Formalize §2.3 Base Transformation & Translation (`Wilken2021BaseChange.lean`, and split cleanly if helpful):**
   - Define `Par` with `< τ` parameters atomic (W3 Remark 2) and `Tτ[σ]` (Def 2.43).
   - Construct the base transformation `π_{σ,τ}` between ladders differing at `Ω 0` (semantically via `thetaLim`), and prove **Lemma 2.44** (`π_{σ,τ}` is a `(<, +)`-isomorphism preserving `ϑ`, `starLim`, `loc`, `bar`, `fineLoc`, `zetaDeg`, and `log`, plus its inverse/composition laws!).
   - Push as far through the remaining §2.3 cofinality/translation lemmas (up to §3.1, line 1180) as fits cleanly in this session with zero `sorry`.

## Build & Verification
- Build each new module with:
  `cd /home/other/storage/projects/palace2/projects/logic-unity/lean && /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build LogicUnity.CrossRepo.Wilken2021<Name>`
- Put `#print axioms` at the bottom of each new module for every public theorem and verify ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`, zero linter warnings.
- Write `lanes/wilken2021/W5-base-change/REPORT.md` with exact theorem statements, verbatim `#print axioms`, honest grading (`[Lean]`/`[paper]`/`[open]`), any paper discrepancies noticed, and a crisp single next step for `W6`.
