# Lane W6 (Concurrent with W5) — Wilken 2021 §3.1 (`χ_τ`, `̺_τ`) and §1/§3.2 (`υ`-Hierarchy & `τ^∞` Ladders)

Read `lanes/claudep/RULES.md` first (no `rm`, no `git commit`/`push`/`add`, build only your own modules with `lake build`, zero `sorry`/`native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).

## CRITICAL CONCURRENCY BOUNDARY (W5 is running in parallel right now!)
**`W5` is currently running concurrently** on `Wilken2021FineLex.lean` (Lemma 2.40) and `Wilken2021BaseChange.lean` (§2.3 base transformation `π_{σ,τ}`, `ι_{τ,α}`, `λ_τ`).
- **Do NOT create, edit, or import** `Wilken2021FineLex`, `Wilken2021BaseChange`, or any §2.3 translation module!
- **Do NOT edit** any `W1`–`W4` files (`Wilken2021{Hull,Theta,OneInf,R2Bridge,Compare,Segment,EndExt,Limit,LimCompare,Subterm,Localization,FineLoc,Log}.lean`).
- **Write ONLY** `lean/LogicUnity/CrossRepo/Wilken2021Chi.lean`, `lean/LogicUnity/CrossRepo/Wilken2021Upsilon.lean`, and `lanes/wilken2021/W6-chi-upsilon/REPORT.md`.
- If a `lake build` lock is momentarily held by `W5`, wait a few seconds and retry (per `RULES.md`).

## Verified Starting State (`W1`–`W4`, committed & built)
Import from:
- `LogicUnity.CrossRepo.Wilken2021Log` & `LogicUnity.CrossRepo.Wilken2021FineLoc` (transitively import ALL of `W1`–`W4`: `Ladder`, `thetaLim`, `TLim`, `oneInf`, `IsSupPt`, `lastSplit`, `logend`, `zetaDeg`, `lemma_2_41`, `TLim_zero_iff_lt_oneInf`, etc.)
- `LogicUnity.CrossRepo.Wilken2021R2Bridge` (`stdLadder`, `stdΩ`)

## Primary Source
`/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`:
- §1 Def 1.5 & Theorem 1.8 (`υ`-sequence): lines 270–370
- §3.1 `χ_τ` and `̺_τ`: lines 1254–1375 (Def 3.3, Lemma 3.5(a), Def 3.11, Lemma 3.12, Def 3.15).

## Concrete Objectives for Session W6 (zero dependency on §2.3!)
1. **`Wilken2021Chi.lean` — Indicator function `χ_τ` (Def 3.3) and `̺_τ` (Def 3.11):**
   - Formalize **Def 3.3 (`chi Ω` and `chiDual Ω`)** cleanly on `TLim Ω 0` (for every `Ladder Ω` with `Ω 0 ∈ E₁`, or general `Ladder Ω` as cleanly as possible):
     - `chi Ω ξ = 0` for `ξ < Ω 0`,
     - `chi Ω (Ω 0) = 1`,
     - `chi Ω (η + ξ) = chi Ω ξ` for normal-form sums `η + ξ > Ω 0` (via `lastSplit`),
     - for `ϑ_i(Δ + η)` (`i < ω`, `η < Ω_{i+1} ∣ Δ`, `Δ + η > 0` if `i = 0`): `chi Ω Δ` if `IsSupPt` (at level `i`!) or `logend η = 0`, else `chi Ω (Δ + η)`.
     - Make sure the well-founded recursion on `TLim` (using `Sub` / ordinal or term descent, or `thetaLim` unique preimage!) is 100% clean and proves all four defining equations of Def 3.3 as exact rewrite lemmas!
   - Prove the base-change-independent parts of **Lemma 3.5(a)**:
     - `chi (β + α) = chi α` (for `β < oneInf Ω`, `α = ϑτ(Δ+η) > τ`),
     - `chi (logend α) = chi α`,
     - `chi (ω ^ α) = chi α`,
     - `chi (β * α) = chi α` (`0 < β < oneInf Ω`),
     - `chi ((1/β) * α) = chi α` (or exact left-division form `β * γ = α` for principal `β < α`).
     *(Leave `chi (λ_τ α)`, Lemma 3.4, and Lemma 3.5(b) for W7 after W5 delivers `π_{σ,τ}` / `ι_{τ,α}` / `λ_τ`.)*
   - Formalize **Def 3.11 (`rhoOp Ω` = `̺_τ`)** for `α < oneInf Ω` (`logend α = λ + k` with `λ` limit-or-zero, `k : ℕ`: `̺_τ α = τ * (λ + (k - chi Ω λ))`) and prove **Lemma 3.12** (`rhoOp Ω α ≤ Ω 0 * logend α`, plus basic monotonicity / successor / limit formulas!).
2. **`Wilken2021Upsilon.lean` — The `υ`-Hierarchy and `τ^∞` Operator across All of `Ord`:**
   - For **any** `τ : Ordinal.{0}` with `τ = 1 ∨ ω ^ τ = τ` (i.e., `τ ∈ E₁`), construct a canonical `Ladder (baseΩ τ)` with `baseΩ τ 0 = τ` and `baseΩ τ (k + 1) = (Cardinal.aleph (Order.succ ...)).ord` (specifically, choose regular cardinals `Ω_{k+1} = (Cardinal.succ (max ℵ₀ (card τ)) ...)` or the iterated cardinal successor `nextReg` so `baseΩ τ 1 = (max ℵ₀ (card τ)).succ.ord` — wait: check `stdLadder`! For `τ < ω₁`, `baseΩ τ (k+1) = ω_{k+1}` agrees identically with `stdΩ` at `τ = 1`! Check that `baseΩ 1 = stdΩ`!).
   - Define `infOp (τ : Ordinal.{0}) : Ordinal.{0} := oneInf (baseΩ τ)` (`τ^∞`) and prove:
     - `infOp 1 = oneInf stdΩ`,
     - `τ < infOp τ`,
     - `infOp τ` is an epsilon number (`ω ^ infOp τ = infOp τ`, hence `infOp τ ∈ E₁`!),
     - `infOp τ` is countable whenever `τ < ω₁` (in fact `infOp τ < (max ℵ₀ τ.card).succ.ord`).
   - Define **`upsilon : Ordinal.{0} → Ordinal.{0}`** by transfinite recursion (`Ordinal.limitRecOn`):
     - `upsilon 0 = 0`,
     - `upsilon 1 = infOp 1 = oneInf stdΩ`,
     - `upsilon (ξ + 1) = infOp (upsilon ξ)` for `ξ > 0` (and `infOp 1` at `ξ = 0`),
     - `upsilon λ = ⨆ ξ < λ, upsilon ξ` for limit `λ`.
   - Prove the foundational laws of `upsilon`:
     - `upsilon_strictMono`, `upsilon_isNormal` (normal function on `Ordinal.{0}`!),
     - `upsilon_one : upsilon 1 = oneInf stdΩ`,
     - `upsilon_succ_eps : ∀ ξ, ω ^ upsilon (ξ + 1) = upsilon (ξ + 1)` (every successor `υ_{ξ+1}` is an epsilon number, and every nonzero `υ_ξ` is an epsilon number!),
     - **Unique `υ`-segment decomposition** for every `α > 0`: either `∃ λ, IsSuccLimit λ ∧ α = upsilon λ`, or `∃! ξ, upsilon ξ ≤ α ∧ α < upsilon (ξ + 1)` (with `α ∈ [υ_ξ, (υ_ξ)^∞)` for `ξ > 0` and `[0, 1^∞)` for `ξ = 0`!).
     - Note `upsilon_omega_sq` (`υ_{ω²}` — Wilken 2020's least `<₃`-source landmark!) is now formally defined in Lean!

## Build & Verification
- Build ONLY your own two modules:
  `cd /home/other/storage/projects/palace2/projects/logic-unity/lean && /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build LogicUnity.CrossRepo.Wilken2021Chi LogicUnity.CrossRepo.Wilken2021Upsilon`
- Put `#print axioms` at the bottom of each module for every public theorem and verify ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`, zero linter warnings.
- Write `lanes/wilken2021/W6-chi-upsilon/REPORT.md` with exact theorem statements, verbatim `#print axioms`, honest grading (`[Lean]`/`[paper]`/`[open]`), and a crisp single next step for `W7` (merging `W5` + `W6` to finish §3.1 `μ_τ`, Lemmas 3.4–3.14!).
