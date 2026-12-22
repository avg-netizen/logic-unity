1. **Built:** `Wilken2021Chi.lean` (753 lines) and `Wilken2021Upsilon.lean` (510 lines) compile together with no errors and no warnings from either file. There is no `sorry`, `admit` or `native_decide`, and all 119 `#print axioms` lines show only `[propext, Classical.choice, Quot.sound]`.
2. **`χτ` and `̺τ` (Lean-checked):**
   - **Def 3.3:** `χτ` follows the recursion as a step-by-step walk, so it needs no termination proof. All four clauses of the definition are exact rewrite lemmas, valid for every ordinal.
   - **Lemma 3.5(a):** five of its six values hold (the `λτα` one needs W5), all proved from one lemma, `χτ(ω^x) = χτ(x)` for `x < Ω₁`.
   - **Def 3.11 / Lemma 3.12:** `̺τ` is defined and `̺τα ≤ τ·logend(α)` is proved, with the exact gap.
   - **Def 3.15:** the extended values at `τ^∞` are defined.
   - **Uniqueness of `end(x)`**, which W4 had left open, is now proved.
3. **`τ^∞` and `υ` (Lean-checked):**
   - `baseΩ 1 = stdΩ`, and `infOp 1 = oneInf stdΩ`.
   - `infOp τ` is an epsilon number above `τ`, and countable when `τ` is.
   - `upsilon` is a normal function, and every `υ_ξ` with `ξ > 0` is an epsilon number.
   - Every ordinal lies in exactly one segment `[υ_ξ, υ_{ξ+1})`.
   - `υ_{ω²}` is defined.
4. **Not done:**
   - That `χτ` is the *only* function satisfying Def 3.3 on `Tτ` is not Lean-checked; I have a paper argument only, and nothing in this lane depends on it.
   - Lemma 3.12's height bound needs `htτ`, which isn't formalized.
   - The paper's claim that `τ^∞` is always some `υ_ξ` is a base-change statement and isn't proved.
   - Lean-checked discrepancy: Lemma 3.5(a)'s `logend` clause fails at `τ = 1`, so the paper's assumption `τ ∈ E` can't be relaxed.
5. **Next step (W7):** once W5 delivers `π_{σ,τ}`, prove Lemma 3.4 (`χσ ∘ π_{σ,τ} = χτ`) by showing `π` commutes with one step of the `χ` walk, then define `µ` (Def 3.6). The full statements and grading are in `lanes/wilken2021/W6-chi-upsilon/REPORT.md`.
