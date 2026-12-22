# W11 — Wilken 2021 §2.3 Cofinality Characterization of `ᾱ` (Lemma 2.50(1,3,4)) & Counterexample

Session date: 2026-12-16 (Astra 6.3 medium, 85 turns, 17m06s, $1.95; hit `max_turns_reached` with an unclosed draft comment at lines 494–566, trimmed and verified via `lake build` by coordinator).

## File created
- `lean/LogicUnity/CrossRepo/Wilken2021Cof.lean` (493 lines, 10 public theorems). *(Note: 18-line scratch probe `Wilken2021CofLimit.lean` is excluded from commits.)*

## Verification
- `grep -rnE '\b(sorry|admit|native_decide|set_option)\b|^axiom\b'` → 0 matches.
- `lake build LogicUnity.CrossRepo.Wilken2021Cof` → `Build completed successfully (967 jobs)`, **0 warnings/errors**.
- All **10** `#print axioms` checks depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Public theorems (`[Lean]`, namespace `LogicUnity.CrossRepo.Wilken2021`)
- `bar_rank_ge`, `bar_rank_lt`: exact uncollapsed cofinality rank (`cofRank Ω x = argD Ω x + zetaDeg Ω x`) characterization of `bar Ω x` (`cofRank x ≤ cofRank (bar x)` and `cofRank y < cofRank x` for `y ∈ (bar x, x)`).
- `lambdaOp_raise`: `∃ n, IT Ω A n (cofRank Ω y) (baseT G A (lambdaOp Ω G y))` for `y < x = A 0`.
- `bar_lambda_eps_ge`, `bar_lambda_eps_lt`: **Lemma 2.50(1) (`α ∈ E` case)** — `bar x ∈ E`, `λ^τ_x ≤ π_{bar x, x}⁻¹(λ^τ_{bar x})`, and `π_{y, x}⁻¹(λ^τ_y) < λ^τ_x` for every `y ∈ (bar x, x) ∩ P`.
- `bar_lambda_ge`, `bar_lambda_lt`: **Lemma 2.50(1) (`α ∉ E` case)** — exact `bar_lambda_lt` for `y ∈ (bar x, x) ∩ P`, and `bar_lambda_ge` under the exact necessary condition `argD Ω (bar x) = 0 ∨ zetaDeg Ω x ≤ bar x`.
- `bar_trans`: **Lemma 2.50(3)** — `bar Ω y = bar A y` for `y ∈ (α, α⁺) ∩ P`.
- `fineLoc_trans`: **Lemma 2.50(4)** — `fineLoc Ω y` is the concatenation of `fineLoc Ω α` and `fineLoc A y`.
- `bar_lambda_counterexample`: **Lean-verified paper discrepancy** showing the literal unraised `α ∉ E` clause of Lemma 2.50(1) fails already above `a = ϑτ(Ω₁)` (`x = ω^(a + ω^(a+1))` has `bar x = a ∈ E`, `λ^τ_a = a < a + 1 = λ^τ_x`, while the uncollapsed `cofRank` inequality holds).

## Open (queued for W13)
- Full Lemma 2.48(e) (`Δ > 0` case) and Lemma 2.49 (cofinality supremum of `λ^τ_α`).
