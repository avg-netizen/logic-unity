# Row 35 (`limit-three`): Limits of `≤₃`-successors with a `≤₂`-successor need not be `≤₃`-successors

**Date:** 2026-12-25 · **Module:** `LogicUnity.CrossRepo.GeminiPatOrdLimitThree` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiPatOrdLimitThree.lean`) · **Build:** `EXIT=0` via `/srv/vault/projects/gemini-mcp/bin/lean -j2`

## Main theorem (exact Lean statement, all hypotheses)

```lean
theorem rowThree_limit_with_rowThree_succ_false {R : Rows} {A : ℕ → Prop}
    (hR : presents A false R) (h1 : A 1) (h2 : A 2) (h3 : A 3) :
    ∃ a β γ : O, a < β ∧ β < γ ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ) ∧
      R 3 β γ ∧ R 2 β γ ∧
      ¬ R 3 a β

theorem rowThree_limit_with_rowTwo_succ_false_canon3 :
    let R := canon (· ≤ 3) false
    ∃ a β γ : O, a < β ∧ β < γ ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ) ∧
      R 2 β γ ∧
      ¬ R 3 a β

theorem rowM_limit_with_rowK_succ_false {R : Rows} {A : ℕ → Prop}
    (hR : presents A false R) {m k : ℕ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hA : ∀ r, 1 ≤ r → r ≤ m → A r) :
    ∃ a β γ : O, a < β ∧ β < γ ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ) ∧
      R k β γ ∧
      ¬ R m a β
```

**Verdict:** This **settles the question of Row 35 (`limit-three`) in the negative** [Lean]: in every pure presentation with rows 1–3 (including `canon (· ≤ 3) false`), a limit of `≤₃`-successors of a point `a` that itself has a strict `≤₂`-successor (and even a strict `≤₃`-successor) need **not** be a `≤₃`-successor of `a`, so no sound "limit of `≤₃`-successors with a `≤₂`-successor" rule exists.

## What is still open

- **The pair `(P, A)` of `pattern-order/NOTE.md` section 8:** whether `e(A) < e(P)` or `e(A) = e(P)` for `P = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,3,0)` and `A = (0,0,0)(1,1,1)(2,2,0)` remains open; our counterexample shows that the conjectured limit rule cannot supply `p₀ ≤₃ p₁`, but does not by itself decide whether `e(A) = e(P)` or `e(A) < e(P)` for another reason.
- **Complete sound rule set for order 3 (`C₃` with a new rule):** remains open; any complete rule system for order 3 must go beyond `D, W, R, T⁺` without adding the refuted limit rule.
- **Additive presentations (`b = true`):** `not_rowM_at_least_limit` [Lean] proves the same minimality obstruction for both pure (`b = false`) and additive (`b = true`) presentations conditional on `LimitOfRowMWithSucc R m k` being nonempty; unconditional non-emptiness is proved here only for pure presentations (`b = false`).

## `#print axioms` output

```text
'LogicUnity.CrossRepo.GeminiPatOrdLimitThree.not_rowM_at_least_limit' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitThree.rowM_limit_with_rowK_succ_false' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitThree.rowThree_limit_with_rowThree_succ_false' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitThree.rowThree_limit_with_rowTwo_succ_false_canon3' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitThree.rowM_closed_right_of_cofinal_rowSubTwo' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitThree.rowThree_closed_right_of_cofinal_rowOne' depends on axioms: [propext, choice, Quot.sound]
```

## Proof idea and sharp boundary

1. **Minimality obstruction (`not_rowM_at_least_limit`) [Lean]:** Fix `m ≥ 3` and `1 ≤ k ≤ m`, and let `S = LimitOfRowMWithSucc R m k` be the set of ordinals `β` that are limits of `≤_m`-successors of some `a < β` and have a strict `≤_k`-successor `γ > β`. If `S` is nonempty, let `β = min S` with witness `a < β < γ`. The sentence `φ_m := ∃ x ∀ q ∃ δ (q < δ ∧ R m x δ)` is `Σ₃` (3 quantifier blocks, parameter-free) and holds in `β` (witnessed by `x = a`). If `R m a β` held, `φ_m` would reflect down to `a`, giving `x₀ < a` with cofinally many `≤_m`-successors in `a`; since `a` already has a strict `≤_m`-successor `δ₁ ∈ (a, β)` (hence a strict `≤_k`-successor), `a ∈ S`, contradicting `a < β = min S`.
2. **Non-emptiness (`limitOfRowMWithSucc_nonempty_pure`) [Lean]:** The 5-point pattern `P_m` (`patternP m`, which for `m = 3` is `P` of `pattern-order/NOTE.md` section 8) is a valid order-`m` pattern. Its canonical covering (`canonicalValue_spec`) transfers to every pure presentation `presents A false R` via `all_row_coreAgreement_N`, giving `p₀ < p₁ < p₂ < p₃ < p₄` with `R m p₁ p₂`, `R 2 p₁ p₄`, and `R m p₀ p₃`. Applying `PatMat.reflect` to `R 2 p₁ p₄` reflects `p₃` cofinally below `p₁`, showing `p₁ ∈ S`.
3. **Sharp positive boundary (`rowM_closed_right_of_cofinal_rowSubTwo`, `rowThree_closed_right_of_cofinal_rowOne`) [Lean]:** Conversely, for any `presents A b R` (pure or additive) and `m ≥ 3`, if cofinally many `δ < β` satisfy both `R m a δ` and `R (m - 2) δ β` (for `m = 3`: `R 3 a δ` and `R 1 δ β`), then `R m a β` does hold, weakening `RnRowKComponents.rowK_closed_right_of_chain` from an `R (m - 1)`-chain to cofinal `R (m - 2) · β`.
