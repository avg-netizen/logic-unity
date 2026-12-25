# Row 35 (`pattern-order` §§7–8): Exact Equality `e(P_i) = e(A_i)` for All Four Open 5-Point Pairs and the Sound Limit-Source Rule

**Status**: DONE (2026-12-25 04:27 CST) — `/srv/vault/_Inbox/gemini/logic-unity/GeminiPatOrdPairPA.lean` compiles cleanly (`EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`, no `RoadFiniteProofOrder`).

## Exact Lean Statements (`LogicUnity.CrossRepo.GeminiPatOrdPairPA`)

```lean
theorem limit_source_reflection {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 3 ≤ m) (hA1 : A 1) (hA2 : A 2) (hAm : A m)
    {a₀ a₁ a₂ bnd : O} (hbnd : bnd < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hR01 : R m a₀ a₁) (hR12 : R 1 a₁ a₂) :
    ∃ p₀ : O, bnd < p₀ ∧ p₀ < a₀ ∧
      R 2 p₀ a₀ ∧
      (∀ q < a₀, ∃ δ < a₀, q < δ ∧ R m p₀ δ) ∧
      (∀ d, R 2 a₀ d → ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ)

theorem hasCoverTop_P1_iff_A1 {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 3 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) (γ : O) :
    HasCoverTop R m (patternP1 m) γ ↔ HasCoverTop R m (patternA1 m) γ
-- (Identical signatures for `hasCoverTop_P2_iff_A2`, `hasCoverTop_P3_iff_A3`, `hasCoverTop_P4_iff_A4`.)

theorem canonicalValue_P1_eq_A1 {m : ℕ} (hm : 3 ≤ m) :
    canonicalValue m (patternP1 m) = canonicalValue m (patternA1 m)
-- (Identical signatures for `canonicalValue_P2_eq_A2`, `canonicalValue_P3_eq_A3`, `canonicalValue_P4_eq_A4`.)

theorem canonicalValue_three_all_four_pairs :
    canonicalValue 3 (patternP1 3) = canonicalValue 3 (patternA1 3) ∧
    canonicalValue 3 (patternP2 3) = canonicalValue 3 (patternA2 3) ∧
    canonicalValue 3 (patternP3 3) = canonicalValue 3 (patternA3 3) ∧
    canonicalValue 3 (patternP4 3) = canonicalValue 3 (patternA4 3)
```

**Scope verdict**: This settles the open semantic question of `lanes/main/agents-2026-12-23/pattern-order/NOTE.md` §8 (and all four open 5-point pairs of §7) in full — proving `e(P_i) = e(A_i)` for all four pairs `i ∈ {1, 2, 3, 4}` and all `m ≥ 3` in every pure or additive presentation `presents A b R` — while leaving open whether adding this limit-source rule to `(D, W, R, T⁺)` yields a complete calculus for all order-3 patterns. [Lean]

**What is still open**:
- Whether `(D, W, R, T⁺)` augmented with `limit_source_reflection` (and its higher-row analogues for `k ≥ 2`) is complete for the true order-3 pattern order `e(P) ≤ e(Q)` across all finite order-3 patterns, and whether all 6+ point gaps in `NOTE.md` close under it. [conj]
- Exact decidability and characterization of the order-3 (and order-`m`) pattern-equivalence relation in `C_m` (Row 35 overall). [source]

## Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.rowTwo_closed_right_of_cofinal' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.piTwo_cofinalRowM_up' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.limit_source_reflection' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.limit_source_reflection_exists' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.hasCoverTop_P1_iff_A1' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.hasCoverTop_P2_iff_A2' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.hasCoverTop_P3_iff_A3' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.hasCoverTop_P4_iff_A4' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.canonicalValue_P1_eq_A1' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.canonicalValue_P2_eq_A2' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.canonicalValue_P3_eq_A3' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.canonicalValue_P4_eq_A4' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdPairPA.canonicalValue_three_all_four_pairs' depends on axioms: [propext, choice, Quot.sound]
```

## Proof Mechanism (General Law)

In `pattern-order/NOTE.md` §§7–8, the four open 5-point pairs `(P₁, A₁), …, (P₄, A₄)` all failed to derive `P_i ≤ A_i` under `(D, W, R, T⁺)` because `R` only reflects a single bounded subpattern below `a₀` without remembering that `p₀` is a *limit* of `R m`-successors up to `a₀`, and hence up to any `R 2`-successor of `a₀`. [source]

Three general laws in `GeminiPatOrdPairPA.lean` hold in **every** presentation `presents A b R` (`b : Bool`, both pure and additive) with `A 1, A 2, A m` (`m ≥ 3`):
1. **Right limit-closure of `R 2` (`rowTwo_closed_right_of_cofinal`)**: If `p₀ < a₀` and `a₀` is a limit of `R 2`-successors of `p₀`, then `R 2 p₀ a₀` (every `Σ₂`-formula with parameters `< p₀` true at `a₀` already holds at some `δ ∈ (p₀, a₀)` with `R 2 p₀ δ`, hence reflects to `p₀`). [Lean]
2. **`Π₂`-upward transfer (`piTwo_cofinalRowM_up`)**: Being a limit of `R m`-successors of `p₀` is a `Π₂` property `∀ q ∃ δ (q < δ ∧ R m p₀ δ)` with parameter `p₀ < a₀`, so `R 2 a₀ d` transfers it upward from `a₀` to `d`. [Lean]
3. **Limit-Source Reflection (`limit_source_reflection`)**: Given `a₀ < a₁ < a₂` with `R m a₀ a₁` and `R 1 a₁ a₂`: `R 1 a₁ a₂` reflects `a₁` to show `a₁` is a limit of `R m`-successors of `a₀`; `R m a₀ a₁` (`m ≥ 3`) reflects the `Σ₃` sentence `∃ x > bnd, ∀ q ∃ δ > q, R m x δ` from `a₁` down to `a₀`, yielding `p₀ ∈ (bnd, a₀)` with cofinal `R m`-successors in `a₀`; laws (1)–(2) give `R 2 p₀ a₀` and cofinal `R m p₀ ·` in every `d` with `R 2 a₀ d`. [Lean]

Applying law (3) to any covering `(a₀, a₁, a₂)` of `A₁, A₂, A₃` (where `R 2 a₀ a₂` holds) at `d = a₂, q = a₁` produces `p₃ ∈ (a₁, a₂)` with `R m p₀ p₃` and `R 1 a₁ p₃` (via `rowOne_between`), extending `(a₀, a₁, a₂)` to a covering `(p₀, a₀, a₁, p₃, a₂)` of `P₁, P₂, P₃` with the same top `a₂`. For `A₄` (where `R 2 a₀ a₁` holds), applying law (3) at `d = a₁, q = a₀` produces `p₂ ∈ (a₀, a₁)` with `R m p₀ p₂` and `R 1 a₀ p₂`, giving `(p₀, a₀, p₂, a₁, a₂)` covering `P₄` with the same top `a₂`. [Lean]
