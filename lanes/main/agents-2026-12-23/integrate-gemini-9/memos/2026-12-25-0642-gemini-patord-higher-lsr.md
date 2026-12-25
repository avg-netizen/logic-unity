# Row 35 (`pattern-order`, §8): All-Order Limit-Source Reflection (`m ≥ r + 3`) and Order-4 Counterexample `(Q_m, B_m)` Refuting `C₄`

**File:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiPatOrdHigherLSR.lean` (`LogicUnity.CrossRepo.GeminiPatOrdHigherLSR`), checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2` (exit code 0, zero warnings).

## Exact Lean Statements of the Main Theorems `[Lean]`

```lean
theorem limit_source_reflection_general {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {r m : ℕ} (hm : r + 3 ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j)
    {bnd a₀ a₁ a₂ : O} (hbnd : bnd < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hR01 : R m a₀ a₁) (hR12 : R (r + 1) a₁ a₂) (hcof12 : CofChain R r a₂ a₁) :
    ∃ p₀, bnd < p₀ ∧ p₀ < a₀ ∧
      (∀ q < a₀, ∃ δ < a₀, q < δ ∧ R m p₀ δ ∧ CofChain R r a₀ δ) ∧
      R (r + 2) p₀ a₀ ∧
      (∀ d, R (r + 2) a₀ d →
        ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ ∧ CofChain R r d δ)

theorem limit_source_reflection_rowTwo {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 4 ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j)
    {bnd a₀ a₁ a₂ : O} (hbnd : bnd < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hR01 : R m a₀ a₁) (hR12 : R 2 a₁ a₂) :
    ∃ p₀, bnd < p₀ ∧ p₀ < a₀ ∧ R 3 p₀ a₀ ∧
      (∀ d, R 3 a₀ d → ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ ∧ R 1 δ d)

theorem hasCoverTop_Q_iff_B {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 4 ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) (γ : O) :
    HasCoverTop R m (patternQ m) γ ↔ HasCoverTop R m (patternB m) γ

theorem canonicalValue_Q_eq_B {m : ℕ} (hm : 4 ≤ m) :
    canonicalValue m (patternQ m) = canonicalValue m (patternB m)

theorem Q4_covers_B4 : Pat.Covered B4 Q4
theorem Q4_not_strict_B4 {S : Pat 4} (hS : Pat.Stage Q4 S) : ¬ Pat.StrictCovered B4 S
theorem B4_not_covers_Q4 {S : Pat 4} (hS : Pat.Stage B4 S) : ¬ Pat.Covered Q4 S
```

Also proved in the same module `[Lean]`: `limit_source_reflection_rowOne` (`r = 0, m ≥ 3`, recovering `GeminiPatOrdPairPA`) and `limit_source_reflection_rowThree_tower` (`r = 2, m ≥ 5`, from `R m a₀ a₁ ∧ R 3 a₁ a₂ ∧ R 1 a₂ a₃`).

## Scope Verdict

This **settles the claimed question** completely (positive answer to all-order Limit-Source Reflection for `m ≥ r + 3`, semantic equality `e(Q_m) = e(B_m)` for all `m ≥ 4`, and syntactic refutation of `C₄` on `(Q₄, B₄)` under `(D, W, R, T⁺)`), which settles **part of** the broader Row 35 programme (`pattern-order/NOTE.md` §8) by extending the `N = 3` incompleteness of `(D, W, R, T⁺)` to `N = 4` and supplying a general sound higher-order rule family.

## What Is Still Open

- **Complete finite-rule calculus for `N = 3` and general `N` `[conj]`**: Whether adding the `r = 0` Limit-Source Reflection rule to `(D, W, R, T⁺)` yields a complete (decidable) calculus for all order-3 patterns, and whether the full `m ≥ r + 3` Limit-Source Reflection hierarchy (or further rules) yields a complete calculus for all `N ≥ 4`.
- **Automatic `CofChain` elimination at `r ≥ 3` `[hand]`**: For `r = 0, 1`, `CofChain R r a₂ a₁` is automatic from `R (r + 1) a₁ a₂`; for `r = 2`, one extra `R 1 a₂ a₃` edge suffices (`limit_source_reflection_rowThree_tower`); whether a minimal finite pattern witness refutes `C_N` for every `N ≥ 5` uniformly via `r = N - 3` remains open.
- **Unification with Row 35's `C_N` search `[source]`**: `pattern-order/NOTE.md` §8 asks for a complete finite calculus matching `e(P) = e(Q)` across all finite patterns; `(Q₄, B₄)` proves `C₄` fails just as `(P_i, A_i)` proved `C₃` fails.

## `#print axioms` Output (Verbatim) `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiPatOrdHigherLSR.limit_source_reflection_general' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdHigherLSR.limit_source_reflection_rowOne' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdHigherLSR.limit_source_reflection_rowTwo' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdHigherLSR.limit_source_reflection_rowThree_tower' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdHigherLSR.hasCoverTop_Q_iff_B' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdHigherLSR.canonicalValue_Q_eq_B' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdHigherLSR.Q4_covers_B4' does not depend on any axioms
'LogicUnity.CrossRepo.GeminiPatOrdHigherLSR.Q4_not_strict_B4' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdHigherLSR.B4_not_covers_Q4' depends on axioms: [propext, choice, Quot.sound]
```

## Proof Architecture `[Lean]`

1. **All-Order LSR (`limit_source_reflection_general`)**: Encodes `CofChain R r L δ` as a `Π_r`-formula `cofMat r` (`sigma_cofMat_iff`), reflects `∃ δ < L, q < δ ∧ R m a₀ δ ∧ CofChain R r L δ` (`Σ_{r+1}`) from `a₂` to `a₁` via `R (r + 1) a₁ a₂`, reflects `∃ x < L, bnd < x ∧ ∀ q < L, ...` (`Σ_{r+3}`) from `a₁` to `a₀` via `R m a₀ a₁` (`m ≥ r + 3`), deduces `R (r + 2) p₀ a₀` by `cofChain_implies_row` and `rowM_closed_right_of_cofinal_sub`, and transfers cofinality upward to every `d` with `R (r + 2) a₀ d` via `Π_{r+2}`-preservation.
2. **Semantic equality `e(Q_m) = e(B_m)` (`m ≥ 4`)**: `B_m` is the 3-point pattern `(0,1)=m, (1,2)=2, (0,2)=3`; `Q_m` is the 5-point pattern `(0,1)=3, (0,2)=3, (0,3)=m, (0,4)=3, (1,2)=m, (1,3)=2, (1,4)=3, (2,3)=2, (2,4)=2, (3,4)=1`. `Q_m → B_m` restricts to `{1, 2, 4}`; `B_m → Q_m` applies `limit_source_reflection_rowTwo` to `(a₀, a₁, a₂)` to insert `p₀ < a₀` and `δ ∈ (a₁, a₂)` with `R 3 p₀ a₀`, `R m p₀ δ`, `R 1 δ a₂`, plus `rowTwo_respect_rowOne` for `R 2 a₁ δ`.
3. **Syntactic refutation of `C₄` on `(Q₄, B₄)`**:
   - `Q4_not_strict_B4`: `InvQ4` (`TopNot4 ∧ No43 ∧ NoB4Below`) holds on `Q₄` and is preserved by every `R, T⁺` step (`invQ4_step`).
   - `B4_not_covers_Q4`: `InvB4` (`∃ a₀, TopNot4 ∧ No43 ∧ AboveA0Lt3 a₀ ∧ UniqB4 a₀ ∧ InvA a₀`, where `InvA` forbids `u < v ≤ a₀, v ≤ w, rel u w = 4, 2 ≤ rel v w, 3 ≤ rel v a₀`) holds on `B₄` (`a₀ = 0`) and is preserved by every `R, T⁺` step (`invB4_step`). In any covering `f` of `Q₄`, `UniqB4` forces `f 1 = a₀`, after which `(f 0, f 1, f 3)` contradicts `InvA` since `rel a₀ a₀ = 4 ≥ 3`.
