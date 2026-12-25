# Row 35 (`pattern-order/NOTE.md` §8): Exact Threshold `r = m - 2` for Right Limit-Closure of `≤_m`

**Deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiPatOrdLimitClosureThreshold.lean` (`LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold`, compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, `EXIT=0`, zero warnings).

## 1. Exact Lean Statements of the Main Theorems `[Lean]`

```lean
theorem limit_closure_threshold_iff {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m r : ℕ} (hm : 2 ≤ m) (hrm : r ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) :
    (∀ a β : O, a < β →
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ ∧ R r δ β) → R m a β) ↔ m ≤ r + 2

theorem limit_closure_with_succ_threshold_iff {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m r : ℕ} (hm : 2 ≤ m) (hrm : r ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) :
    (∀ a β γ : O, a < β → β < γ → R m β γ →
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ ∧ R r δ β) → R m a β) ↔ m ≤ r + 2
```

Split into the two half-laws and the `m = 3, r = 1` / `m = 4, r = 1` corollaries `[Lean]`:

```lean
theorem rowM_closed_right_of_cofinal_sub {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m r : ℕ} (hm : 2 ≤ m) (hrm : m ≤ r + 2)
    (hAm : A m) (hAr : 1 ≤ r → A r)
    {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ ∧ R r δ β) :
    R m a β

theorem rowThree_closed_right_of_cofinal_rowOne {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA1 : A 1) (hA3 : A 3) {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ ∧ R 1 δ β) :
    R 3 a β

theorem rowM_limit_with_rowR_sub_false_all {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m r k : ℕ} (hr : r + 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) :
    ∃ a β γ : O, a < β ∧ β < γ ∧ β < omegaOne ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ ∧ R r δ β) ∧
      R k β γ ∧ ¬ R m a β
```

## 2. Scope Verdict

This settles the exact threshold question for right limit-closure of `≤_m` along `≤_r`-cofinal sequences across all `m ≥ 2`, `0 ≤ r ≤ m`, and every pure (`b = false`) or additive (`b = true`) presentation `presents A b R` (with `A 1, …, A m`), confirming the positive `δᵢ ≤₁ δ` remark of `pattern-order/NOTE.md` §8 at `m = 3` and proving that `m ≤ r + 2` is both necessary and sufficient even when `β` has a strict `R m`-successor `γ > β` `[Lean][source]`.

## 3. What Is Still Open

- **Unconditional pattern-order equality `e(P) = e(Q)` for general finite patterns** (`pattern-order/NOTE.md` §§1–8): the threshold law governs limit-closure of `≤_m` in `presents A b R`, and does not by itself settle the full decision problem for finite pattern equality `[source]`.
- **Non-monotone / unpresented row structures**: `limit_closure_threshold_iff` assumes `presents A b R` with `A 1, …, A m` (matching the pure and additive presentations of Carlson's patterns in the repository); whether weaker non-presented approximations share the same `r = m - 2` cutoff is not addressed here `[Lean]`.

## 4. Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold.rowOne_closed_right_of_cofinal' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold.rowM_closed_right_of_cofinal_sub' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold.rowThree_closed_right_of_cofinal_rowOne' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold.cofChain_implies_row' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold.limitOfRowMWithSubChain_nonempty_all' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold.rowM_limit_with_rowR_sub_false_all' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold.limit_closure_threshold_iff' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold.limit_closure_with_succ_threshold_iff' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold.rowFour_limit_with_rowOne_sub_false_all' depends on axioms: [propext,
 choice,
 Quot.sound]
```

## 5. Proof Summary `[Lean]`

1. **Positive law (`m ≤ r + 2`, `rowM_closed_right_of_cofinal_sub`)**: For any `Σ_m`-formula with blocks `k₁ :: k₂ :: rest`, `rest.length ≤ r`. Two outermost blocks `w₁, w₂` below `β` are bounded by some `M < β`, hence lie below a cofinal `δ < β` with `R m a δ` and `R r δ β`. Since `R r δ β` preserves `sigma` on `rest` (at `r = 0`, `rest = []` is quantifier-free), both directions transfer across `δ` and then reflect from `δ` to `a` via `R m a δ`. At `m = 3, r = 1`, this yields `rowThree_closed_right_of_cofinal_rowOne`, confirming the `δᵢ ≤₁ δ` remark of `pattern-order/NOTE.md` §8 `[Lean][source]`.
2. **Negative sharpness law (`r + 3 ≤ m`, `rowM_limit_with_rowR_sub_false_all`)**: Define the hereditary cofinal chain `CofChain R r L δ` (`r = 0`: `True`; `r = 1`: `∀ δ' < L, δ < δ' → R 1 δ δ'`; `r + 2`: `∀ q' < L, ∃ δ' < L, q' < δ' ∧ R (r + 2) δ δ' ∧ CofChain R r L δ'`). By strong induction using `rowM_closed_right_of_cofinal_sub`, `CofChain R r L δ → R r δ L` in any limit `L` (`cofChain_implies_row`). Encoding `CofChain` as a `Π_r`-matrix (`cofMat r`) makes `∃ x < L, ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ` a `Σ_{r+3}`-formula (`fullMat m r`). Taking the least `β` in `LimitOfRowMWithSubChain R m r k` (non-empty below `ω₁` via `exists_row_between_alephOne` and `row_iSup_of_chain` from `GeminiPatOrdLimitThreeAdditive`), `R m a β` would reflect `fullMat m r` (`r + 3 ≤ m`) from `β` to `a < β`, contradicting minimality of `β` `[Lean]`.
