# Row 11 / Row 30 (`MIXED-MINIMA`): General `Returns`-Descent Sig-Preservation Law and Unconditional Refutation of `Returns 65536 4`

- **Module:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedReturns65536.lean` (`LogicUnity.CrossRepo.GeminiMixedReturns65536`)
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0438-gemini-refute-returns-65536-four.md`
- **Status:** `DONE` (compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder` import)

## 1. Exact Lean Statements of Main Theorems [Lean]

```lean
theorem Returns.descend_preserving_sig {q c N : ℕ} (h : Returns q c) (hqN : q < N)
    (f : LTerm) (hcs : c ≤ sigN N f) (hsq : sigN N f < q) (hfq : actN N f q < N) :
    ∃ f', sigN N f' = c ∧ q ≤ actN N f' c ∧ actN N f' q ≤ actN N f q

theorem triple_at_power_gt_square {n c p i y : ℕ}
    (hq : Returns (2 ^ n) 1)
    (hc1 : 1 < c) (hcp : c < p) (hpq : p ≤ 2 ^ n)
    (hret_qc : Returns (2 ^ n) c)
    (htr1 : Triple 1 c p)
    (hno : ∀ t, Triple c (2 ^ n) t → 2 ^ n * 2 ^ n < t)
    (hci : c ≤ i) (hiq : i < 2 ^ n) (htr : Triple i (2 ^ n) y) :
    2 ^ n * 2 ^ n < y

theorem returns_cross_gt_square {n c p y : ℕ}
    (hq : Returns (2 ^ n) 1)
    (hc1 : 1 < c) (hcp : c < p) (hpq : p ≤ 2 ^ n)
    (hret_qc : Returns (2 ^ n) c)
    (htr1 : Triple 1 c p)
    (hno : ∀ t, Triple c (2 ^ n) t → 2 ^ n * 2 ^ n < t)
    (hy : 2 ^ n < y) (hret : Returns y c) :
    2 ^ n * 2 ^ n < y

theorem not_returns_square {n c p : ℕ}
    (hq : Returns (2 ^ n) 1)
    (hc1 : 1 < c) (hcp : c < p) (hpq : p ≤ 2 ^ n)
    (hret_qc : Returns (2 ^ n) c)
    (htr1 : Triple 1 c p)
    (hno : ∀ t, Triple c (2 ^ n) t → 2 ^ n * 2 ^ n < t) :
    ¬ Returns (2 ^ n * 2 ^ n) c

theorem triple_at_256_gt_65536 {i y : ℕ} (h4i : 4 ≤ i) (hi256 : i < 256)
    (htr : Triple i 256 y) : 65536 < y

theorem not_triple_at_256_65536 {i : ℕ} (h4i : 4 ≤ i) (hi256 : i < 256) :
    ¬ Triple i 256 65536

theorem returns_four_gt_65536 {y : ℕ} (hy : 256 < y) (hret : Returns y 4) : 65536 < y

theorem not_returns_65536_four : ¬ Returns 65536 4
```

## 2. Verdict

This completely settles the claimed narrow question in the negative (`¬ Returns 65536 4` and `¬ Triple i 256 65536` for every `4 ≤ i < 256`, unconditionally without `Leveled` or `I3`), settling one open subquestion from `2026-12-25-0347-gemini-seed-descent-threshold.md` on the `Returns`-descent route to Row 11 / Row 30 (`MIXED-MINIMA`), while leaving Row 11 overall (`∃ ys, Least BOGainLimit.gainLimit ys`) open. [Lean]

## 3. What Is Still Open

- **Larger `Returns y 4` values (`y > 65536`):** Whether `Returns y 4` holds for any `y > 256` (which must now satisfy `y > 65536`, and by `four_far_ge` [source] the direct jump `Triple 4 256 t` already satisfies `2^(2^2059) ≤ t`). [Lean][conj]
- **Row 11 / Row 30 (`MIXED-MINIMA`) overall:** Whether `∃ ys, Least BOGainLimit.gainLimit ys` holds or fails, and whether `no_least_of_returns` in `GeminiSeedTransport.lean` can be triggered via `Returns y 4` for some huge `y` or via a `Returns`-free obstruction. [source][conj]

## 4. Verbatim `#print axioms` Output [Lean]

```text
'LogicUnity.CrossRepo.GeminiMixedReturns65536.Returns.descend_preserving_sig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturns65536.triple_strict_square_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturns65536.triple_at_power_gt_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturns65536.returns_cross_gt_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturns65536.not_returns_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturns65536.returns_256_one_and_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturns65536.triple_at_256_gt_65536' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturns65536.not_triple_at_256_65536' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturns65536.returns_four_gt_65536' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturns65536.not_returns_65536_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## 5. Proof Mechanism (General Law)

1. **Sig-preserving `Returns`-descent (`Returns.descend_preserving_sig`):** Given `h : Returns q c` (`q < N`) and a word `f` with `c ≤ sigN N f < q` and `actN N f q < N`, strong induction on `2^N - evalL N f` iterates `Returns.cross` (from `RealizeTapePointwiseReturns.lean`, formalizing Dougherty, *Critical points in an algebra of elementary embeddings, II*, Theorem 3.1 [source]). Whenever `actN N f c < q`, `h.cross` supplies `c ≤ i₀ < j₀ < q` with `actN N f i₀ < q ≤ actN N f j₀` and `Triple i₀ j₀ q`, realized by `g`. Replacing `f` by `f₁ = f · g` strictly increases `evalL N`, keeps `actN N f₁ q ≤ actN N f q`, and preserves `c ≤ sigN N f₁ = actN N f i₀ < q` (since `c ≤ i₀ ≤ actN N f i₀`). Termination forces `actN N f' c ≥ q`, which together with `c ≤ sigN N f' < q` forces `sigN N f' = c`. [Lean]
2. **Square-return obstruction (`triple_at_power_gt_square`, `returns_cross_gt_square`, `not_returns_square`):** If `Triple i (2^n) y` held with `c ≤ i < 2^n` and `y ≤ 2^n * 2^n`, descending its witness at level `N = 2^n * 2^n + 1` gives `f'` with `sigN N f' = c`, `2^n ≤ actN N f' c`, and `actN N f' (2^n) ≤ 2^n * 2^n`. The boundary case `actN N f' c = 2^n` yields `Triple c (2^n) (actN N f' (2^n))`, contradicting `hno`; the strict case `2^n < actN N f' c` transports `Triple 1 c p` by `f'` to `Triple 1 (actN N f' c) (actN N f' p)` with `actN N f' p ≤ actN N f' (2^n) ≤ 2^n * 2^n`, contradicting `triple_strict_square_barrier` (from `Slide.square`). Any `Returns y c` with `y > 2^n` must cross `2^n` either strictly (blocked by `triple_strict_square_barrier`) or at `2^n` (blocked by `triple_at_power_gt_square`), forcing `2^n * 2^n < y`. [Lean]
3. **Seed specialization (`q = 256, c = 4, p = 16`):** `returns_256_one_and_four` establishes `Returns 256 1 ∧ Returns 256 4` by transporting `Triple 1 4 16` and `Triple 4 8 16` along `pairWord 1 16` (`4 ↦ 16 ↦ 64 ↦ 128 ↦ 256` using `triple_4_16_256` from `GeminiWitnessForwardFirstCase.lean` [source]). Combining this with `four_far_ge` (`Triple 4 256 t → 2^(2^2059) ≤ t` from `RoadMixedLeastSix.lean` [source]) immediately yields `triple_at_256_gt_65536`, `not_triple_at_256_65536`, `returns_four_gt_65536`, and `not_returns_65536_four`. [Lean]
