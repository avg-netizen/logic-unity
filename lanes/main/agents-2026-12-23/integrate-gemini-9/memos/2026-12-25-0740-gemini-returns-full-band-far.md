# Row 11 (`MIXED-MINIMA`): Unconditional Full-Band Pullback, `[2, 256)` Tower Barrier `2^(2^2059)`, and Exact `Returns y 2` Classification Below `2^(2^2059)`

**Module:** `LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar`
**File:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedReturnsFullBandFar.lean`
**Status:** `DONE` (checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0; no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`).

## Exact Lean Statements (with all hypotheses)

```lean
theorem triple_pullback_below_b {a b q i j y : ℕ}
    (hab : a < b) (hbq : b < q) (hai : a < i) (hib : i < b) (hqj : q ≤ j)
    (htr_abq : Triple a b q) (htr_ijy : Triple i j y) :
    ∃ x t, q < x ∧ t ≤ y ∧ Triple a x t

theorem triple_cross_full_band_far {c e a b ε₀ n q i j y : ℕ}
    (t0 : Triple c e a) (z0 : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀)
    (hch : GChain a ε₀ n q)
    (hab : a < b) (hbq : b < q) (hret : Returns q b) (htr_abq : Triple a b q)
    (hai : a ≤ i) (hiq : i < q) (hqj : q ≤ j) (htr : Triple i j y) :
    c + tower (C2 (2 ^ (n + 1))) ≤ y

theorem returns_cross_full_band_far {c e a b ε₀ n q r y : ℕ}
    (t0 : Triple c e a) (z0 : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀)
    (hch : GChain a ε₀ n q)
    (hab : a < b) (hbq : b < q) (hret_qb : Returns q b) (htr_abq : Triple a b q)
    (har : a ≤ r) (hrq : r < q) (hqy : q < y) (hret : Returns y r) :
    c + tower (C2 (2 ^ (n + 1))) ≤ y

theorem triple_three_ge_256_far {j y : ℕ} (h256j : 256 ≤ j) (htr : Triple 3 j y) :
    2 ^ (2 ^ 2059) ≤ y

theorem triple_cross_256_full_far {i j y : ℕ}
    (h2i : 2 ≤ i) (hi256 : i < 256) (h256j : 256 ≤ j) (htr : Triple i j y) :
    2 ^ (2 ^ 2059) ≤ y

theorem returns_below_256_far {r y : ℕ}
    (h2r : 2 ≤ r) (hr256 : r < 256) (hy : 256 < y) (hret : Returns y r) :
    2 ^ (2 ^ 2059) ≤ y

theorem returns_one_sharp_below_tower :
    Returns 65536 1 ∧ 256 < 65536 ∧ 65536 < 2 ^ (2 ^ 2059)

theorem returns_two_iff_lt_tower {y : ℕ} (hy : y < 2 ^ (2 ^ 2059)) :
    Returns y 2 ↔ y = 3 ∨ y = 4 ∨ y = 256
```

## Scope Verdict

This settles the claimed narrow question completely — closing the `(a, b)` gap in the gapped-column crossing barrier unconditionally, pushing the full-band `[2, 256)` crossing and `Returns y r` lower bound to `2 ^ (2 ^ 2059)` (sharp at `r = 1`), and upgrading the unconditional exact classification of `Returns y 2` from `y ≤ 65536` to all `y < 2 ^ (2 ^ 2059)` — while settling only a bounded-height part of Row 11 (`MIXED-MINIMA`) overall. [Lean]

## What Is Still Open

- Whether `Returns y r` holds for any `y ≥ 2 ^ (2 ^ 2059)` and `2 ≤ r < 256` (in particular, whether `Returns y 2` or `Returns y 4` has any fourth solution `y ≥ 2 ^ (2 ^ 2059)`, or whether `Triple 2 256 y` / `Triple 3 256 y` is realized at or above `2 ^ (2 ^ 2059)`). [conj]
- Whether `Returns 256 3` holds (which is the sole remaining point needed to extend the `< 2 ^ (2 ^ 2059)` classification from `r = 2` to `r = 3`). [hand]
- Row 11 (`MIXED-MINIMA`) itself (`∃ ys, Least BOGainLimit.gainLimit ys` and the sharp `2^(2^2059)` vs. beyond threshold for least copies in `RoadMixedLeastSix`). [source]

## Method Summary

- **Left-pullback (`triple_pullback_below_b`):** Given `w` witnessing `Triple a b q` and `u` witnessing `Triple i j y` with `a < i < b < q ≤ j`, work at height `N = y + 1`. Because `b < q ≤ j` and `actN N u j = y < N`, monotonicity prevents saturation (`actN N u b < actN N u q ≤ y < N`), `u` fixes `a < i`, and `actN_strict_active` gives `q ≤ j = actN N u i < actN N u b`. Conjugating `v := .dot u w` yields `Triple a (actN N u b) (actN N u q)`. [Lean]
- **Full-band `[a, q)` barrier (`triple_cross_full_band_far`, `returns_cross_full_band_far`):** Splits `a ≤ i < q` into `i = a` (direct extension of `GChain`), `a < i < b` (pullback via `triple_pullback_below_b` + `GChain` extension), and `b ≤ i < q` (sig-preserving `Returns`-descent + `GChain` extension), then applies gapped Dougherty columns (Lemmas 2–5 of R. Dougherty, *Critical points in an algebra of elementary embeddings*, Ann. Pure Appl. Logic 65 (1993), §2). [Lean][source]
- **Sharpness at `r = 1` & `Returns y 2` classification:** Proves `actN (Width.level (2^k)) (pairWord 1 (2^k)) (2^j) = 2^j * 2^k` for all `j ≤ k` whenever `Returns (2^k) 1` (`pairWord_pow_eq`), transports `Returns 256 1` at `k = 8` to obtain `Returns 65536 1` (`returns_65536_one`), and combines the `y ≤ 256` classification with `not_returns_below_256_lt_tower` to obtain `returns_two_iff_lt_tower`. [Lean]

## `#print axioms` Output (verbatim)

```text
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.triple_pullback_below_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.triple_cross_full_band_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.returns_cross_full_band_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.triple_three_ge_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.triple_cross_256_full_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.triple_at_256_full_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.returns_below_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.not_returns_below_256_lt_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.returns_65536_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.returns_one_sharp_below_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.returns_two_iff_lt_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
