# Row 11 (`MIXED-MINIMA`): Gapped Dougherty Columns and Unconditional `2^(2^2059)` Lower Bound on `Returns y 4` and Crossings of `256`

- **Module:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedReturnsFourFar.lean` (`LogicUnity.CrossRepo.GeminiMixedReturnsFourFar`)
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0650-gemini-returns-four-far.md`
- **Status:** `DONE` (compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, zero warnings/errors, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder` import)

## 1. Exact Lean Statements of Main Theorems [Lean]

```lean
theorem GChain.column_count {c e a ε₀ ε n : ℕ} (t : Triple c e a) (z : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀) (h : GChain a ε₀ n ε) :
    c + tower (C2 (2 ^ n)) ≤ ε

theorem triple_cross_column_far {c e a b ε₀ n q i j y : ℕ}
    (t0 : Triple c e a) (z0 : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀)
    (hch : GChain a ε₀ n q)
    (hab : a < b) (hbq : b < q) (hret : Returns q b) (htr_abq : Triple a b q)
    (hbi : b ≤ i) (hiq : i < q) (hqj : q ≤ j) (htr : Triple i j y) :
    c + tower (C2 (2 ^ (n + 1))) ≤ y

theorem returns_cross_column_far {c e a b ε₀ n q y : ℕ}
    (t0 : Triple c e a) (z0 : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀)
    (hch : GChain a ε₀ n q)
    (hab : a < b) (hbq : b < q) (hret_qb : Returns q b) (htr_abq : Triple a b q)
    (hqy : q < y) (hret : Returns y b) :
    c + tower (C2 (2 ^ (n + 1))) ≤ y

theorem triple_two_ge_256_far {x t : ℕ} (hx : 256 ≤ x) (htr : Triple 2 x t) :
    2 ^ (2 ^ 2059) ≤ t

theorem triple_cross_256_far {i j y : ℕ}
    (h4i : 4 ≤ i) (hi256 : i < 256) (h256j : 256 ≤ j) (htr : Triple i j y) :
    2 ^ (2 ^ 2059) ≤ y

theorem triple_at_256_far {i y : ℕ}
    (h4i : 4 ≤ i) (hi256 : i < 256) (htr : Triple i 256 y) :
    2 ^ (2 ^ 2059) ≤ y

theorem returns_four_far {y : ℕ} (hy : 256 < y) (hret : Returns y 4) :
    2 ^ (2 ^ 2059) ≤ y

theorem not_returns_four_lt_tower {y : ℕ} (hlo : 256 < y) (hhi : y < 2 ^ (2 ^ 2059)) :
    ¬ Returns y 4
```

## 2. Verdict

This completely settles the claimed narrow question in the affirmative—every `Returns y 4` with `y > 256`, every triple `Triple i j y` crossing `256` with `4 ≤ i < 256 ≤ j`, and every `Triple 2 x t` with `256 ≤ x` satisfies `2 ^ (2 ^ 2059) ≤ y` unconditionally in finite Laver tables (without `Leveled` or `I3`), strengthening the `65536 < y` barrier of `GeminiMixedReturns65536` across the entire interval `(256, 2 ^ (2 ^ 2059))`—while leaving Row 11 overall (`∃ ys, Least BOGainLimit.gainLimit ys`) open. [Lean]

## 3. What Is Still Open

- **Existence of `Returns y 4` above `2 ^ (2 ^ 2059)`:** Whether `Returns y 4` holds for any `y ≥ 2 ^ (2 ^ 2059)` (or even `y ≥ v`, where `v` is the least sixth address of `BOGainLimit.gainLimit` under `Leveled`), which is what `GeminiSeedTransport.no_least_of_returns` requires to refute a least chart. [source][conj]
- **Row 11 (`MIXED-MINIMA`) overall:** The exact value of `v` (still bounded between `2 ^ (2 ^ 2059)` and `j_(13)(16)` under `Leveled` [source]), whether `j_(13)(16) < j_(11)(4)` holds in finite tables without `I3` [conj], and whether `∃ ys, Least BOGainLimit.gainLimit ys` holds or fails. [source][conj]

## 4. Verbatim `#print axioms` Output [Lean]

```text
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.GChain.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.double_gchain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.GQChain.column' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.gquad_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.GChain.column_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.triple_cross_column_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.returns_cross_column_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.triple_two_ge_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.returns_256_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.triple_cross_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.triple_at_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.returns_four_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.not_returns_four_lt_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## 5. Proof Mechanism (General Law)

1. **Gapped Dougherty columns (`GChain`, `GQChain`, `double_gchain`, `GQChain.column`, `gquad_chain`, `GChain.column_count`):** Extending `Chain` and `QChain` from `RoadMixedMinimaResidualColumns.lean` [source] (Dougherty, *Critical points in an algebra of elementary embeddings*, Ann. Pure Appl. Logic 65 (1993), §2, Lemmas 2–5 [source]) with a monotone `raise` constructor (`b ≤ b'`) preserves transport, append, doubling, and the exact column-4 lower bound `c + 2 ^ (2 ^ (C2 (2 ^ n))) ≤ ε`. [Lean]
2. **Unified crossing barrier (`triple_cross_column_far`, `returns_cross_column_far`):** Given any `Triple i j y` with `b ≤ i < q ≤ j`, its witness `f` at level `N = y + 1` satisfies `actN N f q ≤ y < N`. Iterating `Returns.cross` (Dougherty, *Critical points in an algebra of elementary embeddings, II*, arXiv:math/9503204, Theorem 3.1 [source]) via `descend_preserving_sig` produces `f'` with `sigN N f' = b`, `q ≤ actN N f' b`, and `actN N f' q ≤ y`. Because `a < b = sigN N f'`, `f'` fixes `a` and pushes `Triple a b q` to `Triple a (actN N f' b) (actN N f' q)` in a single branch (unifying `actN N f' b = q` and `q < actN N f' b`). Appending this gapped step to `GChain a ε₀ n q` via `.raise` yields `GChain a ε₀ (n + 1) (actN N f' q)`, forcing `c + tower (C2 (2 ^ (n + 1))) ≤ y`. Induction on `Returns y b` gives `returns_cross_column_far`. [Lean]
3. **Seed specialization (`c = 0, e = 1, a = 2, ε₀ = 4, b = 4, q = 256, n = 1`):** Using `RoadStem256.triple_two_four` (`Triple 2 4 256` [source]) and `returns_256_four` (`Returns 256 4`, via `GeminiWitnessForwardFirstCase.triple_4_16_256` [source]), `C2 (2 ^ 2) = C2 4 = 2059` gives `2 ^ (2 ^ 2059) ≤ y` unconditionally. [Lean]
