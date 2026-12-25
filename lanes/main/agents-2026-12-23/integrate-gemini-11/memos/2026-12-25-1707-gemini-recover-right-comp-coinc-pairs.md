# Row 12 / Row 24 (`RECOVER`): Unconditional Right-Composition Coincidence Laws Around Coincident Pairs and All-`n` `Fin 2` Invariance

**Status**: DONE (compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightCompCoincPairs.lean`, zero errors/warnings/sorries).
**Module**: `LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightCompCoincPairs.lean`).

## Exact Lean Statements of Main Theorems (with ALL Hypotheses) [Lean]

In `LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs`, with `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `γ := RealizeAbstractTables.gamma (universeAlgebra ho)`, and `Coinc` from `GeminiRecoverAppCompTowerCoinc`:

```lean
-- 1. Unconditional Right-Composition Range-Coincidence Dichotomy (zero hypotheses)
theorem coinc_comp_right_iff (g h b : Self ho) :
    Coinc ((Cmp).comp g b) ((Cmp).comp h b) ↔
      (Alg).act b ((Alg).crit b) < min ((Alg).crit g) ((Alg).crit h) ∨
      ∃ x : Set.Iio o,
        max ((Alg).crit g) ((Alg).crit h) ≤ (Alg).act b x ∧
        (Alg).act g ((Alg).act b x) = (Alg).act h ((Alg).act b x)

-- 2. Braid-Image Right-Composition Dichotomy (zero hypotheses)
theorem coinc_comp_right_braid_iff (b g h : Self ho) :
    Coinc ((Cmp).comp ((Alg).app b g) b) ((Cmp).comp ((Alg).app b h) b) ↔
      ((Alg).crit b < (Alg).crit g ∧ (Alg).crit b < (Alg).crit h) ∨ Coinc g h

-- 3. Associative, Braid-Mixed & Power Right-Composition Dichotomies (zero hypotheses)
theorem coinc_comp_right_of_comp_right_iff (a u b : Self ho) :
    Coinc ((Cmp).comp a b) ((Cmp).comp ((Cmp).comp a u) b) ↔
      ((Alg).crit a < (Alg).crit b ∧ (Alg).crit a < (Alg).crit u) ∨
      (Alg).act b ((Alg).crit b) < (Alg).crit u

theorem coinc_comp_right_of_comp_left_iff (a u b : Self ho) :
    Coinc ((Cmp).comp a b) ((Cmp).comp ((Cmp).comp u a) b) ↔
      (Alg).act ((Cmp).comp a b) ((Alg).crit ((Cmp).comp a b)) < (Alg).crit u

theorem coinc_comp_right_braid_vs_comp_iff (a g : Self ho) :
    Coinc ((Cmp).comp ((Alg).app a g) a) ((Cmp).comp ((Cmp).comp a g) a) ↔
      (Alg).crit g < (Alg).crit a

theorem coinc_comp_right_braid_compPow_iff (b u : Self ho) (m k : ℕ) :
    Coinc ((Cmp).comp ((Alg).app b (compPowMover u m)) b)
          ((Cmp).comp ((Alg).app b (compPowMover u k)) b) ↔
      (Alg).crit b < (Alg).crit u ∨ m = k

-- 4. Universal Sharpness Witnesses (destruction & creation of Coinc, for every g : Self ho)
theorem coinc_comp_right_destroys (g : Self ho) :
    Coinc g ((Cmp).comp g ((Alg).app g g)) ∧
      ¬ Coinc ((Cmp).comp g g) ((Cmp).comp ((Cmp).comp g ((Alg).app g g)) g)

theorem coinc_comp_right_creates (g : Self ho) :
    let a := (Alg).app g ((Alg).app g g)
    ¬ Coinc a ((Cmp).comp a a) ∧
      Coinc ((Cmp).comp a g) ((Cmp).comp ((Cmp).comp a a) g)

-- 5. All-n Fin 2 Invariance: Five Unconditional Families (zero hypotheses)
theorem two_invariant_pair_comp_right_of_comp_right (z : Self ho) (z' : Self ho')
    (a u b : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a b, .comp (.comp a u) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp a b, .comp (.comp a u) b} : Set Code) P

theorem two_invariant_pair_comp_right_of_comp_left (z : Self ho) (z' : Self ho')
    (a u b : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a b, .comp (.comp u a) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp a b, .comp (.comp u a) b} : Set Code) P

theorem two_invariant_pair_comp_right_braid_vs_comp (z : Self ho) (z' : Self ho')
    (a g : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (.app a g) a, .comp (.comp a g) a} : Set Code) P ↔
    Observes Cmp' z' ({.comp (.app a g) a, .comp (.comp a g) a} : Set Code) P

theorem two_invariant_pair_comp_right_braid_compPow (z : Self ho) (z' : Self ho')
    (b u : Code) (m k : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (.app b (compPow u m)) b, .comp (.app b (compPow u k)) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp (.app b (compPow u m)) b, .comp (.app b (compPow u k)) b} : Set Code) P

theorem two_invariant_pair_comp_right_braid_app_right (z : Self ho) (z' : Self ho')
    (b u v : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (.app b v) b, .comp (.app b (.app u v)) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp (.app b v) b, .comp (.app b (.app u v)) b} : Set Code) P
```
Also proved in the same file [Lean]: `coinc_comp_right_of_lt_crit`, `coinc_compPowMover_iff`, `pairSep_comp_left`, `pairSep_comp_right_braid`, `two_invariant_comp_right_braid_of_lt_crit`, `two_invariant_comp_right_braid_cancel_iff`, and `two_invariant_comp_right_braid_of_codeShift_eq` (with explicit `PairSep` and critical-point regime hypotheses).

## Scope Verdict

This settles the narrowed sub-question (Open Item #1 of `2026-12-25-1655-gemini-recover-right-comp-coinc.md` [source]) for right-composition coincidence around both coincident and non-coincident pairs and proves all-`n` `Fin 2` invariance for the five unconditional right-composed families above, which is a strict part of Row 12 / Row 24 (`RECOVER`) [Lean].

## What Is Still Open

1. **General range-intersection invariance**: for arbitrary coincident `w₁, w₂ : Code` and `b : Code` outside the braid-image and associative families, deciding whether `∃ x, max (crit w₁) (crit w₂) ≤ b(x) ∧ w₁(b(x)) = w₂(b(x))` is invariant across unrelated strong movers `z, z'` remains open [hand].
2. **Global `PairSep` removal and multi-point `RECOVER`**: eliminating `PairSep` for arbitrary same-critical-point pairs `{w₁, w₂}` and extending full `Atlas z n = Atlas z' n` beyond `n ≤ 6` (to `n ≥ 7` and `Fin k` for `k ≥ 3`) remain open [source].

## Verbatim `#print axioms` Output [Lean]

```text
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.coinc_comp_right_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.coinc_comp_right_of_lt_crit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.coinc_comp_right_braid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.coinc_comp_right_of_comp_right_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.coinc_comp_right_of_comp_left_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.coinc_comp_right_braid_vs_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.coinc_compPowMover_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.coinc_comp_right_braid_compPow_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.coinc_comp_right_destroys' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.coinc_comp_right_creates' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.pairSep_comp_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.pairSep_comp_right_braid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.two_invariant_comp_right_braid_of_lt_crit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.two_invariant_comp_right_braid_cancel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.two_invariant_comp_right_braid_of_codeShift_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.two_invariant_pair_comp_right_of_comp_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.two_invariant_pair_comp_right_of_comp_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.two_invariant_pair_comp_right_braid_vs_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.two_invariant_pair_comp_right_braid_compPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs.two_invariant_pair_comp_right_braid_app_right' depends on axioms: [propext, Classical.choice, Quot.sound]
```
