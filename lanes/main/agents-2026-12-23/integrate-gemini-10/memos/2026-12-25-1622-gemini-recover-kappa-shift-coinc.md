# Row 12 / Row 24 (`RECOVER`) — Universal Asymptotic Kappa-Shift Law, Equal-Shift Coincidence, and Unconditional `{v, u · v}` `Fin 2` Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverKappaShiftCoinc.lean`), checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverKappaShiftCoinc.lean` (exit 0, zero warnings, no `sorry`, no `native_decide`, no import of `RoadFiniteProofOrder`) `[Lean]`.
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1622-gemini-recover-kappa-shift-coinc.md` (`Status: DONE`).

## Exact Lean Statements of Main Theorems (All Hypotheses) `[Lean]`

In `namespace LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc` with `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `γ := RealizeAbstractTables.gamma (universeAlgebra ho)`, `codeShift (.gen) = 1`, `codeShift (.app _ b) = codeShift b`, `codeShift (.comp a b) = codeShift a + codeShift b`, `codeThreshold (.gen) = 0`, `codeThreshold (.comp a b) = max (codeThreshold a) (codeThreshold b)`, `codeThreshold (.app a b) = max (codeThreshold a) (codeThreshold b) + codeShift a`, `IsAppOnly` (`.gen` and `.app` only), and `leftPow w 0 = w`, `leftPow w (m + 1) = .app (leftPow w m) w`:

```lean
theorem eval_kappa_eventually_algebra
    {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) (c : Code) :
    ∀ k : ℕ, codeThreshold c ≤ k →
      E.act (RealizeQiSource.eval C j c) (kappa E j k) = kappa E j (k + codeShift c)

theorem coinc_of_codeShift_eq (z : Self ho) {w₁ w₂ : Code}
    (hshift : codeShift w₁ = codeShift w₂) :
    ∃ x : Set.Iio o,
      max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ x ∧
      (Alg).act (RealizeQiSource.eval Cmp z w₁) x =
        (Alg).act (RealizeQiSource.eval Cmp z w₂) x

theorem two_invariant_of_codeShift_eq (z : Self ho) (z' : Self ho')
    {w₁ w₂ : Code} (hshift : codeShift w₁ = codeShift w₂)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
    Observes Cmp' z' ({w₁, w₂} : Set Code) P

theorem two_invariant_pair_app_right (z : Self ho) (z' : Self ho') (u v : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({v, .app u v} : Set Code) P ↔
    Observes Cmp' z' ({v, .app u v} : Set Code) P

theorem two_invariant_pair_leftCube (z : Self ho) (z' : Self ho') (w : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w, .app (.app w w) w} : Set Code) P ↔
    Observes Cmp' z' ({w, .app (.app w w) w} : Set Code) P

theorem two_invariant_pair_leftPow (z : Self ho) (z' : Self ho') (w : Code) (m : ℕ)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w, leftPow w m} : Set Code) P ↔
    Observes Cmp' z' ({w, leftPow w m} : Set Code) P

theorem two_invariant_pair_app_left_of_codeShift_eq (z : Self ho) (z' : Self ho')
    {u v : Code} (hshift : codeShift u = codeShift v)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({u, .app u v} : Set Code) P ↔
    Observes Cmp' z' ({u, .app u v} : Set Code) P
```

Also proved: `coinc_of_isAppOnly`, `crit_app_ne_left`, `pairSep_app_right`, `two_invariant_of_codeShift_eq_crit_ne`, `two_invariant_appOnly_of_crit_ne`, and `two_invariant_pair_app_left_appOnly` `[Lean]`.

## Scope Verdict

This settles the claimed narrow question in full — establishing the universal asymptotic `kappa`-shift law for all `Code` words in any `ComposeLaws E`, proving that all equal-shift (in particular all `.app`-only) pairs always coincide, and proving unconditional all-`n` `Fin 2` invariance for every right-application pair `{v, .app u v}` (including `{w, (w · w) · w}` and all `{w, leftPow w m}`) and every equal-shift left-application pair `{u, .app u v}` — which settles a new all-`n` two-point slice of Row 12 / Row 24 (`RECOVER`) beyond right-nested towers, without settling general unequal-shift pairs, `|I| ≥ 3` patterns, or full `RECOVER` `[Lean]`.

## What Is Still Open

1. **Same-critical-point distinct equal-shift pairs without `PairSep`**: for arbitrary equal-shift (e.g., `.app`-only) `w₁, w₂` with `crit w₁ = crit w₂`, discharging `hsep` unconditionally remains open `[hand]`.
2. **Unequal-shift pairs (`codeShift w₁ ≠ codeShift w₂`)**: when `codeShift w₁ ≠ codeShift w₂`, `eval w₁` and `eval w₂` diverge on the tail of the `kappa`-orbit, so whether `Coinc (eval z w₁) (eval z w₂)` is `(z, z')`-invariant remains open in general `[hand]`.
3. **Full Row 12 (`RECOVER`)**: multi-point (`|I| ≥ 3`) invariance on left-nested words (e.g. `{w, (w · w) · w}` on `Fin 3`) or higher right-nested towers (`{w, w · w, w · (w · w)}` on `Fin 3`), and stage-`n` atlases `Atlas z n = Atlas z' n` for `n ≥ 7` (`lanes/main/agents-2026-12-23/integrate-gemini-8/NOTE.md`) `[source]`.

## Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.eval_kappa_eventually_algebra' depends on axioms: [propext,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.eval_kappa_eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.coinc_of_codeShift_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.coinc_of_isAppOnly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.crit_app_ne_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.pairSep_app_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.two_invariant_of_codeShift_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.two_invariant_of_codeShift_eq_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.two_invariant_appOnly_of_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.two_invariant_pair_app_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.two_invariant_pair_leftCube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.two_invariant_pair_leftPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.two_invariant_pair_app_left_of_codeShift_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc.two_invariant_pair_app_left_appOnly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
