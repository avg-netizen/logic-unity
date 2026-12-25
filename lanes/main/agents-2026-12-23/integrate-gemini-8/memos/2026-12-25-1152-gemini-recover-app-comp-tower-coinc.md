# Row 12 / Row 24 (`RECOVER`): Universal Application-vs-Composition & Right-Self-Iteration Coincidence Laws and Unconditional All-`n` `Fin 2` Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAppCompTowerCoinc.lean`), checked cleanly (`EXIT_CODE=0`, zero warnings, zero `sorry`, zero `native_decide`, does not import `RoadFiniteProofOrder`) via `/srv/vault/projects/gemini-mcp/bin/lean -j2` `[Lean]`.  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1152-gemini-recover-app-comp-tower-coinc.md` (`Status: DONE`).

## 1. Exact Lean Statements of Main Theorems (All Hypotheses) `[Lean]`

In `namespace LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc` with `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `γ := RealizeAbstractTables.gamma (universeAlgebra ho)`, `Coinc a b := ∃ x : Set.Iio o, max ((Alg).crit a) ((Alg).crit b) ≤ x ∧ (Alg).act a x = (Alg).act b x`, `PairSep z w₁ w₂ := (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨ RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨ ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠ (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)`, `rightSelfIter w 0 = w`, `rightSelfIter w (r + 1) = .app w (rightSelfIter w r)`, `compPow w 0 = w`, `compPow w (m + 1) = .comp w (compPow w m)`:

```lean
theorem act_app_eq_act_comp_iff (a b : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app a b) x = (Alg).act ((Cmp).comp a b) x ↔ x < (Alg).crit a

theorem coinc_app_comp_iff (a b : Self ho) :
    Coinc ((Alg).app a b) ((Cmp).comp a b) ↔ (Alg).crit b < (Alg).crit a

theorem coinc_comp_left_iff (a b₁ b₂ : Self ho) :
    Coinc ((Cmp).comp a b₁) ((Cmp).comp a b₂) ↔
      ((Alg).crit a < (Alg).crit b₁ ∧ (Alg).crit a < (Alg).crit b₂) ∨ Coinc b₁ b₂

theorem coinc_self_app_comp_right_iff (a u : Self ho) :
    Coinc a ((Alg).app a ((Cmp).comp a u)) ↔ (Alg).crit a < (Alg).crit u

theorem coinc_self_app_comp_left_iff (a u : Self ho) :
    Coinc a ((Alg).app a ((Cmp).comp u a)) ↔ (Alg).act a ((Alg).crit a) < (Alg).crit u

theorem rightSelfMover_simplicial (g : Self ho) {m k : ℕ} (hmk : m ≤ k) (x : Set.Iio o) :
    (Alg).act (rightSelfMover g (k + 1)) ((Alg).act (rightSelfMover g m) x) =
      (Alg).act (rightSelfMover g m) ((Alg).act (rightSelfMover g k) x)

theorem rightSelfMover_antitone (g : Self ho) {m k : ℕ} (hmk : m ≤ k) (x : Set.Iio o) :
    (Alg).act (rightSelfMover g k) x ≤ (Alg).act (rightSelfMover g m) x

theorem coinc_compPow_rightSelfMover_iff (g : Self ho) (m r : ℕ) :
    Coinc (compPowMover g m) (rightSelfMover g r) ↔ m = 0

theorem two_invariant_pair_app_comp (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w₁ w₂, .comp w₁ w₂} : Set Code) P ↔
      Observes Cmp' z' ({.app w₁ w₂, .comp w₁ w₂} : Set Code) P

theorem two_invariant_pair_app_comp_right_uncond (z : Self ho) (z' : Self ho') (w₁ u : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .app w₁ (.comp w₁ u)} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ (.comp w₁ u)} : Set Code) P

theorem two_invariant_pair_app_comp_left_uncond (z : Self ho) (z' : Self ho') (w₁ u : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .app w₁ (.comp u w₁)} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ (.comp u w₁)} : Set Code) P

theorem two_invariant_rightSelfIter_pair (z : Self ho) (z' : Self ho')
    (w : Code) (r₁ r₂ : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({rightSelfIter w r₁, rightSelfIter w r₂} : Set Code) P ↔
      Observes Cmp' z' ({rightSelfIter w r₁, rightSelfIter w r₂} : Set Code) P

theorem two_invariant_compPow_rightSelfIter (z : Self ho) (z' : Self ho')
    (w : Code) (m r : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({compPow w m, rightSelfIter w r} : Set Code) P ↔
      Observes Cmp' z' ({compPow w m, rightSelfIter w r} : Set Code) P

theorem two_invariant_comp_left_of_lt_crit (z : Self ho) (z' : Self ho') (a w₁ w₂ : Code)
    (hlt1 : (Alg).crit (RealizeQiSource.eval Cmp z a) < (Alg).crit (RealizeQiSource.eval Cmp z w₁))
    (hlt2 : (Alg).crit (RealizeQiSource.eval Cmp z a) < (Alg).crit (RealizeQiSource.eval Cmp z w₂))
    (hsep : PairSep z w₁ w₂) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
      Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P

theorem two_invariant_comp_left_cancel_iff_general (z : Self ho) (z' : Self ho') (a w₁ w₂ : Code)
    (hnot : ¬ ((Alg).crit (RealizeQiSource.eval Cmp z a) <
        (Alg).crit (RealizeQiSource.eval Cmp z w₁) ∧
      (Alg).crit (RealizeQiSource.eval Cmp z a) <
        (Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hsep : PairSep z w₁ w₂) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
      Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P) ↔
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P)
```

## 2. Scope Verdict

This settles the claimed narrow question completely — proving the universal application-vs-composition, left-composition cancellation, self-application-composition, and simplicial/antitone right-self-iteration coincidence laws and yielding unconditional all-`n` `Fin 2` invariance (with no `Leveled`, no stage bound, and zero critical-point hypotheses) for all five infinite two-code families plus general left-composition cancellation — which settles a new all-`n` slice of two-point `RECOVER` (Row 12 / Row 24) without settling arbitrary unrelated pairs `{w₁, w₂}` or general multi-point `RECOVER` `[Lean]`.

## 3. What Is Still Open

1. **General two-code `Fin 2` coincidence invariance**: deciding whether `Coinc (eval z w₁) (eval z w₂)` is `(z, z')`-invariant for arbitrary unrelated codes `w₁, w₂` (and eliminating `PairSep` for same-critical-point distinct codes) `[hand]`.
2. **Full Row 12 (`RECOVER`)**: all-`n` invariance for general finite index sets `I` (`|I| ≥ 3`) and arbitrary finite code sets `W`, and full-orbit stage-`n` atlases (`Atlas z n = Atlas z' n`) for `n ≥ 7` `[source]`.

## 4. Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.act_app_eq_act_comp_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_app_comp_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_comp_left_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_self_app_comp_right_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_self_app_comp_left_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.rightSelfMover_simplicial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.rightSelfMover_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_rightSelfMover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_compPow_rightSelfMover_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_pair_app_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_pair_app_comp_right_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_pair_app_comp_left_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_rightSelfIter_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_compPow_rightSelfIter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_comp_left_of_lt_crit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_comp_left_cancel_iff_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
