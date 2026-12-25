# Row 12 / Row 24 (`RECOVER`) — Right-Composition & Two-Sided Composition Coincidence Dichotomy, Sharpness Witness, and Unconditional All-`n` `Fin 2` Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightCompCoinc.lean`), verified with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightCompCoinc.lean` (exit `0`, zero warnings, zero `sorry`, zero `native_decide`, imports only `GeminiRecoverCompCoinc` and `GeminiRecoverAppCompTowerCoinc`, never `RoadFiniteProofOrder`) `[Lean]`.
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1655-gemini-recover-right-comp-coinc.md` (`Status: DONE`).

## Exact Lean Statements of Main Theorems (All Hypotheses) `[Lean]`

In `namespace LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc` with `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `Coinc`, `compPow`, `rightSelfIter` from `GeminiRecoverAppCompTowerCoinc`, and `codeShift (.gen) = 1`, `codeShift (.app _ b) = codeShift b`, `codeShift (.comp a b) = codeShift a + codeShift b`:

```lean
theorem coinc_comp_right_iff_of_not_coinc (g h b : Self ho) (hnc : ¬ Coinc g h) :
    Coinc ((Cmp).comp g b) ((Cmp).comp h b) ↔
      (Alg).act b ((Alg).crit b) < min ((Alg).crit g) ((Alg).crit h)

theorem coinc_two_sided_comp_iff_of_not_coinc (a g h b : Self ho) (hnc : ¬ Coinc g h) :
    Coinc ((Cmp).comp a ((Cmp).comp g b)) ((Cmp).comp a ((Cmp).comp h b)) ↔
      ((Alg).crit a < (Alg).crit ((Cmp).comp g b) ∧
       (Alg).crit a < (Alg).crit ((Cmp).comp h b)) ∨
      (Alg).act b ((Alg).crit b) < min ((Alg).crit g) ((Alg).crit h)

theorem coinc_comp_right_not_converse (g : Self ho) :
    let h := (Cmp).comp g ((Alg).app g g)
    Coinc g h ∧
      min ((Alg).crit g) ((Alg).crit h) ≤ (Alg).act g ((Alg).crit g) ∧
      ¬ Coinc ((Cmp).comp g g) ((Cmp).comp h g)

theorem two_invariant_comp_right_of_not_coinc (z : Self ho) (z' : Self ho') (w₁ w₂ b : Code)
    (hnc : ¬ Coinc (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂))
    (hnc' : ¬ Coinc (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp w₁ b, .comp w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.comp w₁ b, .comp w₂ b} : Set Code) P

theorem two_invariant_two_sided_comp_of_not_coinc (z : Self ho) (z' : Self ho')
    (a w₁ w₂ b : Code)
    (hnc : ¬ Coinc (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂))
    (hnc' : ¬ Coinc (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a (.comp w₁ b), .comp a (.comp w₂ b)} : Set Code) P ↔
    Observes Cmp' z' ({.comp a (.comp w₁ b), .comp a (.comp w₂ b)} : Set Code) P

theorem two_invariant_comp_right_of_lt_and_shift_ne (z : Self ho) (z' : Self ho')
    (w₁ w₂ b : Code)
    (hlt : (Alg).act (RealizeQiSource.eval Cmp z b)
        ((Alg).crit (RealizeQiSource.eval Cmp z b)) <
      min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hshift : codeShift w₁ ≠ codeShift w₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp w₁ b, .comp w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.comp w₁ b, .comp w₂ b} : Set Code) P

theorem two_invariant_two_sided_compPow (z : Self ho) (z' : Self ho')
    (a u b : Code) (k m : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp a (.comp (compPow u k) b), .comp a (.comp (compPow u m) b)} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp a (.comp (compPow u k) b), .comp a (.comp (compPow u m) b)} : Set Code) P
```

Also proved: `coinc_comp_right_of_lt`, `coinc_comp_right_imp`, `pairSep_comp_right_of_not_coinc`, `pairSep_two_sided_comp_of_not_coinc`, `two_invariant_comp_right_of_lt`, `two_invariant_comp_right_compPow`, `two_invariant_two_sided_comp_right_noncoinc`, `two_invariant_two_sided_comp_left_noncoinc`, `two_invariant_two_sided_app_comp_noncoinc`, and `two_invariant_two_sided_compPow_rightSelfIter` `[Lean]`.

## Scope Verdict

This settles the claimed narrow question in full — establishing the exact right-composition and two-sided composition coincidence dichotomies around non-coincident movers, proving sharpness via `h = g ∘ (g · g)` and `b = g` (separating right-composition from left-composition), discharging `PairSep` automatically, and proving unconditional all-`n` `Fin 2` invariance for two-sided composition contexts around non-coincident pairs and over-shielded right-composition pairs — which settles a new all-`n` two-point slice of Row 12 / Row 24 (`RECOVER`), without settling coincident right-composition pairs, `|I| ≥ 3` patterns, or full `RECOVER` `[Lean]`.

## What Is Still Open

1. **Right-composition around coincident pairs**: when `Coinc g h` holds and `min (crit g) (crit h) ≤ b(crit b)`, `Coinc (g ∘ b) (h ∘ b)` asks whether `g` and `h` coincide on `Set.range b` above `max (crit g) (crit h)`, which can fail even when `Coinc g h` holds (`coinc_comp_right_not_converse`) and remains open in general `[hand]`.
2. **Full Row 12 (`RECOVER`)**: stage-`n` atlases `Atlas z n = Atlas z' n` for `n ≥ 7` (including `[γ(3), μ₄)` at `n = 7` and `[σ, γ(4))` at `n = 8`) and general multi-point (`|I| ≥ 3`) invariance (`lanes/main/agents-2026-12-23/integrate-gemini-8/NOTE.md`) `[source]`.

## Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.coinc_comp_right_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.coinc_comp_right_imp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.coinc_comp_right_iff_of_not_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.coinc_two_sided_comp_iff_of_not_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.coinc_comp_right_not_converse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.pairSep_comp_right_of_not_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.pairSep_two_sided_comp_of_not_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.two_invariant_comp_right_of_not_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.two_invariant_two_sided_comp_of_not_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.two_invariant_comp_right_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.two_invariant_comp_right_of_lt_and_shift_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.two_invariant_comp_right_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.two_invariant_two_sided_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.two_invariant_two_sided_comp_right_noncoinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.two_invariant_two_sided_comp_left_noncoinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.two_invariant_two_sided_app_comp_noncoinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc.two_invariant_two_sided_compPow_rightSelfIter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
