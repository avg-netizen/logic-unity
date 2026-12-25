# Row 12 / Row 24 (`RECOVER`): Unconditional Left-Composition Coincidence Dichotomy, `PairSep` Equivalence, and All-`n` `Fin 2` Invariance

- **Module**: `LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverLeftCompDichotomy.lean`)
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1700-gemini-recover-left-comp-dichotomy.md` (`DONE`)
- **Check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverLeftCompDichotomy.lean` — exit 0, zero errors, zero warnings. `[Lean]`

## 1. Exact Lean Statements of the Main Theorems (All Hypotheses) `[Lean]`

With `variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `γ := RealizeAbstractTables.gamma Alg`, `Coinc g h := ∃ x : Set.Iio o, max (Alg.crit g) (Alg.crit h) ≤ x ∧ Alg.act g x = Alg.act h x`, `compListMover l g := l.foldr Cmp.comp g`, `compPrefixList l w := l.foldr Code.comp w`, and `PairSep z w₁ w₂ := Alg.crit (eval Cmp z w₁) ≠ Alg.crit (eval Cmp z w₂) ∨ eval Cmp z w₁ = eval Cmp z w₂ ∨ ∃ k : ℕ, Alg.act (eval Cmp z w₁) (γ z k) ≠ Alg.act (eval Cmp z w₂) (γ z k)`:

```lean
theorem coinc_comp_left_iff (a g h : Self ho) :
    Coinc ((Cmp).comp a g) ((Cmp).comp a h) ↔
      (Alg).crit a < min ((Alg).crit g) ((Alg).crit h) ∨ Coinc g h

theorem coinc_compList_left_iff (l : List (Self ho)) (g h : Self ho) :
    Coinc (compListMover l g) (compListMover l h) ↔
      (∃ a ∈ l, (Alg).crit a < min ((Alg).crit g) ((Alg).crit h)) ∨ Coinc g h

theorem coinc_comp_left_strict_not_cancel (g : Self ho) :
    let u := (Alg).app g g
    let v := (Cmp).comp u u
    (Alg).crit g < min ((Alg).crit u) ((Alg).crit v) ∧
    ¬ Coinc u v ∧
    Coinc ((Cmp).comp g u) ((Cmp).comp g v)

theorem pairSep_comp_left_iff (z : Self ho) (a w₁ w₂ : Code) :
    PairSep z (.comp a w₁) (.comp a w₂) ↔ PairSep z w₁ w₂

theorem two_invariant_comp_left_cancel_iff_of_min_le (z : Self ho) (z' : Self ho')
    (a w₁ w₂ : Code)
    (hle : min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤
           (Alg).crit (RealizeQiSource.eval Cmp z a))
    (hsep : PairSep z w₁ w₂) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
      Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P) ↔
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P)

theorem two_invariant_comp_left_of_lt_min (z : Self ho) (z' : Self ho')
    (a w₁ w₂ : Code)
    (hlt : (Alg).crit (RealizeQiSource.eval Cmp z a) <
           min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hsep : PairSep z w₁ w₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
    Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P
```

## 2. Scope Verdict

This completely settles the claimed narrow question on left-composition coincidence, `PairSep` transfer, and all-`n` `Fin 2` invariance (strictly generalizing `GeminiRecoverCompCoinc.two_invariant_comp_left_cancel_iff` from `max ≤ crit a` to `min ≤ crit a` and resolving the complementary shielded regime `crit a < min`), which settles a general algebraic part of Row 12 / Row 24 (`RECOVER`) rather than the full target. `[Lean]`

## 3. Summary of Additional Results & What Is Still Open

- **Additional proved theorems** `[Lean]`: `comp_left_injective` (`a ∘ g = a ∘ h ↔ g = h` via `Strong.form` on `Form.eq`), `pairSep_iff_eq_or_exists_gamma_ne`, `pairSep_compPrefixList_iff`, `pairSep_mover_invariant`, prefix-list `Fin 2` theorems (`two_invariant_compPrefixList_cancel_iff_of_forall_min_le`, `two_invariant_compPrefixList_of_exists_lt_min`), and zero-`PairSep` concrete families (`two_invariant_comp_left_of_lt_min_of_crit_ne`, `..._codeShift_ne`, `..._codeShift_ne_base`, `two_invariant_comp_left_cancel_iff_of_min_le_of_crit_ne`, `..._codeShift_ne`, and `two_invariant_comp_left_app_self` for `{w ∘ (w · u), w ∘ (w · v)}`).
- **Still open for Row 12 (`RECOVER`)** `[source]`: (1) eliminating `PairSep` in general for arbitrary equal-critical-point, equal-shift pairs `{w₁, w₂}` (equivalent to injectivity of finite Laver-table period sequences); (2) proving mover-invariance of `Coinc w₁ w₂` for arbitrary unshielded pairs `{w₁, w₂}`; (3) extending non-band-separated invariance to `|I| ≥ 3` (`Fin 3` and arbitrary `[Finite I]`); and (4) `Atlas z n = Atlas z' n` for `n ≥ 7`.

## 4. `#print axioms` Output (Verbatim) `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.coinc_comp_left_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.coinc_comp_left_iff_of_min_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.coinc_comp_left_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.coinc_compList_left_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.coinc_comp_left_strict_not_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.comp_left_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.pairSep_iff_eq_or_exists_gamma_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.pairSep_comp_left_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.pairSep_compPrefixList_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.pairSep_mover_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.two_invariant_comp_left_cancel_iff_of_min_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.two_invariant_comp_left_of_lt_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.two_invariant_compPrefixList_cancel_iff_of_forall_min_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.two_invariant_compPrefixList_of_exists_lt_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.two_invariant_comp_left_of_lt_min_of_crit_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.two_invariant_comp_left_of_lt_min_of_codeShift_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.two_invariant_comp_left_of_lt_min_of_codeShift_ne_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.two_invariant_comp_left_cancel_iff_of_min_le_of_crit_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.two_invariant_comp_left_cancel_iff_of_min_le_of_codeShift_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy.two_invariant_comp_left_app_self' depends on axioms: [propext, Classical.choice, Quot.sound]
```
