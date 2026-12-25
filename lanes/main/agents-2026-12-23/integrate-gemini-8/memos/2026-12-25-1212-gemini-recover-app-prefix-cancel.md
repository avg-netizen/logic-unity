# Row 12 / Row 24 (`RECOVER`): Universal Multi-Point Left-Application Prefix Cancellation, General `Coinc` Cancellation, and Iterated Right-Application `Fin 2` Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAppPrefixCancel.lean`), checked cleanly (`EXIT_CODE=0`, zero warnings, zero `sorry`, zero `native_decide`, does not import `RoadFiniteProofOrder`) via `/srv/vault/projects/gemini-mcp/bin/lean -j2` `[Lean]`.  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1212-gemini-recover-app-prefix-cancel.md` (`Status: DONE`).

## 1. Exact Lean Statements of Main Theorems (All Hypotheses) `[Lean]`

In `namespace LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel` with `universe u v`, `pullAppPattern u P` having `lt := P.lt`, `move w i k := P.move (.app u w) i k`, `appPrefixList l w := l.foldr Code.app w`, `pullAppListPattern l P` having `lt := P.lt`, `move w i k := P.move (appPrefixList l w) i k`, `Coinc a b := ∃ x : Set.Iio o, max ((universeAlgebra ho).crit a) ((universeAlgebra ho).crit b) ≤ x ∧ (universeAlgebra ho).act a x = (universeAlgebra ho).act b x`, `rightAppMover a b 0 = b`, `rightAppMover a b (r + 1) = (universeAlgebra ho).app a (rightAppMover a b r)`, `rightAppCode w₁ w₂ 0 = w₂`, `rightAppCode w₁ w₂ (r + 1) = .app w₁ (rightAppCode w₁ w₂ r)`, `compPowCode w 0 = w`, `compPowCode w (k + 1) = .comp w (compPowCode w k)`:

```lean
theorem observes_image_app_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {ι : Type} [Finite ι] (z : Self ho) (u : Code) {W : Set Code} (hW : W.Finite)
    (P : Pattern ι) :
    Observes (universeComp ho) z (Code.app u '' W) P ↔
      Observes (universeComp ho) z W (pullAppPattern u P)

theorem observes_image_appPrefixList_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {ι : Type} [Finite ι] (z : Self ho) (l : List Code) {W : Set Code} (hW : W.Finite)
    (P : Pattern ι) :
    Observes (universeComp ho) z (appPrefixList l '' W) P ↔
      Observes (universeComp ho) z W (pullAppListPattern l P)

theorem recover_image_app_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {ι : Type} [Finite ι] (z : Self ho) (z' : Self ho') (u : Code)
    {W : Set Code} (hW : W.Finite) :
    (∀ P : Pattern ι,
      Observes (universeComp ho) z (Code.app u '' W) P ↔
      Observes (universeComp ho') z' (Code.app u '' W) P) ↔
    (∀ P : Pattern ι,
      Observes (universeComp ho) z W P ↔
      Observes (universeComp ho') z' W P)

theorem recover_image_appPrefixList_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {ι : Type} [Finite ι] (z : Self ho) (z' : Self ho') (l : List Code)
    {W : Set Code} (hW : W.Finite) :
    (∀ P : Pattern ι,
      Observes (universeComp ho) z (appPrefixList l '' W) P ↔
      Observes (universeComp ho') z' (appPrefixList l '' W) P) ↔
    (∀ P : Pattern ι,
      Observes (universeComp ho) z W P ↔
      Observes (universeComp ho') z' W P)

theorem recover_appPrefixList_pair_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {ι : Type} [Finite ι] (z : Self ho) (z' : Self ho')
    (l : List Code) (w₁ w₂ : Code) :
    (∀ P : Pattern ι,
      Observes (universeComp ho) z ({appPrefixList l w₁, appPrefixList l w₂} : Set Code) P ↔
      Observes (universeComp ho') z' ({appPrefixList l w₁, appPrefixList l w₂} : Set Code) P) ↔
    (∀ P : Pattern ι,
      Observes (universeComp ho) z ({w₁, w₂} : Set Code) P ↔
      Observes (universeComp ho') z' ({w₁, w₂} : Set Code) P)

theorem coinc_app_left_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (a b₁ b₂ : Self ho) :
    Coinc ((universeAlgebra ho).app a b₁) ((universeAlgebra ho).app a b₂) ↔ Coinc b₁ b₂

theorem coinc_appList_left_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (l : List (Self ho)) (b₁ b₂ : Self ho) :
    Coinc (l.foldr (universeAlgebra ho).app b₁) (l.foldr (universeAlgebra ho).app b₂) ↔ Coinc b₁ b₂

theorem coinc_self_app_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (a b : Self ho) :
    Coinc a ((universeAlgebra ho).app a b) ↔ Coinc a b

theorem coinc_self_rightApp_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (a b : Self ho) (r : ℕ) :
    Coinc a (rightAppMover a b r) ↔ Coinc a b

theorem two_invariant_pair_of_crit_ne_iff_coinc
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hne : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₁) ≠
           (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₂)) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z ({w₁, w₂} : Set Code) P ↔
      Observes (universeComp ho') z' ({w₁, w₂} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
           (RealizeQiSource.eval (universeComp ho) z w₂) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
           (RealizeQiSource.eval (universeComp ho') z' w₂))

theorem two_invariant_pair_rightApp_iff_coinc
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) {r : ℕ} (hr : 1 ≤ r) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z ({w₁, rightAppCode w₁ w₂ r} : Set Code) P ↔
      Observes (universeComp ho') z' ({w₁, rightAppCode w₁ w₂ r} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
           (RealizeQiSource.eval (universeComp ho) z w₂) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
           (RealizeQiSource.eval (universeComp ho') z' w₂))

theorem two_invariant_pair_rightApp_compPow
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (k : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({w, rightAppCode w (compPowCode w k) r} : Set Code) P ↔
      Observes (universeComp ho') z' ({w, rightAppCode w (compPowCode w k) r} : Set Code) P

theorem two_invariant_pair_rightApp_comp_right
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w₁ u : Code) {r : ℕ} (hr : 1 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({w₁, rightAppCode w₁ (.comp w₁ u) r} : Set Code) P ↔
      Observes (universeComp ho') z' ({w₁, rightAppCode w₁ (.comp w₁ u) r} : Set Code) P

theorem two_invariant_pair_rightApp_comp_left
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w₁ u : Code) {r : ℕ} (hr : 1 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({w₁, rightAppCode w₁ (.comp u w₁) r} : Set Code) P ↔
      Observes (universeComp ho') z' ({w₁, rightAppCode w₁ (.comp u w₁) r} : Set Code) P
```

## 2. Scope Verdict

This settles the claimed narrow question in full — establishing universal all-`n` multi-point left-application prefix cancellation for all finite `ι` and finite `W`, exact left-application and iterated right-application `Coinc` cancellation for arbitrary strong movers, and unconditional all-`(r, n)` `Fin 2` invariance for the three iterated right-application families — which settles a general structural reduction and new infinite all-`n` families of Row 12 / Row 24 (`RECOVER`) without settling arbitrary unrelated pairs `{w₁, w₂}` or general multi-point `RECOVER` `[Lean]`.

## 3. What Is Still Open

1. **General `Fin 2` coincidence invariance**: deciding whether `Coinc (eval z w₁) (eval z w₂)` is `(z, z')`-invariant for arbitrary unrelated codes `w₁, w₂` (and the equal-critical-point distinct-code case `crit (eval z w₁) = crit (eval z w₂)`) `[hand]`.
2. **Full Row 12 (`RECOVER`)**: all-`n` invariance for general finite index sets `ι` (`|ι| ≥ 3`) and arbitrary finite code sets `W`, and full-orbit stage-`n` atlases (`Atlas z n = Atlas z' n`) for `n ≥ 7` `[source]`.

## 4. Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.observes_image_app_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.observes_image_appPrefixList_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.recover_image_app_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.recover_image_appPrefixList_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.recover_appPrefixList_pair_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.coinc_app_left_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.coinc_appList_left_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.coinc_self_app_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.coinc_self_rightApp_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.two_invariant_pair_of_crit_ne_iff_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.two_invariant_pair_rightApp_iff_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.two_invariant_pair_rightApp_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.two_invariant_pair_rightApp_comp_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.two_invariant_pair_rightApp_comp_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
