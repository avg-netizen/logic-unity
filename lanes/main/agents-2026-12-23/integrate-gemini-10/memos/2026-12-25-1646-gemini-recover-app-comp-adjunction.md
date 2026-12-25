# Row 12 / Row 24 (`RECOVER`) — Range-Pullback Law, Exact Application-vs-Composition `Coinc` Adjunction, and Unconditional All-`n` `Fin 2` Invariance Families

**Module**: `LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAppCompAdjunction.lean`), checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAppCompAdjunction.lean` (exit 0, zero warnings, no `sorry`, no `native_decide`, imports `GeminiRecoverAppPrefixCancel` and `GeminiRecoverAppCompTowerCoinc`, never `RoadFiniteProofOrder`) `[Lean]`.
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1646-gemini-recover-app-comp-adjunction.md` (`Status: DONE`).

## Exact Lean Statements of Main Theorems (All Hypotheses) `[Lean]`

In `namespace LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction` with `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, and `Coinc`, `rightAppMover`, `compPowMover`, `rightAppCode`, `compPowCode` from `LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel`:

```lean
theorem act_app_eq_act_iff_exists (a b : Self ho) (x y : Set.Iio o) :
    (Alg).act ((Alg).app a b) x = (Alg).act a y ↔
      ∃ v : Set.Iio o, (Alg).act a v = x ∧ (Alg).act b v = y

theorem coinc_app_comp_adj (a b₁ b₂ : Self ho) :
    Coinc ((Alg).app a b₁) ((Cmp).comp a b₂) ↔ Coinc b₁ ((Cmp).comp b₂ a)

theorem coinc_rightApp_compPow_iff (a b : Self ho) (r k : ℕ) :
    Coinc (rightAppMover a b r) (compPowMover a k) ↔ Coinc b (compPowMover a k)

theorem two_invariant_pair_app_comp_of_crit_ne_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u w₁ w₂ : Code)
    (hne : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (.app u w₁)) ≠
           (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (.comp u w₂))) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z ({.app u w₁, .comp u w₂} : Set Code) P ↔
      Observes (universeComp ho') z' ({.app u w₁, .comp u w₂} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
           (RealizeQiSource.eval (universeComp ho) z (.comp w₂ u)) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
           (RealizeQiSource.eval (universeComp ho') z' (.comp w₂ u)))

theorem two_invariant_pair_rightApp_compPow_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u w : Code) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z ({rightAppCode u w r, compPowCode u k} : Set Code) P ↔
      Observes (universeComp ho') z' ({rightAppCode u w r, compPowCode u k} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w)
           (RealizeQiSource.eval (universeComp ho) z (compPowCode u k)) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w)
           (RealizeQiSource.eval (universeComp ho') z' (compPowCode u k)))

theorem two_invariant_pair_rightApp_compPow_compPow
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u : Code) {r : ℕ} (hr : 1 ≤ r) (m k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({rightAppCode u (compPowCode u m) r, compPowCode u k} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({rightAppCode u (compPowCode u m) r, compPowCode u k} : Set Code) P

theorem two_invariant_pair_rightApp_compPow_comp_right
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u v : Code) {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({rightAppCode u (.comp (compPowCode u k) v) r, compPowCode u k} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({rightAppCode u (.comp (compPowCode u k) v) r, compPowCode u k} : Set Code) P

theorem two_invariant_pair_rightApp_compPow_comp_left
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u v : Code) {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({rightAppCode u (.comp v (compPowCode u k)) r, compPowCode u k} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({rightAppCode u (.comp v (compPowCode u k)) r, compPowCode u k} : Set Code) P

theorem two_invariant_pair_selfApp_comp
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u v : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app u u, .comp u v} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app u u, .comp u v} : Set Code) P

theorem two_invariant_pair_app_app_comp
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u v : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app u (.app v u), .comp u v} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app u (.app v u), .comp u v} : Set Code) P
```

Also proved: `coinc_compPowMover_compPowMover_iff`, `coinc_rightApp_compPow_compPow_iff`, `coinc_selfApp_comp_iff`, `coinc_app_app_comp_iff`, `crit_rightAppMover_ne_compPow`, `crit_comp_lt_selfApp`, and `crit_comp_lt_app_app` `[Lean]`.

## Scope Verdict

This settles the claimed narrow question in full — proving the general range-pullback law, the exact application-vs-composition `Coinc` adjunction (generalizing the diagonal `b₁ = b₂` case of `GeminiRecoverAppCompTowerCoinc`), the iterated-application-vs-composition-power cancellation law for arbitrary `b`, and unconditional all-`n` `Fin 2` invariance for five infinite two-code families — which settles a new all-`n` two-point slice of Row 12 / Row 24 (`RECOVER`), without settling general two-code coincidence, `|I| ≥ 3` patterns, or full `RECOVER` `[Lean]`.

## What Is Still Open

1. **General `Fin 2` pairs**: deciding `(z, z')`-invariance of `Coinc (eval w₁) (eval w₂)` for arbitrary codes `w₁, w₂` not reduced by prefix cancellation, left-composition cancellation, or the adjunction `Coinc (a · b₁) (a ∘ b₂) ↔ Coinc b₁ (b₂ ∘ a)` remains open `[hand]`.
2. **Full Row 12 (`RECOVER`)**: stage-`n` atlases `Atlas z n = Atlas z' n` for `n ≥ 7` (with `[γ(3), μ₄)` remaining at `n = 7` and `[σ, γ(4))` at `n = 8`) and general multi-point (`|I| ≥ 3`) invariance for arbitrary word sets (`lanes/main/agents-2026-12-23/integrate-gemini-8/NOTE.md`) `[source]`.

## Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.act_app_eq_act_iff_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.coinc_app_comp_adj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.coinc_rightApp_compPow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.coinc_compPowMover_compPowMover_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.coinc_rightApp_compPow_compPow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.coinc_selfApp_comp_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.coinc_app_app_comp_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.crit_rightAppMover_ne_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.crit_comp_lt_selfApp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.crit_comp_lt_app_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.two_invariant_pair_app_comp_of_crit_ne_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.two_invariant_pair_rightApp_compPow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.two_invariant_pair_rightApp_compPow_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.two_invariant_pair_rightApp_compPow_comp_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.two_invariant_pair_rightApp_compPow_comp_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.two_invariant_pair_selfApp_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction.two_invariant_pair_app_app_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
