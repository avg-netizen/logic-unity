# Row 12 / Row 24 (`RECOVER`): First-Divergence-Upward Law on Pure-Application Trees and Unconditional All-`n` `Fin 2` Invariance for `{w, u}`

**Module**: `LogicUnity.CrossRepo.GeminiRecoverPureAppPair` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverPureAppPair.lean`), checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverPureAppPair.lean` (`EXIT_CODE=0`, zero warnings, no `sorry`, no `native_decide`, no import of `RoadFiniteProofOrder`) `[Lean]`.  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1625-gemini-recover-pure-app-pair.md` (`Status: DONE`).

## Exact Lean Statements of Main Theorems (All Hypotheses) `[Lean]`

In `namespace LogicUnity.CrossRepo.GeminiRecoverPureAppPair` with `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `γ := RealizeAbstractTables.gamma (universeAlgebra ho)`, and `IsPureApp w : Code → Prop` (inductive closure of `w` under `.app`):

```lean
theorem two_invariant_pair_pureApp (z : Self ho) (z' : Self ho') (w u : Code)
    (hu : IsPureApp w u) (P : Pattern (Fin 2)) :
    Observes Cmp z ({w, u} : Set Code) P ↔
    Observes Cmp' z' ({w, u} : Set Code) P

theorem pureApp_first_diverge
    {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α)
    (hmove : ∀ (a : E.A) (x : α), E.crit a ≤ x → x < E.act a x)
    (g : E.A) (p : PureApp) :
    p = .gen ∨
    kappa E g 0 < E.crit (p.evalAlg E g) ∨
    ∃ t : ℕ,
      (∀ j < t, E.act (p.evalAlg E g) (kappa E g j) = kappa E g (j + 1)) ∧
      kappa E g (t + 1) < E.act (p.evalAlg E g) (kappa E g t)

theorem pureApp_ne_gen_of_ne
    {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α)
    (hmove : ∀ (a : E.A) (x : α), E.crit a ≤ x → x < E.act a x)
    (g : E.A) {p : PureApp} (hp : p ≠ .gen) :
    p.evalAlg E g ≠ g

theorem pairSep_pureApp (z : Self ho) (w u : Code) (hu : IsPureApp w u) :
    (Alg).crit (RealizeQiSource.eval Cmp z w) ≠ (Alg).crit (RealizeQiSource.eval Cmp z u) ∨
    RealizeQiSource.eval Cmp z w = RealizeQiSource.eval Cmp z u ∨
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z u) (γ z k)

theorem two_invariant_pair_appPrefix_pureApp (z : Self ho) (z' : Self ho')
    (l : List Code) (w u : Code) (hu : IsPureApp w u) (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l w, appPrefixList l u} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l w, appPrefixList l u} : Set Code) P

theorem two_invariant_pair_pureApp_both (z : Self ho) (z' : Self ho') (w u₁ u₂ : Code)
    (hu₁ : IsPureApp w u₁) (hu₂ : IsPureApp w u₂)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z u₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z u₂) ∨
      RealizeQiSource.eval Cmp z u₁ = RealizeQiSource.eval Cmp z u₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z u₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z u₂) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({u₁, u₂} : Set Code) P ↔
    Observes Cmp' z' ({u₁, u₂} : Set Code) P
```

**Scope**: This settles the claimed narrow question completely — proving unconditional all-`n` `Fin 2` invariance for `{w, u}` (and its left-application prefixes `{appPrefixList l w, appPrefixList l u}`) for every `w : Code` and every pure-application tree `u` over `w` without `Leveled`, stage bounds, or `PairSep` hypotheses, strictly extending `{v, .app u v}` (`2026-12-25-1622-gemini-recover-kappa-shift-coinc.md`) to arbitrarily deeply nested same-critical-point `.app`-trees where `w` is not an immediate child — and settles a new all-`n` slice of Row 12 / Row 24 (`RECOVER`) without settling arbitrary two-code pairs `{u₁, u₂}` or `|I| ≥ 3` patterns `[Lean]`.

## What Is Still Open

1. **Discharging `PairSep` for two arbitrary same-critical-point pure-application trees `{u₁, u₂}`** (neither equal to the base `w`, e.g., two distinct odd left powers `leftPow w m₁`, `leftPow w m₂` with `m₁, m₂ ≥ 2`): `two_invariant_pair_pureApp_both` reduces this to `PairSep z u₁ u₂`, which remains open in general `[hand]`.
2. **Multi-point (`|I| ≥ 3`) invariance on left-nested application words** (such as `{w, (w · w) · w}` on `Fin 3`) and **full Row 12 (`RECOVER`)** (`Atlas z n = Atlas z' n` for `n ≥ 7`, `lanes/main/agents-2026-12-23/integrate-gemini-8/NOTE.md`) `[source]`.

## Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverPureAppPair.pureApp_act_kappa' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPureAppPair.pureApp_crit_ge_kappa_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPureAppPair.pureApp_crit_le_kappa' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPureAppPair.pureApp_first_diverge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPureAppPair.pureApp_ne_gen_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPureAppPair.pairSep_pureApp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPureAppPair.two_invariant_pair_pureApp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPureAppPair.two_invariant_pair_appPrefix_pureApp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPureAppPair.two_invariant_pair_pureApp_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
