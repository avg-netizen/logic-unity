# Row 12 / Row 24 (`RECOVER`) — Composition-Commutator Named Separation, Application-Commutator Separation, and Unconditional All-`n` `Fin 2` Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverCommutatorSep` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverCommutatorSep.lean`), checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverCommutatorSep.lean` (exit `0`, zero warnings, no `sorry`, no `native_decide`, imports only `GeminiRecoverKappaShiftCoinc` and `GeminiRecoverAppCompAdjunction`, never `RoadFiniteProofOrder`) `[Lean]`.
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1700-gemini-recover-commutator-sep.md` (`Status: DONE`; scoped strictly to the commutator and application-commutator laws to avoid duplicating the simultaneous claim `2026-12-25-1700-gemini-recover-left-comp-dichotomy.md`).

## Exact Lean Statements of Main Theorems (All Hypotheses) `[Lean]`

In `namespace LogicUnity.CrossRepo.GeminiRecoverCommutatorSep` with `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `γ := RealizeAbstractTables.gamma (universeAlgebra ho)`, `codeShift` / `IsAppOnly` from `GeminiRecoverKappaShiftCoinc`, and `rightAppCode` / `compPowCode` from `GeminiRecoverAppPrefixCancel`:

```lean
theorem comp_comm_lt_at_kappa (a b : Self ho) (hab : (Alg).crit a < (Alg).crit b) :
    ∃ r : ℕ, kappa Alg a r < (Alg).crit b ∧
      (Alg).act ((Cmp).comp a b) (kappa Alg a r) <
        (Alg).act ((Cmp).comp b a) (kappa Alg a r)

theorem comp_comm_ne_of_crit_ne (a b : Self ho) (hne : (Alg).crit a ≠ (Alg).crit b) :
    (Cmp).comp a b ≠ (Cmp).comp b a

theorem pairSep_comp_comm_of_crit_ne (z : Self ho) (u v : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v)) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp u v)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp v u)) (γ z k)

theorem two_invariant_comp_comm_of_crit_ne (z : Self ho) (z' : Self ho') (u v : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp u v, .comp v u} : Set Code) P ↔
    Observes Cmp' z' ({.comp u v, .comp v u} : Set Code) P

theorem two_invariant_two_sided_comp_comm (z : Self ho) (z' : Self ho')
    (c u v d : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hd : max ((Alg).crit (RealizeQiSource.eval Cmp z u))
        ((Alg).crit (RealizeQiSource.eval Cmp z v)) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z d))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp c (.comp (.comp u v) d), .comp c (.comp (.comp v u) d)} : Set Code) P ↔
    Observes Cmp' z' ({.comp c (.comp (.comp u v) d), .comp c (.comp (.comp v u) d)} : Set Code) P

theorem two_invariant_left_ctx_comp_comm_rightApp (z : Self ho) (z' : Self ho')
    (c u v : Code) {r : ℕ} (hr : 1 ≤ r) (m k : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp c (.comp (compPowCode u m) (compPowCode (rightAppCode u v r) k)),
        .comp c (.comp (compPowCode (rightAppCode u v r) k) (compPowCode u m))} : Set Code) P ↔
    Observes Cmp' z' ({.comp c (.comp (compPowCode u m) (compPowCode (rightAppCode u v r) k)),
        .comp c (.comp (compPowCode (rightAppCode u v r) k) (compPowCode u m))} : Set Code) P

theorem two_invariant_app_comm_of_codeShift_eq (z : Self ho) (z' : Self ho')
    {u v : Code} (hshift : codeShift u = codeShift v)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app u v, .app v u} : Set Code) P ↔
    Observes Cmp' z' ({.app u v, .app v u} : Set Code) P
```

Also proved: `comp_comm_same_crit`, `crit_eq_of_comp_comm`, `crit_app_comm_ne_of_crit_ne`, `pairSep_left_ctx_comp_comm_of_crit_ne`, `pairSep_two_sided_comp_comm`, `two_invariant_left_ctx_comp_comm_of_crit_ne`, `two_invariant_compPow_comm_of_crit_ne`, `two_invariant_comp_comm_rightApp`, `two_invariant_comp_comm_app_left`, `two_invariant_app_comm_appOnly_of_crit_ne`, and `two_invariant_app_comm_app_left_of_codeShift_eq` `[Lean]`.

## Scope Verdict

This settles part of Row 12 / Row 24 (`RECOVER`) — proving that distinct-critical-point strong movers never commute and are separated at a named `kappa`-orbit point, thereby discharging `PairSep` and establishing unconditional all-`n` `Fin 2` invariance for the same-critical-point equal-shift commutator families `{u ∘ v, v ∘ u}`, two-sided contexts `{c ∘ ((u ∘ v) ∘ d), c ∘ ((v ∘ u) ∘ d)}`, zero-hypothesis `rightApp` commutators, and equal-shift application commutators `{u · v, v · u}` — without settling equal-critical-point commutators (`crit u = crit v`), `|I| ≥ 3` patterns, or full `RECOVER` `[Lean]`.

## What Is Still Open

1. **Same-critical-point commutators and general equal-shift `PairSep`**: when `crit u = crit v`, whether `{u ∘ v, v ∘ u}` (or arbitrary equal-shift pairs with `crit w₁ = crit w₂`) always satisfy `eval w₁ = eval w₂ ∨ ∃ k, eval w₁ (γ k) ≠ eval w₂ (γ k)` remains open `[hand]`.
2. **Right-context commutators with `crit d < max (crit u) (crit v)`**: when `d` moves points across `[min (crit u) (crit v), max (crit u) (crit v))`, named `γ`-separation of `(u ∘ v) ∘ d` and `(v ∘ u) ∘ d` remains open `[hand]`.
3. **Full Row 12 (`RECOVER`)**: stage-`n` atlases `Atlas z n = Atlas z' n` for `n ≥ 7` and general multi-point (`|I| ≥ 3`) invariance (`lanes/main/agents-2026-12-23/integrate-gemini-8/NOTE.md`, `integrate-gemini-10/NOTE.md`) `[source]`.

## Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.comp_comm_same_crit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.comp_comm_lt_at_kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.comp_comm_ne_of_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.crit_eq_of_comp_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.crit_app_comm_ne_of_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.pairSep_comp_comm_of_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.pairSep_left_ctx_comp_comm_of_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.pairSep_two_sided_comp_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.two_invariant_comp_comm_of_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.two_invariant_left_ctx_comp_comm_of_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.two_invariant_two_sided_comp_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.two_invariant_compPow_comm_of_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.two_invariant_left_ctx_comp_comm_rightApp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.two_invariant_comp_comm_rightApp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.two_invariant_comp_comm_app_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.two_invariant_app_comm_of_codeShift_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.two_invariant_app_comm_appOnly_of_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCommutatorSep.two_invariant_app_comm_app_left_of_codeShift_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
