# Row 12 / Row 24 (`RECOVER`) — Right-Application `PairSep` Pullback and Unconditional All-`n` `Fin 2` Invariance for Unequal-Shift Right-Application Pairs `{w₁ · b, w₂ · b}`

**Module**: `LogicUnity.CrossRepo.GeminiRecoverRightAppSep` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightAppSep.lean`), verified with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightAppSep.lean` (`EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`, imports only `GeminiRecoverKappaShiftCoinc` and `GeminiRecoverAppPrefixCancel`, never `RoadFiniteProofOrder`) `[Lean]`.
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1706-gemini-recover-right-app-sep.md` (`Status: DONE`).

## Exact Lean Statements of Main Theorems (All Hypotheses) `[Lean]`

In `namespace LogicUnity.CrossRepo.GeminiRecoverRightAppSep` with `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `γ := RealizeAbstractTables.gamma (universeAlgebra ho)`, `codeShift` / `codeThreshold` / `rightIter` from `GeminiRecoverKappaShiftCoinc`, and `appPrefixList` / `compPowCode` from `GeminiRecoverAppPrefixCancel`:

```lean
theorem pairSep_app_right_of_exists_kappa_ne (z : Self ho) (w₁ w₂ b : Code)
    (hne : ∃ r : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) r) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) r)) :
    (Alg).crit (RealizeQiSource.eval Cmp z (.app w₁ b)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.app w₂ b)) ∨
    RealizeQiSource.eval Cmp z (.app w₁ b) = RealizeQiSource.eval Cmp z (.app w₂ b) ∨
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.app w₁ b)) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z (.app w₂ b)) (γ z k)

theorem two_invariant_app_right_of_exists_kappa_ne (z : Self ho) (z' : Self ho')
    (w₁ w₂ b : Code)
    (hne : ∃ r : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) r) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) r))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w₁ b, .app w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.app w₁ b, .app w₂ b} : Set Code) P

theorem two_invariant_app_right_of_codeShift_ne (z : Self ho) (z' : Self ho')
    {w₁ w₂ : Code} (b : Code) (hshift : codeShift w₁ ≠ codeShift w₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w₁ b, .app w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.app w₁ b, .app w₂ b} : Set Code) P

theorem two_invariant_appPrefixList_app_right_of_codeShift_ne (z : Self ho) (z' : Self ho')
    (l : List Code) {w₁ w₂ : Code} (b : Code) (hshift : codeShift w₁ ≠ codeShift w₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l (.app w₁ b), appPrefixList l (.app w₂ b)} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l (.app w₁ b), appPrefixList l (.app w₂ b)} : Set Code) P

theorem two_invariant_app_right_compPow (z : Self ho) (z' : Self ho')
    (u b : Code) (m k : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app (compPowCode u m) b, .app (compPowCode u k) b} : Set Code) P ↔
    Observes Cmp' z' ({.app (compPowCode u m) b, .app (compPowCode u k) b} : Set Code) P

theorem two_invariant_app_right_comm_of_crit_lt (z : Self ho) (z' : Self ho')
    (u v : Code)
    (hlt : (Alg).crit (RealizeQiSource.eval Cmp z u) <
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app (.comp u v) u, .app (.comp v u) u} : Set Code) P ↔
    Observes Cmp' z' ({.app (.comp u v) u, .app (.comp v u) u} : Set Code) P
```

Also proved: `exists_kappa_bracket`, `act_lt_act_of_codeShift_lt`, `exists_kappa_lt_of_codeShift_lt`, `exists_kappa_ne_of_codeShift_ne`, `crit_app_right_eq_of_crit_lt`, `pairSep_app_right_of_codeShift_ne`, `pairSep_app_right_of_kappa_in_band`, `comp_comm_lt_at_kappa`, `pairSep_app_right_comm_of_crit_lt`, `two_invariant_app_right_comp_left`, `two_invariant_app_right_comp_right`, `two_invariant_app_right_app_vs_comp`, `two_invariant_app_right_of_kappa_in_band`, and `two_invariant_app_right_comm_rightIter` `[Lean]`.

## Scope Verdict

This settles the claimed narrow question in full — proving that orbit disagreement of `w₁, w₂` on `kappa (eval z b) r` (automatic whenever `codeShift w₁ ≠ codeShift w₂`) discharges `PairSep` for `{w₁ · b, w₂ · b}` and yields unconditional all-`n` `Fin 2` pattern invariance across all limit ranks and movers (including shielded equal-shift, same-critical-point pairs where `crit b < min (crit w₁) (crit w₂)`) — which settles part of Row 12 / Row 24 (`RECOVER`) without settling general equal-shift right-application pairs, `|I| ≥ 3` patterns, or full `RECOVER` `[Lean]`.

## What Is Still Open

1. **Equal-shift right-application pairs `{w₁ · b, w₂ · b}` with `codeShift w₁ = codeShift w₂`**: when `w₁` and `w₂` have the same shift and agree on every `kappa (eval z b) r` (or are not yet known to disagree there, e.g., general distinct `.app`-only prefixes `w₁, w₂` with `crit b < min (crit w₁) (crit w₂)`), `PairSep` for `{w₁ · b, w₂ · b}` remains open `[hand]`.
2. **Full Row 12 (`RECOVER`)**: stage-`n` atlases `Atlas z n = Atlas z' n` for `n ≥ 7` (including `[γ(3), μ₄)` at `n = 7` and `[σ, γ(4))` at `n = 8`) and general multi-point (`|I| ≥ 3`) invariance beyond `IsTowerMonoid` and band-separated powers (`lanes/main/agents-2026-12-23/integrate-gemini-8/NOTE.md`, `integrate-gemini-10/NOTE.md`) `[source]`.

## Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.exists_kappa_bracket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.act_lt_act_of_codeShift_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.exists_kappa_lt_of_codeShift_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.exists_kappa_ne_of_codeShift_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.crit_app_right_eq_of_crit_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.pairSep_app_right_of_exists_kappa_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.pairSep_app_right_of_codeShift_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.pairSep_app_right_of_kappa_in_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.comp_comm_lt_at_kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.pairSep_app_right_comm_of_crit_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.two_invariant_app_right_of_exists_kappa_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.two_invariant_app_right_of_codeShift_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.two_invariant_appPrefixList_app_right_of_codeShift_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.two_invariant_app_right_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.two_invariant_app_right_comp_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.two_invariant_app_right_comp_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.two_invariant_app_right_app_vs_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.two_invariant_app_right_of_kappa_in_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.two_invariant_app_right_comm_of_crit_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightAppSep.two_invariant_app_right_comm_rightIter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
