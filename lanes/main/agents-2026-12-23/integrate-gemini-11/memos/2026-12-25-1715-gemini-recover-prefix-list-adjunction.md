# Row 12 / Row 24 (`RECOVER`) — Exact Prefix-List Application-vs-Composition `Coinc` Adjunction, Critical-Point Dichotomy, and Unconditional All-`n` `Fin 2` Families

**Module**: `LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverPrefixListAdjunction.lean`), verified with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverPrefixListAdjunction.lean` (exit `0`, zero warnings, zero `sorry`, zero `native_decide`, imports only `GeminiRecoverAppCompAdjunction` and `GeminiRecoverSubThresholdDominance`, never `RoadFiniteProofOrder`) `[Lean]`.
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1715-gemini-recover-prefix-list-adjunction.md` (`Status: DONE`).

## Exact Lean Statements of Main Theorems (All Hypotheses) `[Lean]`

In `namespace LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction` with `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `appPrefixList`, `Coinc`, `compPowCode`, `compPowMover` from `GeminiRecoverAppPrefixCancel`, `codeShift` from `GeminiRecoverSubThresholdDominance`, and `appPrefixListMover L b := L.foldr (Alg).app b`, `compPrefixListMover L b := L.foldr (Cmp).comp b`, `compSuffixListMover b L := L.foldl (Cmp).comp b`, `compListMover`, `compPrefixListCode L w := L.foldr Code.comp w`, `compSuffixListCode w L := L.foldl Code.comp w`, `compListCode`, `listCodeShift`:

```lean
theorem coinc_appPrefixList_compPrefixList_iff (L : List (Self ho)) (b₁ b₂ : Self ho) :
    Coinc (appPrefixListMover L b₁) (compPrefixListMover L b₂) ↔
      Coinc b₁ (compSuffixListMover b₂ L)

theorem crit_appPrefixListMover_eq_compPrefixListMover_iff
    (a : Self ho) (rest : List (Self ho)) (b₁ b₂ : Self ho) :
    (Alg).crit (appPrefixListMover (a :: rest) b₁) =
        (Alg).crit (compPrefixListMover (a :: rest) b₂) ↔
      (Alg).crit b₁ = (Alg).crit b₂ ∧ (Alg).crit b₁ < (Alg).crit (compListMover a rest)

theorem two_invariant_pair_appPrefixList_compPrefixList_of_crit_ne_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M L : List Code) (w₁ w₂ : Code)
    (hne : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (appPrefixList L w₁)) ≠
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (compPrefixListCode L w₂))) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z
        ({appPrefixList (M ++ L) w₁, appPrefixList M (compPrefixListCode L w₂)} : Set Code) P ↔
      Observes (universeComp ho') z'
        ({appPrefixList (M ++ L) w₁, appPrefixList M (compPrefixListCode L w₂)} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
           (RealizeQiSource.eval (universeComp ho) z (compSuffixListCode w₂ L)) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
           (RealizeQiSource.eval (universeComp ho') z' (compSuffixListCode w₂ L)))

theorem two_invariant_pair_appPrefixList_compPrefixList_of_shift_ne_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M L : List Code) (w₁ w₂ : Code)
    (hshift : codeShift w₁ ≠ listCodeShift L + codeShift w₂) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z
        ({appPrefixList (M ++ L) w₁, appPrefixList M (compPrefixListCode L w₂)} : Set Code) P ↔
      Observes (universeComp ho') z'
        ({appPrefixList (M ++ L) w₁, appPrefixList M (compPrefixListCode L w₂)} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
           (RealizeQiSource.eval (universeComp ho) z (compSuffixListCode w₂ L)) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
           (RealizeQiSource.eval (universeComp ho') z' (compSuffixListCode w₂ L)))
```

Unconditional all-`n` `Fin 2` invariance (zero hypotheses, for all `M, rest : List Code`, `a, u, v : Code`, `m, k : ℕ`, `P : Pattern (Fin 2)`) is proved for five heterogeneous prefix-list families (all with arbitrary outer `appPrefixList M` lift): `two_invariant_pair_prefixList_diag`, `two_invariant_pair_prefixList_selfList`, `two_invariant_pair_prefixList_app_selfList`, `two_invariant_pair_prefixList_compPow`, `two_invariant_pair_prefixList_compPow_comp_right`, and `two_invariant_pair_prefixList_compPow_comp_left`, together with the four underlying mover `Coinc` dichotomies (`coinc_appPrefixList_compPrefixList_diag_iff`, `coinc_appPrefixList_compList_compPrefixList_iff`, `coinc_appPrefixList_app_compList_compPrefixList_iff`, `coinc_appPrefixList_compPow_compPrefixList_compPow_iff`) `[Lean]`.

## Scope Verdict

This settles the claimed narrow question in full — generalizing the length-1 application-vs-composition `Coinc` adjunction in `GeminiRecoverAppCompAdjunction` to arbitrary finite heterogeneous prefix lists `L`, establishing the exact nonempty critical-point equality dichotomy, discharging `PairSep` under either unequal critical points or unequal `codeShift`, and proving unconditional all-`n` `Fin 2` invariance (with arbitrary outer `appPrefixList M` lifts) for all five prefix-list families — which settles a new all-`n` two-point slice of Row 12 / Row 24 (`RECOVER`), without settling equal-shift equal-critical-point pairs (`crit b₁ = crit b₂ < crit (compList L)` with `codeShift w₁ = listCodeShift L + codeShift w₂`), `|I| ≥ 3` patterns on mixed app/comp prefixes, or full `RECOVER` `[Lean]`.

## What Is Still Open

1. **Equal-shift shielded prefix-list pairs**: when `crit b₁ = crit b₂ < crit (compList L)` and `codeShift w₁ = listCodeShift L + codeShift w₂`, neither `hne` nor `hshift` discharges `PairSep` automatically, so an independent separation witness is needed `[hand]`.
2. **Full Row 12 (`RECOVER`)**: stage-`n` atlases `Atlas z n = Atlas z' n` for `n ≥ 7` (including `[σ, γ(4))` at `n = 8` and `[μ, γ(4))` at `n = 9`) and general multi-point (`|I| ≥ 3`) invariance (`lanes/main/agents-2026-12-23/integrate-gemini-8/NOTE.md`) `[source]`.

## Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.coinc_appPrefixList_compPrefixList_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.crit_appPrefixListMover_eq_compPrefixListMover_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.coinc_appPrefixList_compPrefixList_diag_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.coinc_appPrefixList_compList_compPrefixList_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.coinc_appPrefixList_app_compList_compPrefixList_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.coinc_appPrefixList_compPow_compPrefixList_compPow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.two_invariant_pair_appPrefixList_compPrefixList_of_crit_ne_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.two_invariant_pair_appPrefixList_compPrefixList_of_shift_ne_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.two_invariant_pair_prefixList_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.two_invariant_pair_prefixList_selfList' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.two_invariant_pair_prefixList_app_selfList' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.two_invariant_pair_prefixList_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.two_invariant_pair_prefixList_compPow_comp_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction.two_invariant_pair_prefixList_compPow_comp_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
