# RECOVER (Row 12 / Row 24): Exact All-Regime Coincidence Dichotomy for `{.app g a, .comp h a}` and Zero-Hypothesis All-`n` `Fin 2` Invariance

**Status: DONE** — verified with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAppCompFullDichotomy.lean` (zero errors, zero warnings, zero `sorry`, zero `native_decide`, no `RoadFiniteProofOrder` import). `[Lean]`

## Main Lean Statements (with all hypotheses)

```lean
-- Master all-regime coincidence equivalences (zero critical-point or Leveled hypotheses)
theorem coinc_app_vs_comp_iff_of_le
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (g h a : Self ho)
    (hle : ∀ y : Set.Iio o, (universeAlgebra ho).act g y ≤ (universeAlgebra ho).act h y) :
    Coinc ((universeAlgebra ho).app g a) ((universeComp ho).comp h a) ↔
      (universeAlgebra ho).crit a < (universeAlgebra ho).crit g ∧
      ∃ x : Set.Iio o, (universeAlgebra ho).crit a ≤ x ∧ x < (universeAlgebra ho).crit g ∧
        (universeAlgebra ho).act g ((universeAlgebra ho).act a x) =
          (universeAlgebra ho).act h ((universeAlgebra ho).act a x)

theorem coinc_app_vs_compPrefix_left_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (L : List (Self ho)) (g a : Self ho) :
    Coinc ((universeAlgebra ho).app g a) ((universeComp ho).comp (compPrefixMover L g) a) ↔
      (universeAlgebra ho).crit a < (universeAlgebra ho).crit g ∧
      ∀ u ∈ L, (universeAlgebra ho).act g ((universeAlgebra ho).act a ((universeAlgebra ho).crit a)) <
        (universeAlgebra ho).crit u

theorem coinc_app_vs_compPrefix_inner_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (L : List (Self ho)) (g a : Self ho) :
    Coinc ((universeAlgebra ho).app g a) ((universeComp ho).comp g (compPrefixMover L a)) ↔
      (universeAlgebra ho).crit a < (universeAlgebra ho).crit g ∧
      ∀ u ∈ L, (universeAlgebra ho).act a ((universeAlgebra ho).crit a) < (universeAlgebra ho).crit u

theorem coinc_app_vs_compSuffix_inner_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (L : List (Self ho)) (g a : Self ho) :
    Coinc ((universeAlgebra ho).app g a) ((universeComp ho).comp g (compSuffixMover a L)) ↔
      (universeAlgebra ho).crit a < (universeAlgebra ho).crit g ∧
      ∀ u ∈ L, (universeAlgebra ho).crit a < (universeAlgebra ho).crit u

theorem coinc_app_vs_compPow_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (g a : Self ho) (k : ℕ) :
    Coinc ((universeAlgebra ho).app g a) ((universeComp ho).comp (compPowMover g k) a) ↔
      (k = 0 ∧ (universeAlgebra ho).crit a < (universeAlgebra ho).crit g) ∨
      (0 < k ∧ (universeAlgebra ho).act a ((universeAlgebra ho).crit a) < (universeAlgebra ho).crit g)

-- Exact left-composition coincidence lift and zero-hypothesis all-n Fin 2 invariance
theorem coinc_compPrefixMover_left_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (C : List (Self ho)) (f₁ f₂ : Self ho) :
    Coinc (compPrefixMover C f₁) (compPrefixMover C f₂) ↔
      (∃ c ∈ C, (universeAlgebra ho).crit c < (universeAlgebra ho).crit f₁ ∧
        (universeAlgebra ho).crit c < (universeAlgebra ho).crit f₂) ∨
      Coinc f₁ f₂

theorem two_invariant_app_vs_compPrefix_left_ctx
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M C L : List Code) (g a : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList M (compPrefixCode C (.app g a)),
        appPrefixList M (compPrefixCode C (.comp (compPrefixCode L g) a))} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList M (compPrefixCode C (.app g a)),
        appPrefixList M (compPrefixCode C (.comp (compPrefixCode L g) a))} : Set Code) P
-- Analogous zero-hypothesis context-lifted Fin 2 theorems are proved in the same file for:
-- two_invariant_app_vs_compPrefix_inner_ctx, two_invariant_app_vs_compSuffix_inner_ctx,
-- two_invariant_app_vs_compPow_ctx, plus base specializations self / left / mid / right / compPow.
```

## Scope Verdict
This settles the narrowed sub-question (Open Item #1 of `2026-12-25-1710-gemini-recover-app-comp-dominance.md` [source]): it closes all three regimes—dominated (`crit g ≤ crit a`), intermediate (`crit a < crit g ≤ a(crit a)`), and shielded (`a(crit a) < crit g`)—simultaneously for `{.app g a, .comp h a}` across the four structured families above under arbitrary outer `appPrefixList M` and `compPrefixCode C` contexts, which advances **part** of Row 12 / Row 24 (`RECOVER`) and does not settle full `RECOVER`. `[Lean]`

## What Is Still Open
1. **Unstructured general `{.app g a, .comp h a}`**: `coinc_app_vs_comp_iff_of_le` reduces `Coinc (g · a) (h ∘ a)` to `∃ x ∈ [crit a, crit g), g(a(x)) = h(a(x))` whenever `g ≤ h` pointwise `[Lean]`, but arbitrary pairs `(g, h)` not ordered pointwise (or not of the four prefix/suffix/power shapes) remain open. `[hand]`
2. **Higher-arity (`Fin k`, `k ≥ 3`) and full finite-set `RECOVER`**: all invariance theorems here are for `Fin 2` pairs `{w₁, w₂}` (lifted through arbitrary `appPrefixList M` and `compPrefixCode C` contexts), leaving `Fin 3+` patterns and arbitrary finite code sets open. `[source]`
3. **General unequal-shift pairs outside `{.app g a, .comp h a}`** (e.g., higher-depth `leftPow` vs `compPow` pairs such as `{leftPow w 4, compPow w 1}` where coincidence is not determined solely by `crit a`, `a(crit a)`, `g(a(crit a))`). `[hand]`

## Proof Summary & Sharpness
- **Pointwise split (`act_app_lt_act_comp_of_crit_le`, `act_app_eq_act_comp_of_lt_crit`)**: for `x ≥ crit g`, `x < g(x)` and the braid law `(g · a)(g(x)) = g(a(x))` force `(g · a)(x) < (g ∘ a)(x)`; for `x < crit g`, `g(x) = x` gives `(g · a)(x) = (g ∘ a)(x)`. This immediately forces any coincidence with `h ∘ a` (`g ≤ h`) to lie in `[crit a, crit g)`. `[Lean]`
- **Intermediate-regime sharpness (`intermediate_regime_separation`)**: for every strong mover `z : Self ho`, setting `a = z`, `g = z · z`, `u = (z · z) · (z · z)` gives `crit a < crit g = a(crit a)` and strictly separates all three thresholds: `Coinc (g · a) (g ∘ a)`, `Coinc (g · a) (g ∘ (a ∘ u))`, and `Coinc (g · a) (g ∘ (u ∘ a))` all hold, while `Coinc (g · a) ((g ∘ g) ∘ a)` and `Coinc (g · a) ((u ∘ g) ∘ a)` both fail. `[Lean]`
- **Mover-invariance & context lift (`two_invariant_appPrefix_compPrefix_of_codeShift_ne`)**: `crit a < crit g`, `a(crit a) < crit u` (`= crit (a · a) < crit u`), and `g(a(crit a)) < crit u` (`= crit (g · (a · a)) < crit u`) are all mover-invariant by `RoadRecover.cross_rank`; `codeShift (.app g a) < codeShift w₂` discharges `PairSep` unconditionally via `pairSep_of_codeShift_ne`; `coinc_compPrefixMover_left_iff` and `recover_appPrefixList_pair_iff` lift through arbitrary `compPrefixCode C` and `appPrefixList M`. `[Lean]`

## `#print axioms` Output (verbatim)
```text
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_comp_iff_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_comp_right_iff_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_compPrefix_left_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_compPrefix_inner_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_compSuffix_inner_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_compPow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.intermediate_regime_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_compPrefixMover_left_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_appPrefix_compPrefix_of_codeShift_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_compPrefix_left_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_compPrefix_inner_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_compSuffix_inner_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_compPow_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_comp_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_comp_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_comp_mid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_comp_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
