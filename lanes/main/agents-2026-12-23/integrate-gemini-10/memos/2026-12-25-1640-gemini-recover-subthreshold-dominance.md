# Memo: Row 12 (`RECOVER`) — Sub-Threshold Dominance, Named-Grid Separation, and All-`r` `{leftPow w 2/3, compPow w r}` `Fin 2` Invariance

- **Status**: `DONE`
- **Lean module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverSubThresholdDominance.lean` (`LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance`)
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1640-gemini-recover-subthreshold-dominance.md`
- **Verification**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverSubThresholdDominance.lean` — exit `0`, zero warnings, zero `sorry`, zero `native_decide`, no `RoadFiniteProofOrder` import `[Lean]`.

## 1. Main Lean Statements (All Hypotheses Included)

Here `o : Ordinal.{u}`, `ho : IsSuccPrelimit o`, `o' : Ordinal.{v}`, `ho' : IsSuccPrelimit o'`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `γ := RealizeAbstractTables.gamma (universeAlgebra ho)` `[Lean]`.

```lean
theorem two_invariant_of_grid_dominance (z : Self ho) (z' : Self ho') (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ < codeShift c₂) {ks : List ℕ}
    (hgrid : GridDominates z
      (RealizeQiSource.eval Cmp z (substCode w c₁))
      (RealizeQiSource.eval Cmp z (substCode w c₂))
      (max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
           ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))))
      (kappa Alg (RealizeQiSource.eval Cmp z w) (max (codeThreshold c₁) (codeThreshold c₂)))
      ks)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c₁, substCode w c₂} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c₁, substCode w c₂} : Set Code) P

theorem two_invariant_of_subthreshold_dominance_base (z : Self ho) (z' : Self ho')
    (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ < codeShift c₂)
    (hdom : kappa Alg (RealizeQiSource.eval Cmp z w)
      (max (codeThreshold c₁) (codeThreshold c₂) + codeShift c₁) ≤
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂))
        (max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
             ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂)))))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c₁, substCode w c₂} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c₁, substCode w c₂} : Set Code) P

theorem two_invariant_of_threshold_add_shift_le_compPow (z : Self ho) (z' : Self ho')
    (w c : Code) (r : ℕ)
    (hsum : codeThreshold c + codeShift c ≤ r + 1)
    (hshift : codeShift c < r + 1)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c, compPow w r} : Set Code) P

theorem two_invariant_leftPow_two_vs_compPow (z : Self ho) (z' : Self ho')
    (w : Code) (r : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 2, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 2, compPow w r} : Set Code) P

theorem two_invariant_leftPow_three_vs_compPow (z : Self ho) (z' : Self ho')
    (w : Code) (r : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 3, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 3, compPow w r} : Set Code) P
```

## 2. Scope Verdict

This settles the claimed sub-threshold unequal-shift dominance question (with automatic `PairSep`, model-independent finite `γ`-grid transfer, the `{substCode w c, compPow w r}` law for `codeThreshold c + codeShift c ≤ r + 1`, and complete all-`r` `Fin 2` invariance for `{leftPow w 2, compPow w r}` and `{leftPow w 3, compPow w r}`), which is a strict part of the open all-`n` `Fin 2` invariance problem in Row 12 (`RECOVER`) `[Lean]`.

## 3. Method & Additional Verified Lemmas

- **Strict generalization of `1632`**: In `2026-12-25-1632-gemini-recover-unequal-shift-dominance.md`, unequal-shift strict dominance required `kappa (eval w) T ≤ max (crit₁) (crit₂)` `[source]`. By inserting a finite named `γ`-grid `GridDominates z a₁ a₂ lo hi ks` bridging `[max crit, kappa (eval w) T)` and transferring it model-independently via `RealizeQiComparison.orderIso` (`gridDominates_transfer`), `two_invariant_of_grid_dominance` eliminates all coincidences in both `z` and `z'` whenever the grid steps satisfy `a₁ (γ k) ≤ a₂ lo` `[Lean]`.
- **One-step specialization & automatic `PairSep`**: Setting `ks = [kT]` (the index of `rightIter w T`) yields `two_invariant_of_subthreshold_dominance_base`, needing only `kappa (eval w) (T + codeShift c₁) ≤ act (eval (substCode w c₂)) (max crit₁ crit₂)` `[Lean]`. Meanwhile `pairSep_of_codeShift_ne_base` gives `PairSep` automatically for every unequal-shift pair, yielding zero-`hsep` named coincidence invariance (`two_invariant_of_named_coinc_of_codeShift_ne_base`) `[Lean]`.
- **Concrete all-`n`, all-`w` families**:
  - `two_invariant_leftPow_vs_compPow_of_le`: `{leftPow w m, compPow w r}` is `Fin 2`-invariant for all `m ≤ r`, `1 ≤ r` `[Lean]`.
  - `two_invariant_leftPow_two_vs_compPow`: settles `{(w · w) · w, w^{r+1}}` for every `r : ℕ` (`r = 0` equal-shift coincidence at `κ₂`; `r = 1` sub-threshold coincidence at `crit w`; `r ≥ 2` sub-threshold dominance) `[Lean]`.
  - `two_invariant_leftPow_three_vs_compPow`: settles `{(((w · w) · w) · w), w^{r+1}}` for every `r : ℕ` (`r = 0` equal-shift coincidence at `κ₃` with distinct critical points `κ₂ ≠ κ₀`; `r ≥ 1` sub-threshold dominance since `w^{r+1}(κ₂) ≥ κ₄ = κ(3 + 1)`) `[Lean]`.

## 4. What Is Still Open

1. **Non-dominated sub-threshold unequal-shift pairs**: Unequal-shift pairs with `max crit₁ crit₂ < kappa (eval w) T` where neither a finite `γ`-grid dominates nor a named coincidence occurs (e.g., `{leftPow w m, compPow w r}` for `m ≥ 4` and small `r` with `1 ≤ r < m` where `crit(leftPow w m)` does not lift `w^{r+1}` above `κ(m + 1)`) remain open `[hand]`.
2. **General equal-shift pairs without a known `PairSep` witness**: Dropping `hsep` globally for arbitrary equal-shift pairs `c₁, c₂` (note: distinct codes `34` and `194` in `A₁₀` share period-tuples through `A₁₀`) remains open `[hand]`.
3. **Full Row 12 (`RECOVER`)**: All-`n` `Fin k` pattern invariance for `n ≥ 7` (both full `Fin 2` over arbitrary `S ⊆ Code` and higher arities `k ≥ 3`) remains open `[source]`.

## 5. `#print axioms` Output (Verbatim)

```text
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.eval_kappa_eventually_algebra' depends on axioms: [propext,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.act_lt_of_codeShift_lt_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.pairSep_of_codeShift_ne_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.act_lt_of_grid_dominance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.two_invariant_of_grid_dominance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.act_lt_of_subthreshold_dominance_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.two_invariant_of_subthreshold_dominance_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.two_invariant_of_named_coinc_of_codeShift_ne_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.two_invariant_of_threshold_add_shift_le_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.two_invariant_leftPow_vs_compPow_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.two_invariant_leftPow_two_vs_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance.two_invariant_leftPow_three_vs_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
