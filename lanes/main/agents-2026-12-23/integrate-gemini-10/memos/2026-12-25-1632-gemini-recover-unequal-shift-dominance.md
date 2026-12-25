# Row 12 / Row 24 (`RECOVER`) — Asymptotic Dominance, Automatic Separation, Bounded Coincidence, and Unconditional All-`n` `Fin 2` Invariance for Unequal-Shift Code Pairs

**Module**: `LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverUnequalShiftDominance.lean`), checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverUnequalShiftDominance.lean` (exit 0, zero warnings, no `sorry`, no `native_decide`, imports only `LogicUnity.CrossRepo.GeminiRecoverCompCoinc`, never `RoadFiniteProofOrder`) `[Lean]`.
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1632-gemini-recover-unequal-shift-dominance.md` (`Status: DONE`).

## Exact Lean Statements of Main Theorems (All Hypotheses) `[Lean]`

In `namespace LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance` with `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `codeShift (.gen) = 1`, `codeShift (.app _ b) = codeShift b`, `codeShift (.comp a b) = codeShift a + codeShift b`, `codeThreshold (.gen) = 0`, `codeThreshold (.comp a b) = max (codeThreshold a) (codeThreshold b)`, `codeThreshold (.app a b) = max (codeThreshold a) (codeThreshold b) + codeShift a`, `substCode w` substituting `w` for `.gen`, `rightIter w 0 = w`, `rightIter w (m + 1) = .app w (rightIter w m)`, `leftPow w 0 = w`, `leftPow w (m + 1) = .app (leftPow w m) w`, `compPow w 0 = w`, `compPow w (r + 1) = .comp w (compPow w r)`:

```lean
theorem act_lt_of_codeShift_lt_base (z : Self ho) (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ < codeShift c₂) {x : Set.Iio o}
    (hx : kappa Alg (RealizeQiSource.eval Cmp z w)
      (max (codeThreshold c₁) (codeThreshold c₂)) ≤ x) :
    (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) x <
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) x

theorem two_invariant_pair_iff_bounded_coinc_of_codeShift_ne_base
    (z : Self ho) (z' : Self ho') (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ ≠ codeShift c₂) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({substCode w c₁, substCode w c₂} : Set Code) P ↔
      Observes Cmp' z' ({substCode w c₁, substCode w c₂} : Set Code) P) ↔
    ((∃ x : Set.Iio o,
        max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
            ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))) ≤ x ∧
        x < kappa Alg (RealizeQiSource.eval Cmp z w)
          (max (codeThreshold c₁) (codeThreshold c₂)) ∧
        (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) x =
          (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) x) ↔
     (∃ x' : Set.Iio o',
        max ((Alg').crit (RealizeQiSource.eval Cmp' z' (substCode w c₁)))
            ((Alg').crit (RealizeQiSource.eval Cmp' z' (substCode w c₂))) ≤ x' ∧
        x' < kappa Alg' (RealizeQiSource.eval Cmp' z' w)
          (max (codeThreshold c₁) (codeThreshold c₂)) ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' (substCode w c₁)) x' =
          (Alg').act (RealizeQiSource.eval Cmp' z' (substCode w c₂)) x'))

theorem two_invariant_of_codeShift_ne_of_kappa_le_max_crit_base
    (z : Self ho) (z' : Self ho') (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ ≠ codeShift c₂)
    (hdom : kappa Alg (RealizeQiSource.eval Cmp z w)
      (max (codeThreshold c₁) (codeThreshold c₂)) ≤
      max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
          ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c₁, substCode w c₂} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c₁, substCode w c₂} : Set Code) P

theorem two_invariant_of_threshold_le_rightIter_compPow
    (z : Self ho) (z' : Self ho') (w c : Code) (k r : ℕ)
    (hthr : codeThreshold c ≤ k) (hshift : codeShift c ≠ r + 1)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c, compPow (rightIter w k) r} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c, compPow (rightIter w k) r} : Set Code) P

theorem two_invariant_leftPow_vs_rightIter_compPow
    (z : Self ho) (z' : Self ho') (w : Code) (m k r : ℕ)
    (hmk : m ≤ k) (hr : 1 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow (rightIter w k) r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow (rightIter w k) r} : Set Code) P
```

Also proved: `pairSep_of_codeShift_ne_base` (automatic named separation for all unequal-shift pairs), `coinc_iff_bounded_of_codeShift_ne_base`, `no_coinc_of_codeShift_ne_of_kappa_le_max_crit_base`, `coinc_at_crit_gen_comp_selfApp` (sharpness witness: `.gen` and `.comp .gen (.app .gen .gen)` meet at `crit z < kappa z 1` and strictly separate from `kappa z 1` onward), and `two_invariant_base_vs_rightIter_compPow` `[Lean]`.

## Scope Verdict

This settles the claimed narrow question in full — proving universal asymptotic dominance and automatic `PairSep` for all unequal-shift `Code` pairs, reducing `Fin 2` invariance for every unequal-shift pair to coincidence strictly below `kappa (eval w) (max (codeThreshold c₁) (codeThreshold c₂))`, and proving unconditional all-`n` `Fin 2` invariance for all threshold-dominated unequal-shift pairs (including `{substCode w c, compPow (rightIter w k) r}` whenever `codeThreshold c ≤ k` and `codeShift c ≠ r + 1`, and `{leftPow w m, compPow (rightIter w k) r}` for `m ≤ k`, `1 ≤ r`) — which settles a new all-`n` unequal-shift slice of Row 12 / Row 24 (`RECOVER`), without settling sub-threshold unequal-shift coincidences, general `|I| ≥ 3` patterns, or full `RECOVER` `[Lean]`.

## What Is Still Open

1. **Sub-threshold coincidences for unequal-shift pairs**: when `codeShift c₁ ≠ codeShift c₂` and `max (crit (substCode w c₁)) (crit (substCode w c₂)) < kappa (eval w) (max (codeThreshold c₁) (codeThreshold c₂))`, deciding whether coincidence in that bounded interval is `(z, z')`-invariant remains open in general `[hand]`.
2. **Full Row 12 (`RECOVER`)**: stage-`n` atlases `Atlas z n = Atlas z' n` for `n ≥ 7` (with `[γ(3), μ₄)` remaining at `n = 7`) and general multi-point (`|I| ≥ 3`) invariance for arbitrary word sets (`lanes/main/agents-2026-12-23/integrate-gemini-8/NOTE.md`) `[source]`.

## Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.eval_kappa_eventually_algebra' depends on axioms: [propext,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.act_lt_of_codeShift_lt_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.act_lt_of_codeShift_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.pairSep_of_codeShift_ne_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.pairSep_of_codeShift_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.coinc_iff_bounded_of_codeShift_ne_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.no_coinc_of_codeShift_ne_of_kappa_le_max_crit_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.coinc_at_crit_gen_comp_selfApp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.two_invariant_pair_iff_bounded_coinc_of_codeShift_ne_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.two_invariant_pair_iff_bounded_coinc_of_codeShift_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.two_invariant_of_codeShift_ne_of_kappa_le_max_crit_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.two_invariant_of_codeShift_ne_of_kappa_le_max_crit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.two_invariant_of_threshold_le_rightIter_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.two_invariant_leftPow_vs_rightIter_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance.two_invariant_base_vs_rightIter_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
