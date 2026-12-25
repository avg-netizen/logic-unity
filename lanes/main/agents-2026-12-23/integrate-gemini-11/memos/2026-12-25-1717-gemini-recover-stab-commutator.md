# Row 12 / Row 24 (`RECOVER`): `κ`-Orbit Stabilization Index Separation for Same-Critical-Point Commutators

- **Status**: `DONE`
- **Lean module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverStabCommutator.lean` (`LogicUnity.CrossRepo.GeminiRecoverStabCommutator`)
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1717-gemini-recover-stab-commutator.md`
- **Verification**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverStabCommutator.lean` exited 0 with zero warnings, zero `sorry`, zero `native_decide`, and no import of `RoadFiniteProofOrder`.

## Exact Lean Statements of the Main Theorems [Lean]

```lean
-- Master Theorem 1 (Abstract EmbeddingAlgebra with ComposeLaws):
theorem comp_comm_ne_at_kappa_of_stabIndex_ne
    {α : Type u} [LinearOrder α] {E : EmbeddingAlgebra α} (C : ComposeLaws E)
    {a b g : E.A} {s₁ s₂ : ℕ}
    (ha : StabilizesOnKappa E a g s₁) (hb : StabilizesOnKappa E b g s₂)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hne : stabIndex E a g s₁ ≠ stabIndex E b g s₂) :
    let K := max (stabIndex E a g s₁) (stabIndex E b g s₂) - 1
    E.act (C.comp a b) (kappa E g K) ≠ E.act (C.comp b a) (kappa E g K)

-- Main Theorem 2 (All-n Fin 2 Invariance for Distinct-stabIndex Commutators):
theorem two_invariant_comp_comm_of_stabIndex_ne
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w u v : Code)
    (hne : stabIndex (universeAlgebra ho)
        (RealizeQiSource.eval (universeComp ho) (RealizeQiSource.eval (universeComp ho) z w) u)
        (RealizeQiSource.eval (universeComp ho) z w) (codeShift u) ≠
      stabIndex (universeAlgebra ho)
        (RealizeQiSource.eval (universeComp ho) (RealizeQiSource.eval (universeComp ho) z w) v)
        (RealizeQiSource.eval (universeComp ho) z w) (codeShift v))
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({.comp (substCode w u) (substCode w v), .comp (substCode w v) (substCode w u)} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({.comp (substCode w u) (substCode w v), .comp (substCode w v) (substCode w u)} : Set Code) P

-- Main Theorem 3 (Zero-Hypothesis Same-Critical-Point Family: compPow vs. leftPow):
theorem two_invariant_comp_comm_compPow_leftPow
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (r m : ℕ) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({.comp (compPow w r) (leftPow w m), .comp (leftPow w m) (compPow w r)} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({.comp (compPow w r) (leftPow w m), .comp (leftPow w m) (compPow w r)} : Set Code) P

-- Main Theorem 5 (Zero-Hypothesis Same-Critical-Point, Equal-Shift Family):
theorem two_invariant_comp_comm_rightIter_app_self
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hgap : m₁ + 2 ≤ m₂)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({.comp (.app (rightIter w m₁) w) (.app (rightIter w m₂) w),
        .comp (.app (rightIter w m₂) w) (.app (rightIter w m₁) w)} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({.comp (.app (rightIter w m₁) w) (.app (rightIter w m₂) w),
        .comp (.app (rightIter w m₂) w) (.app (rightIter w m₁) w)} : Set Code) P
```

## Verdict
This settles the claimed narrow question (affirmative) and advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) by closing the distinct-`stabIndex` case of Open Item #1 from `2026-12-25-1700-gemini-recover-commutator-sep.md` (same-critical-point composition commutators), while leaving full `RECOVER` and equal-`stabIndex` same-critical-point commutators open [Lean].

## Summary of Results [Lean]
1. **Abstract `stabIndex` Commutator Law**: For `stabIndex E a g s := sInf {M | ∀ k ≥ M, a(κ_k(g)) = κ_{k+s}(g)}`, if `a, b` stabilize on `κ(g)` with positive shifts `s₁, s₂` and `stabIndex a ≠ stabIndex b`, then `a ∘ b` and `b ∘ a` disagree at `κ_{max(N₁,N₂)-1}(g)` (`comp_comm_ne_at_kappa_of_stabIndex_ne`), hence `a ∘ b ≠ b ∘ a` (`comp_comm_ne_of_stabIndex_ne`) and commuting elements must share the same `stabIndex` (`stabIndex_eq_of_comp_comm`).
2. **Pure-Algebra `stabIndex` Laws (zero Laver tables)**: `stabIndex (compPow g r) g (r + 1) = 0` (`stabIndex_compPow_eq_zero`); `stabIndex (rightIter g m) g 1 = m` (`stabIndex_rightIter_eq`); whenever `crit g < crit h`, `∃ k` with `(h · g)(κ_k(g)) > κ_{k+1}(g)` (`act_app_kappa_gt_of_crit_gt`), giving `1 ≤ stabIndex (h · g) g 1` (`stabIndex_app_right_pos_of_crit_gt`) and `1 ≤ stabIndex (leftPow g m) g 1` for all `m ≥ 1` (`stabIndex_leftPow_pos`); and `m ≤ stabIndex ((rightIter g m) · g) g 1 ≤ m + 1` for `m ≥ 1` (`stabIndex_rightIter_app_gen_bounds`).
3. **All-`n` `Fin 2` Invariance & Context Closures**: `pairSep_comp_comm_of_stabIndex_ne` lifts `comp_comm_ne_at_kappa_of_stabIndex_ne` to named `γ`-separation, yielding unconditional `Fin 2` invariance for `{substCode w u ∘ substCode w v, substCode w v ∘ substCode w u}` (`two_invariant_comp_comm_of_stabIndex_ne`), left-composition contexts `{c ∘ (u ∘ v), c ∘ (v ∘ u)}` (`two_invariant_left_ctx_comp_comm_of_stabIndex_ne`), and iterated left-application prefix lists (`two_invariant_appPrefix_comp_comm_of_stabIndex_ne`). Three concrete same-critical-point families follow with zero stage/Laver hypotheses: `compPow w r` vs. `leftPow w m` (all `r, m`, including left-context closure `two_invariant_left_ctx_comp_comm_compPow_leftPow`), `compPow w r` vs. `substCode w c · w` (`crit w < crit (substCode w c)`), and `(rightIter w m₁) · w` vs. `(rightIter w m₂) · w` (`1 ≤ m₁`, `m₁ + 2 ≤ m₂`, same critical point AND same shift).

## What Is Still Open
1. **Equal-`stabIndex`, same-critical-point commutators**: pairs `{u ∘ v, v ∘ u}` where `crit u = crit v` and `stabIndex u = stabIndex v` (e.g., adjacent `m₂ = m₁ + 1` in `(rightIter w m) · w`, or `leftPow w m₁` vs. `leftPow w m₂` when both have the same stabilization index).
2. **General same-critical-point `PairSep` / full Row 24 (`Fin 2`)**: arbitrary `{w₁, w₂}` with `crit w₁ = crit w₂` and equal `codeShift` that are not commutators.
3. **Full Row 12 (`RECOVER`, `|ι| ≥ 3`)**: extending all-`n` invariance beyond `Fin 2` to arbitrary finite `ι` and finite `W` without `Leveled` or `PairSep`.

## `#print axioms` Output (Verbatim) [Lean]
```text
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.comm_ne_of_agree_and_disagree_at_image' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.comm_ne_of_disagree_and_agree_at_image' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.comm_ne_on_orbit_of_agree_and_disagree' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.comp_comm_ne_at_kappa_of_stabIndex_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.comp_comm_ne_of_stabIndex_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.stabIndex_eq_of_comp_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.stabIndex_compPow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.stabIndex_rightIter_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.act_app_kappa_gt_of_crit_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.stabIndex_app_right_pos_of_crit_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.stabIndex_leftPow_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.stabIndex_rightIter_app_gen_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.pairSep_comp_comm_of_stabIndex_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.pairSep_left_ctx_comp_comm_of_stabIndex_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.two_invariant_comp_comm_of_stabIndex_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.two_invariant_left_ctx_comp_comm_of_stabIndex_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.two_invariant_appPrefix_comp_comm_of_stabIndex_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.two_invariant_comp_comm_compPow_leftPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.two_invariant_comp_comm_compPow_app_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.two_invariant_comp_comm_rightIter_app_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverStabCommutator.two_invariant_left_ctx_comp_comm_compPow_leftPow' depends on axioms: [propext, Classical.choice, Quot.sound]
```
