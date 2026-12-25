# Row 35 (`pattern-order`, §§6–8): Exactness of `R, T⁺` for All Sizes and Refutation of `C₃` on All Four Open 5-Point Pairs

## Exact Lean statements (`LogicUnity.CrossRepo.GeminiPatOrdFourPairs`)

File: `/srv/vault/_Inbox/gemini/logic-unity/GeminiPatOrdFourPairs.lean` (1444 lines; compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, zero warnings).

```lean
theorem Pat.StepData.stepRel_trans {N : ℕ} {S : Pat N} (sd : Pat.StepData S)
    {p r s : Fin (S.size + sd.q)} (hpr : p ≤ r) (hrs : r ≤ s) :
    min (sd.stepRel p r) (sd.stepRel r s) ≤ sd.stepRel p s

theorem Pat.StepData.stepRel_respect {N : ℕ} {S : Pat N} (sd : Pat.StepData S)
    {p r s : Fin (S.size + sd.q)} (hpr : p ≤ r) (hrs : r ≤ s) :
    min (sd.stepRel p s) (sd.stepRel r s + 1) ≤ sd.stepRel p r

theorem all_four_pairs_undecided_by_DWRT :
    (Pat.Covered A1 P1 ∧ (∀ S, Pat.Stage P1 S → ¬ Pat.CoveredBelowTop A1 S) ∧ (∀ S, Pat.Stage A1 S → ¬ Pat.Covered P1 S)) ∧
    (Pat.Covered A2 P2 ∧ (∀ S, Pat.Stage P2 S → ¬ Pat.CoveredBelowTop A2 S) ∧ (∀ S, Pat.Stage A2 S → ¬ Pat.Covered P2 S)) ∧
    (Pat.Covered A3 P3 ∧ (∀ S, Pat.Stage P3 S → ¬ Pat.CoveredBelowTop A3 S) ∧ (∀ S, Pat.Stage A3 S → ¬ Pat.Covered P3 S)) ∧
    (Pat.Covered A4 P4 ∧ (∀ S, Pat.Stage P4 S → ¬ Pat.CoveredBelowTop A4 S) ∧ (∀ S, Pat.Stage A4 S → ¬ Pat.Covered P4 S))
```

All hypotheses of `Pat N` (finite pattern on `Fin size` with `0 < size`, `rel i j ≤ N`, `rel i i = N`, transitivity, respect) and `StepData S` (`a < c`, `a ≤ d`, `0 < q`, strictly increasing `Y : Fin q → Fin S.size` with `a ≤ Y i < c`, `1 ≤ S.rel a c`, `a < d → 2 ≤ S.rel a d`, exact `R`/`T⁺` relation formulas matching `NOTE.md` §6.1 and `scratch/stage.cpp`) are explicit in the structures; `Pat.Stage` is reflexive-transitive closure under `StepData.apply`; `Pat.Covered Q S` is a strictly increasing relation-preserving map `Fin Q.size → Fin S.size`; `Pat.CoveredBelowTop Q S` additionally requires `∀ i, f i < S.top`. `[Lean]`

## Scope verdict

This settles the claimed narrow question in full—proving exactness of `R` and `T⁺` for all orders `N` and all finite sizes `n`, and proving in Lean that `D, W, R, T⁺` cannot decide any of the four open 5-point pairs `(P₁, A₁), …, (P₄, A₄)` of `pattern-order/NOTE.md` §§7–8—and settles part of Row 35 (refuting `C₃` in Lean on all four pairs without closing the semantic question `e(A_e) < e(P_e)` vs `e(A_e) = e(P_e)` or finding a complete rule set for order 3).

## What is still open

1. **Semantic comparison of the four pairs** (`NOTE.md` §8): whether `e(A_e) = e(P_e)` or `e(A_e) < e(P_e)` in the true order-3 pattern semantics (`P ≺_3 Q`), and in particular whether the 4 pairs are genuinely strict inequalities that require a new sound rule beyond `D, W, R, T⁺`. `[source]`
2. **Complete sound rule set for order 3** (`NOTE.md` §8): finding a sound rule (such as a reflection/tower rule capable of deriving `P_e ⊢ A_e ⊕ •` or `A_e ⊢ P_e` on whichever direction is semantically true) that restores completeness at order 3. `[source]`
3. **Link to the repo's semantic pattern-order definitions**: this module is self-contained and defines `Pat`, `StepData`, `Stage`, `Covered`, `CoveredBelowTop` directly from `NOTE.md` §§1, 6.1 and `scratch/stage.cpp` without importing `RoadFiniteProofOrder`. `[Lean]`

## `#print axioms` output (verbatim)

```text
'LogicUnity.CrossRepo.GeminiPatOrdFourPairs.Pat.StepData.stepRel_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdFourPairs.Pat.StepData.stepRel_respect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdFourPairs.all_four_pairs_undecided_by_DWRT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof summary and methods

- **Exactness for all `N` and all `n`** (`stepRel_trans`, `stepRel_respect`): case split over the `classify : Fin (S.size + q) → Fin S.size ⊕ Fin q` partition into old (`emb`) and inserted (`ins`) points, closed directly from `S.trans`, `S.respect`, and linear arithmetic (`omega`). This upgrades the finite `K ≤ 6` check of `exact3.cpp` (27,549,868 steps, `NOTE.md` §6.1 `[source]`) to a universal proof. `[Lean]`
- **Four pairs verified against `scratch/stage.cpp`**: `P₁..P₄` and `A₁..A₄` match the tuple encodings in `NOTE.md` §§7–8 and `stage.cpp`'s `mk` relation builder (double-checked via Python before formalization `[computation]`), and `P_e` covers `A_e` for all `e ∈ {1,2,3,4}` (`P1_covers_A1`..`P4_covers_A4`). `[Lean]`
- **Non-derivability of `P_e ⊢ A_e ⊕ •`** (`P1_not_strict_A1`..`P4_not_strict_A4`): four step-preserved invariants `InvP1`..`InvP4`. Notably, `No3Then2 S := ∀ u < v < w, ¬(rel u v = 3 ∧ 2 ≤ rel v w)` is preserved by `step` on its own and holds on `P₂, P₃, A₂, A₃, A₄`, cutting `InvP2` and `InvP3` down to minimal 2–3 field invariants without auxiliary `a`-clamping clauses. `[Lean]`
- **Non-derivability of `A_e ⊢ P_e`** (`A1_not_covers_P1`..`A4_not_covers_P4`): a unified tracked-anchor invariant `BaseA S a₀` (`NoChain3`, `Prop2`, `PropG`, `PropJ`, extending the §8 hand proof for `A₁` `[source]`) paired with `InvP_e` and a top-uniqueness invariant `UniqA_e S a₀` forces any covering `f : P_e → S` to map `4 ↦ S.top` and `1 ↦ a₀`, whence `f 0 < a₀ < f 3` (or `f 2` for `P₄`) with `rel = 3` contradicts `PropJ`. `[Lean]`
