# Row 20 (`Track A: Limit.Exact`): Unconditional All-`i` `Inv` Band-Exclusion and Critical-Point Dichotomy

**Date:** 2026-12-25 · **Module:** `LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiTrackAInvBandExclusion.lean`) · **Build:** `EXIT_OK` via `/srv/vault/projects/gemini-mcp/bin/lean -j2` (zero warnings, zero `sorry`, zero `native_decide`, no `RoadFiniteProofOrder`).

## Main theorems (exact Lean statements, all hypotheses) [Lean]

In any `EmbeddingAlgebra.{0, w} ℕ` `D` with generator `z : D.A` (unconditional, no `Leveled` hypothesis):

```lean
theorem inv_band_exclusion {D : EmbeddingAlgebra.{0, w} ℕ} (z : D.A)
    {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) {m : ℕ}
    (hlt : D.act f m < kappa D z (i + 1)) (hne : D.act f m ≠ m) :
    m < kappa D z i ∧ D.act f m < kappa D z i

theorem inv_boundedBelow_band {D : EmbeddingAlgebra.{0, w} ℕ} (z : D.A)
    {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) :
    BoundedBelow D (kappa D z i - 1) (kappa D z (i + 1)) f

theorem inv_crit_dichotomy {D : EmbeddingAlgebra.{0, w} ℕ} (z : D.A)
    {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) :
    kappa D z (i + 1) ≤ D.crit f ∨
      (D.crit f < kappa D z i ∧ kappa D z (i + 1) ≤ D.act f (kappa D z i - 1))

theorem inv_multi_band_exclusion {D : EmbeddingAlgebra.{0, w} ℕ} (z : D.A)
    {i k : ℕ} {f : D.A} (hf : ∀ j, i ≤ j → j < i + k → f ∈ Inv z j) {m : ℕ}
    (hlt : D.act f m < kappa D z (i + k)) (hne : D.act f m ≠ m) :
    m < kappa D z i ∧ D.act f m < kappa D z i

theorem inv_prefix_crit_ge_kappa {D : EmbeddingAlgebra.{0, w} ℕ} (z : D.A)
    {k : ℕ} {f : D.A} (h0 : kappa D z 0 = 0) (hf : ∀ j < k, f ∈ Inv z j) :
    kappa D z k ≤ D.crit f
```

**Verdict:** This settles the narrow question in the negative (no `f ∈ Inv z i` can ever have a non-trivial image in `[κ_i, κ_{i+1})`, unconditionally for every `i : ℕ` and every `EmbeddingAlgebra ℕ`), and settles only a structural barrier for Row 20 (`Limit.Exact (root H)`) without deciding `Limit.Exact (root H)` or `(0, 7)` [Lean].

## What is still open

- **Row 20 (`Limit.Exact (root H)`):** whether every `ExactAt (root H) i n` holds under `H : Leveled` (in particular `(0, 7)` and `(0, 11)`, and `i ∈ {0, 1, 2}` with `9 ≤ n < κ₄` outside the settled pairs) remains open [source: `OPEN-TARGETS.md` §9].
- **Strict containment `RangeU (root H) i ⊊ Inv (root H) i`:** whether `Inv (root H) i` contains any element outside `RangeU (root H) i` (and whether any such element can transfer `Care` above `κ_{i+1}`) remains open [source: `2026-12-24-2135-gemini-track-a-inv-obstructions.md`].

## Summary of results [Lean]

1. **Exact sign preservation (`inv_step_lt_iff`, `inv_step_gt_iff`, `inv_step_eq_iff`):** Every `f ∈ Inv z i` preserves `<`, `>`, and `=` between `step z i` and `step z (i + 1)`.
2. **Universal critical-point obstructions (`not_mem_inv_of_care_crit`, `not_mem_inv_of_crit_in_band`):** In any `EmbeddingAlgebra ℕ`, `Care z (D.crit f) i → f ∉ Inv z i`, and every `n ∈ [κ_i, κ_{i+1})` satisfies `step z (i + 1) n < step z i n` (`step_succ_lt_step_in_band`), excluding any `f` with `D.crit f ∈ [κ_i, κ_{i+1})` from `Inv z i`.
3. **All-`i` band-exclusion for `RangeU z i` and `Inv z i` (`rangeU_band_exclusion`, `inv_band_exclusion`, `inv_boundedBelow_band`, `no_inv_image_in_band`):** First proved for `f = u_i · c ∈ RangeU z i` via `D.crit_app` and `D.act_app`; then lifted to all `f ∈ Inv z i` using `inv_act_uWord_app_eq_self` (`D.act f m < κ_{i+1} → D.act (u_i · f) m = D.act f m`).
4. **Sharp dichotomies & multi-band telescoping (`inv_crit_dichotomy`, `inv_act_in_band_dichotomy`, `inv_multi_band_exclusion`, `inv_multi_crit_dichotomy`, `inv_prefix_crit_ge_kappa`, `iterU_multi_band_exclusion`):** Any `f ∈ ⋂_{j ∈ [i, i + k)} Inv z j` (including `iterU z i k c`) jumps completely over `[κ_i, κ_{i+k})`; for `i = 0` with `κ_0 = 0`, `f ∈ ⋂_{j < k} Inv z j` forces `κ_k ≤ D.crit f`.
5. **Row 20 corollaries in `initial H` (`inv_comp_mem`, `inv_3_boundedBelow_3`, `no_inv_3_transfer_above_3`, `no_inv_transfer_in_band_root`, `inv_prefix_crit_ge_kappa_root`):** `Inv (root H) i` is closed under `(ops H).comp`, and `BoundedBelow (initial H) 3 κ₄ f` now holds for all `f ∈ Inv (root H) 3` (upgrading `GeminiTrackAInvSeparation.rangeU_3_boundedBelow_3` from `RangeU` to `Inv`).

## `#print axioms` output [Lean]

```text
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_step_lt_iff' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_step_gt_iff' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_step_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.not_mem_inv_of_care_crit' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.not_mem_inv_of_crit_in_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.rangeU_band_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_band_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_boundedBelow_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_crit_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_act_in_band_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_multi_band_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_multi_crit_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_prefix_crit_ge_kappa' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.iterU_multi_band_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_comp_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_3_boundedBelow_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.no_inv_3_transfer_above_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.no_inv_transfer_in_band_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_prefix_crit_ge_kappa_root' depends on axioms: [propext, Classical.choice, Quot.sound]
```
