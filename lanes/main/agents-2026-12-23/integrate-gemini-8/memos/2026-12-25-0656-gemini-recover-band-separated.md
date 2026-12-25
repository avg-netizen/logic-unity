# Memo: Unconditional All-`n` Multi-Point `RECOVER` for Band-Separated Active Movers (Row 12)

## Main Theorem (`LogicUnity.CrossRepo.GeminiRecoverBandSeparated.fin_invariant_band_separated`) [Lean]

```lean
-- With section variables:
--   {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
--   {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
--   Alg  := universeAlgebra ho,   Cmp  := universeComp ho
--   Alg' := universeAlgebra ho',  Cmp' := universeComp ho'
theorem fin_invariant_band_separated {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') {W : Set Code} (hW : W.Finite) (P : Pattern I)
    (hband : ∀ w ∈ W, ∀ i j : I, (P.lt i j ∨ P.lt j i) → P.move w i j →
      ∀ v ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z w) <
        (Alg).crit (RealizeQiSource.eval Cmp z v) →
        P.move v i i ∧ P.move v j j)
    (huniq : ∀ w ∈ W, (∃ i j : I, (P.lt i j ∨ P.lt j i) ∧ P.move w i j) →
      ∀ v ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z v) =
        (Alg).crit (RealizeQiSource.eval Cmp z w) → v = w) :
    Observes Cmp z W P ↔ Observes Cmp' z' W P
```

**Verdict [Lean]:** This settles **part of** Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) — specifically, the complete all-`n`, arbitrary-finite-`I`, arbitrary-finite-`W` invariance problem with arbitrarily many active movers (`|W_act| ≥ 2`) whenever active cross-point edges are band-separated and active codes have unique critical points in `W` — without settling full unrestricted multi-mover `RECOVER` or stage `n ≥ 7` full-orbit atlases.

## What Is Still Open [hand]

1. **Cross-band active edges**: patterns where an active code `w ∈ W` has a cross-point edge `P.move w i j` whose endpoints do not lie strictly below the next higher critical point in `W` (i.e., `hband` fails because some `v ∈ W` with `crit(v) > crit(w)` moves `i` or `j`).
2. **Same-band multi-mover interactions**: patterns where two distinct active codes `w₁ ≠ w₂` in `W` share the same critical point (`huniq` fails) or both act non-trivially inside the same critical band `[c_{r-1}, c_r)` (requiring joint orbit decomposition for non-commuting / overlapping movers).
3. **Full-orbit stage `n ≥ 7` atlases** (`ROW-12-RECOVER.md`): bridging unrestricted `Observes` (or `recover_atlas_eq`) at stage `n ≥ 6` / `n ≥ 7` where arbitrary overlapping mover words interact.

## `#print axioms` Output [Lean]

Checked via `/srv/vault/projects/gemini-mcp/bin/lean -j2` (`EXIT_CODE=0`, zero warnings, zero `sorry`, zero `native_decide`, no `RoadFiniteProofOrder` import):

```text
'LogicUnity.CrossRepo.GeminiRecoverBandSeparated.fin_invariant_band_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparated.fin_invariant_band_separated_distinct_crit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparated.fin_invariant_band_separated_single_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparated.kappa_lt_crit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparated.act_kappa_add_lower_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture & General Laws [Lean]

- **Universal critical-orbit transfer (`kappaCode`, `kappa_lt_crit_iff`) [Lean]**: For any `w : Code` and `t : ℕ`, `kappaCode w t` realizes `kappa (eval z w) t` as `crit (eval z (kappaCode w t))`. By `crit_lt_transfer` (from `GeminiRecoverTwoPoints`), the exact integer index `T = interiorT g c_hi` at which the critical orbit `kappa g` first reaches or exceeds the next critical point `c_hi` is invariant between `z` and `z'`.
- **Additive lower-critical separation (`act_kappa_add_lower_crit_ne`) [Lean]**: For any `g, h : Self ho` and critical point `c*` with `crit h ≤ c* < crit g`, `h(kappa g r₁) + h(c*) ≠ kappa g r₂ + c*` for all `r₁, r₂ : ℕ` (proved via `IsCrit` closure, right cancellation, and `act_gt_of_crit_le`).
- **Unified multi-band realization (`fin_transfer_band_separated`) [Lean]**: Partition the sorted witnesses `u : Fin k → Subtype (< o)` into bands `0, 1, …, m` relative to the distinct critical points `c 0 < … < c (m-1)` of `W`.
  - Band `0` (`u < c 0`): mapped to finite ordinals `a.val : Ordinal.{v}`.
  - Passive band `r ≥ 1`: mapped to `c'(r-1) + tail a` (where `tail a := r * (k + 1) + col a` encodes both band index and column injectively via `tail_inj`).
  - Active interior band `1 ≤ r < m` with unique active mover `g = eval z (rep (r-1))`: decomposed into `lvl a ∈ [0, T)` (descending index from `T`) and `topPt a` (`g^[d](u a)` at the top level `T - 1`), mapped to `kappa g' (lvl a) + c' (r - 2) + tail a` (or `kappa g' (lvl a) + tail a` when `r = 1`).
  - Active top band `r = m`: decomposed by `topL` / `topTop` relative to a uniform upper bound `topM`, mapped identically using `kappa g' (lvl a) + c' (m - 2) + tail a` (or `+ tail a` if `m = 1`).
  - Because `prelimit_add_nat_inj` separates the limit base from the finite `tail a` and `act_kappa_add_lower_crit_ne` blocks every spurious cross-point hit by any lower-critical code `h` with `crit h ≤ c_{r-2} < crit g`, the map `φ` strictly preserves `<` and matches every `eval z w` action across all `w ∈ W` simultaneously.
- **Corollaries [Lean]**: `fin_invariant_band_separated_distinct_crit` (pairwise distinct critical points in `W`) and `fin_invariant_band_separated_single_active` (one active mover with arbitrary lower- and higher-critical passive codes).

## Deliverables [source]

- `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverBandSeparated.lean` (`LogicUnity.CrossRepo.GeminiRecoverBandSeparated`, 1,572 lines)
- `/srv/vault/_Inbox/gemini/logic-unity/2026-12-25-0656-gemini-recover-band-separated.md` (this memo)
- `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0656-gemini-recover-band-separated.md` (`Status: DONE`)
