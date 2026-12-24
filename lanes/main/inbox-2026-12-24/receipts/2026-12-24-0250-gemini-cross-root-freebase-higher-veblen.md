## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CROSS-ROOT: `FreeBase`, `FixedRule`, `SuccRule`, and `core_entries` up to `φ(ω, 0)`

- **Date:** 2026-12-24
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0250-gemini-cross-root-freebase-higher-veblen.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootFreeBaseVeblen.lean` (`LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen`)
- **Target:** Sub-item of `BLOCKED-OPUS56.md` Row #1 (`CROSS-ROOT`, Queue in `ROADMAP.md`), advancing `RoadCrossRootWqoOpen.lean` (`BasesBelow`, `FixedBelow`, `SuccAll`, `core_entries`) beyond `ζ_(ω^ω)` (from `2026-12-24-0226-gemini-cross-root-freebase-fixed-below.md`) to every finite Veblen level `φ(k + 1, ·)` and `φ(ω, 0)`.

## Summary of Results

Using the 4-row tape witness
```lean
phiOmegaTape = [nodeRow 3 4, stub 5, back 5 6, nodeRow 6 7]
             = closeAt [nodeRow 3 4, stub 5] [back 5 6]
```
reached in 2 hops (`[(7, 0), (7, 0)]`) from both `stem ++ factorRows` and its 0-th child `rawStep (stem ++ factorRows) 0`, we construct a uniform level-`k` Veblen lifting and Cantor-normal-form descent machinery (`fVeb k`, `feed k`, `segK k`, `stairK k`) for all `k : ℕ`, with `phiOmega := ⨆ k : ℕ, fVeb k 0` (`= φ(ω, 0)`).

### Graded Claims Table

| Claim | Theorem in `GeminiCrossRootFreeBaseVeblen.lean` | Grade |
|---|---|---|
| Every `ε`-fixed point `z < φ(ω, 0)` admits a `FreeBase Z z` with `InCone (stem ++ closeAt Z (feedTwo (slot Z)))` | `bases_below_phi_omega` | **Lean-checked** |
| `FixedRule` holds for all `i` with `ζ_(i + 1) < φ(ω, 0)`: `ζ_(i + 1)[n] = ε_(stair (ζ_i) (2^(n+1)))` | `fixed_rule_below_phi_omega` | **Lean-checked** |
| `SuccRule` holds for all `y < φ(ω, 0)`: `ε_(y + 1)[n] = tw (2^(n+1) + 1) (ε_y · 2)` | `succ_rule_below_phi_omega` | **Lean-checked** |
| Exact fundamental sequence at every finite Veblen zero `φ(k + 2, 0) = fVeb (k + 1) 0`: `φ(k + 2, 0)[n] = fVeb k (stairK k 0 (2^(n+1) - 1))` | `fs_fVeb_zero` | **Lean-checked** |
| Exact fundamental sequence at `φ(ω, 0)`: `φ(ω, 0)[n] = fVeb (2^(n+1) - 1) 0` | `fs_phi_omega` | **Lean-checked** |
| `φ(ω, 0) < coreBound` | `phi_omega_lt_coreBound` | **Lean-checked** |
| Every entry of `coreBound`'s fundamental sequence satisfies `φ(ω, 0) ≤ C[n] < C` and `¬ Wide.RankW C[n]` (tightening `RoadCrossRootWqoOpen.core_entries` from `ζ_2` to `φ(ω, 0)`) | `core_entries_phi_omega` | **Lean-checked** |

## Mechanism Overview

1. **Finite Veblen hierarchy & `feed k`:** Define `fVeb 0 = εF`, `fVeb (k + 1) = deriv (fVeb k)`, `feed 0 j = [stub j]`, and `feed (k + 1) j = feed k j ++ [back j (j + k + 1)]`. Each `feed k` is a `Segment` of length `k + 1`, and `segK k V = placed (feed k) V` satisfies `U ++ segK k [nodeRow 3 4] (slot U) = closeAt U (feed k (slot U))`.
2. **Simultaneous induction (`level_bundle`):** By induction on `k : ℕ`, we prove `feed_rank k` (rank `step1 k a`), `close_rank_step k` (rank `fVeb k (a + 1)` via `stairK`), `lift_rankK k` (rank `phiK k a b` via `accessibleK`), and `lift_actK k` (`Acts (segK k V) (fVeb k) q`).
3. **CNF descent & `InCone` transfer (`last_segK`, `segK_close_at`, `veb_bases`):** Generalizing `DotCrossRootGapEmit.digit` and `RoadCrossRootWqoFseg.last_seg` to level `k`, `segK_close_at` extracts `U'` of rank `fVeb k (a + y)` with `InCone (stem ++ closeAt U' (feed k (slot U')))` from `InCone (stem ++ (U ++ segK k B (slot U)))` whenever `y + 1 ≤ b`. By induction on `k`, `veb_bases` descends from `closeAt U (feed (k + 1) (slot U))` through `inplace_back` (`inplace_feed_succ`) and `segK_close_at` down to `k = 0` (`feedTwo`), producing a `FreeBase Z z` and `InCone (stem ++ closeAt Z (feedTwo (slot Z)))` for every `ε`-fixed point `z` in the interval.
4. **2-hop witness `phiOmegaTape`:** `Product.sequence [nodeRow 3 4, stub 5] [back 5 6] (k + 1) = atomRows ++ feed (k + 1) 5 = zeroBase k`, which has rank `fVeb k 0` (`zeroBase_rank`), while `closeAt atomRows (feed (k + 1) 5)` has rank `fVeb (k + 1) 0` (`close_atom_rank`) and lies in `InCone` (`close_atom_cone`) via `inplace_back` from `zeroBase (k + 1)`. Thus `Block phiOmegaTape phiOmega` (`phiOmegaTape_rank`), and `hops Q [(7, 0), (7, 0)] = some (stem ++ phiOmegaTape)` from `Q = rawStep (stem ++ factorRows) 0` yields both `core_entries_phi_omega` and `phi_omega_lt_coreBound`.

## Honest Scope and Remaining Open Gap

This is a **strictly partial** resolution of `RoadCrossRootWqoOpen.BasesBelow`, `FixedBelow`, and `SuccAll`:
- `phiOmega < coreBound` (`phi_omega_lt_coreBound`, **Lean-checked**), where `coreBound = oneInf stdΩ` is the Bachmann–Howard–level fixed point.
- Consequently, `BasesBelow`, `FixedBelow`, and `SuccAll` remain **open** for `ε`-fixed points and indices in `[φ(ω, 0), coreBound)` (such as `φ(ω, 0)` itself, `φ(ω + 1, 0)`, `Γ_0`, and beyond), as well as for `SuccAll` on intervals above `coreBound` not already covered by `succ_up`.
- Reaching `φ(ω, 0)` as a `FreeBase` (and climbing past `φ(ω, 0)` toward `Γ_0` and `coreBound`) requires a higher-order witness tape beyond the 2-hop `phiOmegaTape` (for instance, iterating the `back 5 (5 + k)` generator at a transfinite level or analyzing deeper hops of `stem ++ factorRows`).

## Verification & `#print axioms`

Compiled cleanly with zero errors and zero warnings via:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootFreeBaseVeblen.lean
```
No repository files were modified. Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.bases_below_phi_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.fixed_rule_below_phi_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.succ_rule_below_phi_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.fs_fVeb_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.fs_phi_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.core_entries_phi_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.phi_omega_lt_coreBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
