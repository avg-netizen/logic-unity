## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CROSS-ROOT: `FreeBase` Tower, `FixedRule`, `SuccRule`, and Limit Fundamental Sequences up to `ζ_(ω^ω)`

- **Date**: 2026-12-24
- **Target**: Sub-item of `BLOCKED-OPUS56.md` Row #1 (`CROSS-ROOT`, `ROADMAP.md` Queue): `RoadCrossRootWqoOpen.lean` (`BasesBelow`, `FixedBelow`, `SuccAll`, and `core_entries`)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0226-gemini-cross-root-freebase-fixed-below.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootFreeBaseZeta.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta`)
- **Build check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootFreeBaseZeta.lean` — **EXIT 0**, zero warnings, zero `sorry`, zero `native_decide`

## Scope and Honest Limitations

This is a **partial resolution** of the open problems `BasesBelow`, `FixedBelow`, and `SuccAll` in `RoadCrossRootWqoOpen.lean`, extending all known bounds from finite indices (`ζ_0, ζ_1, ζ_2`) to the transfinite segment below `ζ_(ω^ω)`:

- Previously proved in `RoadCrossRootWqoOpen.lean` / `RoadCrossRootWqoFzeta.lean`:
  - `FreeBase` at `{ζ_0, ζ_1}` (`bases_known`),
  - `FixedRule` at `{0, 1}` (`fixed_known`),
  - `SuccRule` on `y + 1 < ζ_0` (`succ_low`) and above `coreBound` (`succ_up`),
  - `ζ_2 < coreBound` (`zet_core`) and `ζ_2 ≤ (CNam.fs u n).ord` at `u.ord = coreBound` (`core_entries`).
- Proved here (**Lean-checked**):
  - `FreeBase` at **every** fixed point `z < ζ_(ω^ω)` of `a ↦ ε_a`,
  - `FixedRule` for **every** `i < ω^ω`,
  - `SuccRule` for **every** `y < ζ_(ω^ω)`,
  - Exact fundamental sequences at the limit-indexed fixed points `ζ_(ω^(d+1))` (`d : ℕ`), `ζ_ω`, and `ζ_(ω^ω)`,
  - `ζ_(ω^ω) < coreBound` and `ζ_(ω^ω) ≤ (CNam.fs u n).ord` at `u.ord = coreBound`.
- **What remains open**: `coreBound` is the Bachmann-Howard ordinal (`oneInf stdΩ`), which is vastly larger than `ζ_(ω^ω)`. Full `BasesBelow` (`∀ z < coreBound, ε_z = z → ∃ Z, FreeBase Z z`), full `FixedBelow`, and `SuccAll` remain open above `ζ_(ω^ω)`.

## Key Mechanism

In `RoadCrossRootWqoFzeta.lean`, `nextTwo = closeAt baseTwo (feedTwo (slot baseTwo))` was reached from `stem ++ factorRows` in 9 hops: `[(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0),(11,0),(11,0)]`.

Inspecting the 7-hop prefix `[(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0)]` reveals that its endpoint is already the closed tape
$$
\mathrm{zetaOmegaOmega} \;=\; \mathrm{closeAt}\;(\mathrm{baseOne} \mathbin{++} \mathrm{feedTwo}\;8)\;[\mathrm{nodeRow}\;8\;10] \;=\; \mathrm{baseTwo} \mathbin{++} [\mathrm{nodeRow}\;10\;11].
$$
Because `liftAt 10 k [nodeRow 8 10] = [nodeRow 8 (10 + k)]`, iterating `[nodeRow 8 10]` via `Product.sequence` yields the nested closing segments `stepIter d`:
- `stepIter 0 j = [stub j, back j (j+1), nodeRow j (j+2)]` (a single `closeAt _ (feedTwo _)` step),
- `stepIter (d+1) j = stepIter d j ++ [nodeRow j (j+d+3)]` (so `closeAt U (stepIter d (slot U)) = U ++ stepIter (d+1) (slot U)`).

Each `stepIter d` is a `Segment`, so `zeta_tower` proceeds by induction on `d : ℕ` using `inplace_close`, `Block.close`, `closed_calls`, `FreeBase.of_close`, `FreeBase.close`, and `fs_next`. At `zetaOmegaOmega` itself, the `m`-th call produces `2^(m+1)` copies of `[nodeRow 8 10]`, corresponding to `stepIter (2^(m+1) - 2)` and rank `ζ_(ω^(2^(m+1) - 1))` — exhibiting the exact `-1` drop at `ω^ω` analogous to `fs_eps_ww`.

## Graded Claims

| # | Claim | Lean Theorem | Grade |
|---|---|---|---|
| 1 | `stepIter d` is a `Segment` for every `d : ℕ`, with `closeAt U (stepIter d (slot U)) = U ++ stepIter (d+1) (slot U)`. | `stepIter_segment`, `closeAt_stepIter_eq` | **Lean-checked** |
| 2 | For any `d : ℕ`, if `Block U (zet α)` (`0 < U.length`) and `closeAt U (stepIter d (slot U))` is a chain-cone block, then its rank is `zet (α + ω^(d+1))`, every `zet (α + γ)` (`γ < ω^(d+1)`) has a `FreeBase`, `FixedRule` holds at `α + γ`, and `(zet (α + ω^(d+1)))[n] = zet (α + ω^d · 2^(n+1))`. | `zeta_tower` | **Lean-checked** |
| 3 | `zetaOmegaOmega` is reached from `stem ++ factorRows` in 7 hops, lies in `InCone`, and has exact rank `zet (ω^ω)`. | `zetaOmegaOmega_walk`, `zetaOmegaOmega_reached`, `zetaOmegaOmega_rank` | **Lean-checked** |
| 4 | Every fixed point `z < zet (ω^ω)` of `ε` (equivalently `zet i` for every `i < ω^ω`) has a `FreeBase`. | `free_zeta_below_ww`, `bases_below_zet_ww` | **Lean-checked** |
| 5 | `FixedRule` holds for all `i < ω^ω`: `(zet (i+1))[n] = ε_(stair (zet i) (2^(n+1)))`. | `fixed_rule_below_ww` | **Lean-checked** |
| 6 | `SuccRule` holds for all `y < zet (ω^ω)`: `(ε_(y+1))[n] = tw (2^(n+1)+1) (ε_y · 2)`. | `succ_rule_below_zet_ww` | **Lean-checked** |
| 7 | Exact limit-indexed fixed-point sequences: `(zet (ω^(d+1)))[n] = zet (ω^d · 2^(n+1))`, `(zet ω)[n] = zet (2^(n+1))`, and `(zet (ω^ω))[n] = zet (ω^(2^(n+1)-1))`. | `fs_zet_omega_pow`, `fs_zet_omega`, `fs_zet_ww` | **Lean-checked** |
| 8 | `zet (ω^ω) < coreBound`, and every entry of `coreBound`'s fundamental sequence satisfies `zet (ω^ω) ≤ (CNam.fs u n).ord < coreBound` and `¬ Wide.RankW (CNam.fs u n).ord`. | `zet_ww_lt_coreBound`, `core_entries_ww` | **Lean-checked** |
| 9 | The 6-hop state `hops (stem ++ factorRows) [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0)]` carries additional shifted rows `[8,10,11,12]/1, [8,10,11,12,13]/2, [8,10,11,13,14]/2` whose further reductions appear to iterate closure beyond `ζ_(ω^ω)` (toward fixed points of `ζ`). | *(not formalized)* | **Conjecture** |

## Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.zeta_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.zetaOmegaOmega_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.free_zeta_below_ww' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.bases_below_zet_ww' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.fixed_rule_below_ww' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.succ_rule_below_zet_ww' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.fs_zet_omega_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.fs_zet_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.fs_zet_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.zet_ww_lt_coreBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.core_entries_ww' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
