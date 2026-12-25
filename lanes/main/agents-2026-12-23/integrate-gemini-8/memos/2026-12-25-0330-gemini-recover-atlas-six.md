# RECOVER Stage-6 Atlas Uniqueness (`n = 6`, Card 21)

- **Date**: 2026-12-25
- **Target**: `ROADMAP.md` Row 12 (`RECOVER`, `Atlas z n = Atlas z' n`) and Row 24 (`Two-point RECOVER`, `EqBandAtlas z n = EqBandAtlas z' n`) at stage `n = 6`.
- **Lean module**: `LogicUnity.CrossRepo.GeminiRecoverAtlasSix` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAtlasSix.lean`)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0330-gemini-recover-atlas-six.md`

## Summary of Results

Every claim below is **Lean-checked** against the repository as-is (`/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAtlasSix.lean`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

1. **Canonical stage-6 atlas (`canonicalAtlas6_card`, `atlas_eq_canonical6`) [Lean-checked]**:
   For every limit rank `o` (`ho : IsSuccPrelimit o`) and every strong mover `z : Self ho`, the stage-6 signature atlas `Atlas z 6` equals a fixed, mover- and rank-independent 21-element set `canonicalAtlas6 : Finset (Signature 6)`. Its cardinality `canonicalAtlas6.card = 21` is proved purely by kernel `decide` (via `List.Nodup.of_map sigKey6 (by decide)` on a 30-bit distinguishing key, avoiding `native_decide` and `maxRecDepth`).

2. **Cross-rank, unrelated-mover invariance through stage 6 (`atlas_six_eq`, `atlas_eq_through_six`) [Lean-checked]**:
   For any two limit ranks `o, o'` and any two strong movers `z : Self ho`, `z' : Self ho'` (no relation assumed between `z` and `z'` or between `o` and `o'`):
   - `Atlas z 6 = Atlas z' 6`
   - `Atlas z n = Atlas z' n` for all `n ≤ 6`.

3. **Full `RECOVER` and first-failure advancement to `n ≥ 7` (`recover_iff_from_seven`, `failure_iff_first_missing_from_six`) [Lean-checked]**:
   - Full finite-pattern observation transfer (`Observes (universeComp ho) z W P → Observes (universeComp ho') z' W P` for all finite `I`, finite `W`, and `P : Pattern I`) is equivalent to `∀ n, 7 ≤ n → Atlas z n ⊆ Atlas z' n` (advancing `recover_iff_from_six`).
   - Any failure of `GraphAgeTransfer (actualCore z).act (actualCore z').act` must first appear at stage `k + 1 ≥ 7` (`6 ≤ k`).

4. **Two-point `RECOVER` Row 24 corollaries (`eqBandAtlas_six_eq`, `eqBandAtlas_eq_through_six`, `two_invariant_below_gamma_six`, `two_recover_iff_from_seven`) [Lean-checked]**:
   - `EqBandAtlas z 6 = EqBandAtlas z' 6` and `EqBandAtlas z n = EqBandAtlas z' n` for all `n ≤ 6`.
   - Every two-point pattern witnessed below `γ z 6` with all codes of critical index `≤ 6` transfers unconditionally from `z` to `z'`.
   - Full two-point pattern transfer is equivalent to `∀ n, 7 ≤ n → EqBandAtlas z n ⊆ EqBandAtlas z' n` (advancing `GeminiRecoverTwoPoints.two_recover_iff_from_six`).

5. **Reusable stage-independent infrastructure (`act_sup_of_strict_sup`, `act_mu_eq_mu_app`, `checkA7All_ok`) [Lean-checked]**:
   - `act_sup_of_strict_sup`: elementary embeddings preserve strict suprema of bounded sets of ordinals (`< o`).
   - `act_mu_eq_mu_app`: `(Alg).act g (mu h) = mu ((Alg).app g h)` — exact functoriality of the first `μ`-point under left self-application, yielding the new stage-6 thresholds `μ₃ = 3(γ 2) = 12(μ)` and `μ₄ = 3(μ) = 4(γ 2)` cleanly.
   - `checkA7All_ok`: pure kernel verification of the 128-element Laver table `A_7` (`N = 128`) and its agreement with `num (Alg) z a` below `γ 6`, giving the uniform divisibility lower-bound criterion `act_ge_gamma_of_a7_dvd`.

## Stage-5 to Stage-6 Splitting Structure

Of the 16 canonical stage-5 signatures (`R0..R10`, with `R5a..R5e` and `R7a..R7b`):
- **12 regions lift rigidly (1-to-1)** to stage 6: `R0, R1, R2, R3, R4, R5a, R5b, R5c, R5d, R5e, R6, R9` (`R9` lifting to `rk6_R10`).
- **4 regions split** at stage 6, adding 5 new signatures (`16 + 5 = 21`):
  - `R7a` splits into `R7a` / `R7b` depending on `x ∈ ran(3)` (equivalently `12(x) = 3(x)` vs `12(x) < 3(x)` below `μ₃`).
  - `R7b` splits into `R7c` / `R7d` by the same `ran(3)` dichotomy.
  - `R8` (`[μ₄, γ 4)`) splits into three: `R8a` (`x < μ₃`, `x ∈ ran(3)`), `R8b` (`x < μ₃`, `x ∉ ran(3)`), and `R9` (`μ₃ ≤ x < γ 4`).
  - `R10` (`[γ 5, o)`) splits into `R11` (`[γ 5, γ 6)`) and `R12` (`[γ 6, o)`).
- All 9 split-region witnesses (`R7a..R7d, R8a..R8b, R9, R11, R12`) are realized unconditionally by explicit ordinal constructions (`γ 3`, `4(γ 2 + γ 0)`, `3(γ 1 + γ 0)`, `γ 3 + γ 2 + γ 0`, `μ₄`, `μ₄ + γ 0`, `μ₃`, `γ 5`, `γ 6`), using ordinal addition preservation (`act_add`) and additive indecomposability below critical points (`add_lt_crit`).

## Honest Scope & What Remains Open

- **What is proved**: Unconditional invariance of `Atlas z n` and `EqBandAtlas z n` for `n ≤ 6` across all strong movers `z, z'` and all limit ranks `o, o'`.
- **What remains open**: Stage `n ≥ 7` (`Atlas z n = Atlas z' n` for `n ≥ 7`) and uniform all-`n` `RECOVER` remain **open**. In particular, this result is a finite-stage advance (`n = 5 → 6`) and does not yet establish a uniform inductive step for arbitrary `n`.
- **No numerical values below `ε₀` or Wilken printed values** were used in this result (`R1Calculator` / Wilken corroboration not applicable).

## Verbatim `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAtlasSix.lean
```

Exit code: `0` (zero errors, zero warnings).

```text
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.canonicalAtlas6_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.act_sup_of_strict_sup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.act_mu_eq_mu_app' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.atlas_eq_canonical6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.atlas_six_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.atlas_eq_through_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.recover_iff_from_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.failure_iff_first_missing_from_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.eqBandAtlas_six_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.eqBandAtlas_eq_through_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.two_invariant_below_gamma_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAtlasSix.two_recover_iff_from_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
