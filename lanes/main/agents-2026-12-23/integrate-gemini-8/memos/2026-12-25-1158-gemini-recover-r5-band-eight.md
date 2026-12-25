# RECOVER (Row 12): Unconditional Stage-8 `[γ 2, σ)` (`R5a..R5e`) Atlas Rigidity

**Module**: `LogicUnity.CrossRepo.GeminiRecoverR5BandEight`  
**File**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverR5BandEight.lean`  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1158-gemini-recover-r5-band-eight.md`  
**Status**: `DONE` (compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, 0 errors, 0 warnings, zero `sorry`, zero `native_decide`, no `RoadFiniteProofOrder` import)

## 1. Exact Lean Statements of Main Theorems [Lean]

```lean
theorem canonicalR5Atlas8_card : canonicalR5Atlas8.card = 5

theorem r5BandAtlas_eight_eq_canonical {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) :
    R5BandAtlas z 8 = (canonicalR5Atlas8 : Set (Signature 8))

theorem r5BandAtlas_eight_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R5BandAtlas z 8 = R5BandAtlas z' 8

theorem not_separating_in_R5_stage_eight {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 8 x ∉ Atlas z' 8) :
    ¬ (gamma (universeAlgebra ho) z 2 ≤ x ∧ x < sigma z)
```

where `R5BandAtlas z n := {s | ∃ x : Set.Iio o, gamma (universeAlgebra ho) z 2 ≤ x ∧ x < sigma z ∧ sig z n x = s}`, `canonicalR5Atlas8 := {sigOfRank 8 rk8_R5a, sigOfRank 8 rk8_R5b, sigOfRank 8 rk8_R5c, sigOfRank 8 rk8_R5d, sigOfRank 8 rk8_R5e}`, and all hypotheses are explicit in the signatures above (arbitrary limit ordinals `o : Ordinal.{u}`, `o' : Ordinal.{v}` across independent universes `u, v`, and arbitrary unrelated strong movers `z : Self ho`, `z' : Self ho'`).

## 2. Scope Verdict

This settles **part of** Row 12 (`RECOVER`, `ROW-12-RECOVER.md`): it completely settles the `[γ 2, sigma z)` (`R5a..R5e`) band at stage `n = 8` unconditionally across arbitrary limit ranks and unrelated strong movers, excluding `[γ 2, sigma z)` from containing any stage-8 separating point, while leaving the remaining stage-8 bands and the all-stage question (`∀ n, Atlas z n = Atlas z' n`) open [Lean].

## 3. What Is Still Open

- **Stage-8 full atlas**: Closing `Atlas z 8 = Atlas z' 8` across all bands requires combining this `[γ 2, sigma z)` (`R5a..R5e`) band with the remaining bands at stage 8 (`[0, γ 1)`, `[γ 1, mu z)`, `[mu z, γ 2)`, `[sigma z, γ 3)`, and `[γ 3, γ 8)`) [hand].
- **All-stage `RECOVER` (`∀ n`)**: Extending unconditional band rigidity (or finding a genuine separating point) across all finite stages `n`—in particular deciding whether `ScalingEmbed` / period-4 tower lifting or a new rank-dependent phenomenon occurs at higher stages—remains open (`ROW-12-RECOVER.md`) [source].

## 4. Verbatim `#print axioms` Output [Lean]

```text
'LogicUnity.CrossRepo.GeminiRecoverR5BandEight.canonicalR5Atlas8_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR5BandEight.r5BandAtlas_eight_eq_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR5BandEight.r5BandAtlas_eight_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR5BandEight.not_separating_in_R5_stage_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## 5. Proof Structure & Independent Verification

1. **Pure-kernel Laver tables `A_8` and `A_9` (`a ≥ 64`)** [Lean]: Binary-tree compressed tables `a8Tbl` (`1 ≤ a ≤ 255`, 2,681 period entries) and `a9HiTbl` (`64 ≤ a ≤ 511`, 5,547 period entries) are verified against `RealizeAbstractTables.value` via `checkTable_spec` and pure kernel `decide`. Only one `A_9` identity (`64 *_9 128 = 256`, giving `act_num_64_gamma_seven : 64(γ 7) = γ 8`) is needed beyond `A_8` [Lean].
2. **Exact 111 live / 145 dead partition at `γ 2`** [Lean][computation]: Every numeral `m ∈ {1..256}` outside the 111-element live set satisfies `a8 m 4 = 256` (`a8_dead4_of_not_live`), forcing `m(x) ≥ m(γ 2) ≥ γ 8`. The 111 live numerals split into:
   - `m % 8 = 0` (32 numerals) → `x < γ 3`;
   - `m % 16 = 4` (16 numerals) → `4(x) ∈ [γ 3, γ 4)`;
   - `16q + b` for `0 ≤ q ≤ 14`, `b ∈ {12, 3, 2, 1}` (60 numerals) via `act_mul16_add_eq` (`16q *_8 r = 16q + r`) into four strictly separated tiers (`act_mul16_tiers_of_lt_gamma_five`): Tier 1 (`q % 2 = 0`) → `b(x) ∈ [γ 4, γ 5)`, Tier 2 (`q % 4 = 1`) → `16(b(x)) ∈ [γ 5, γ 6)`, Tier 3 (`q % 8 = 3`) → `48(b(x)) ∈ [γ 6, γ 7)`, Tier 4 (`q = 7`, `112`) → `64(48(b(x))) ∈ [γ 7, γ 8)`;
   - `m ∈ {15, 79, 143}` (3 numerals): `143(x) = 15(x) < γ 7` and `79(x) = 64(15(x)) < γ 8`.
3. **Adjoint split (`R5a` vs `R5b..R5e`) & stage-5 bridge** [Lean]: Using `act_app_lt_act_iff` on `15 *_8 3 = 48` with `adj (num 3) x`, `R5a` (`x ∈ range(z^2)`) satisfies `48(12(x)) = 15(x)` and `112(12(x)) = 79(x)` (6 strict rank classes `0..5`), while `R5b..R5e` (`x ∉ range(z^2)`) satisfy `48(b(x)) < 15(x)` and `112(b(x)) < 79(x)` (16, 16, 20, 20 strict rank classes respectively). Exhaustion and witness existence lift directly from `GeminiRecoverUnrelatedMovers2.atlas_eq_canonical5` [Lean].
4. **Second-way check** [computation]: Independent Python evaluation of `liftR5_8_nat` over `1..256` and direct construction of `A_8` and `A_9` confirmed 111 live / 145 dead numerals and contiguous strict rank ranges `0..5`, `0..15`, `0..15`, `0..19`, `0..19` for `R5a..R5e`.
