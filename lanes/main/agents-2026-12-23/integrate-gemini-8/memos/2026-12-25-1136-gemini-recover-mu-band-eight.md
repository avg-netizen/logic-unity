# Memo: Row 12 (`RECOVER`) — Unconditional Stage-8 `[mu z, γ 2)` (`R4`) Atlas Rigidity and General Mersenne-Shift Orbit Embedding

## Exact Lean Statements of the Main Theorems

Module: `LogicUnity.CrossRepo.GeminiRecoverMuBandEight` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverMuBandEight.lean`), compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`, no import of `RoadFiniteProofOrder`) [Lean].

```lean
-- Section AbstractProps:
-- variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

theorem act_num_mersenne_shift_eq {n k r : ℕ}
    (hk : 1 ≤ k) (hr0 : 0 < r) (huN : 2 ^ k - 1 ≤ 2 ^ n) (hrN : r ≤ 2 ^ n)
    (hsN : r * 2 ^ k ≤ 2 ^ n)
    (h1 : value (2 ^ n) (2 ^ k - 1) r = r * 2 ^ k)
    (h2 : value (2 ^ n) (r * 2 ^ k) (2 ^ k - 1) = r * 2 ^ k + (2 ^ k - 1))
    {x : α} (hx : x < E.crit (num E j (r * 2 ^ k)))
    (hlt : E.act (num E j (2 ^ k - 1)) (E.act (num E j r) x) < gamma E j n) :
    E.act (num E j (r * 2 ^ k + (2 ^ k - 1))) x =
      E.act (num E j (2 ^ k - 1)) (E.act (num E j r) x)

theorem sig8_R4 {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {x : Set.Iio o}
    (hlo : mu z ≤ x) (hhi : x < gamma (universeAlgebra ho) z 2) :
    sig z 8 x = sigOfRank 8 rk8_R4

theorem r4BandAtlas_eight_eq_singleton {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) :
    R4BandAtlas z 8 = {sigOfRank 8 rk8_R4}

theorem r4BandAtlas_eight_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R4BandAtlas z 8 = R4BandAtlas z' 8

theorem separating_not_mem_r4_eight {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hsep : sig z 8 x ∉ Atlas z' 8) :
    ¬ (mu z ≤ x ∧ x < gamma (universeAlgebra ho) z 2)
```

## Scope Verdict

This settles the narrow claimed question—unconditional stage-8 (`n = 8`) orbit-atlas rigidity on `[mu z, γ_z(2))` and the general all-`n` Mersenne-shift orbit embedding law—which is **part of** Row 12 (`RECOVER`) and does not settle full stage-8 atlas rigidity or general `n` [Lean].

## What Is Still Open & `#print axioms` Output

- **Still open in Row 12 (`RECOVER`)**:
  - Stage `n = 8` on the middle region `[γ_z(2), γ_z(4))` (`[0, mu z)` is already proved in `GeminiRecoverLowerBand`, `[mu z, γ_z(2))` is proved here, and `[γ_z(4), o)` is already proved in `GeminiRecoverBarrierBand`) [source][Lean].
  - Stage `n = 7` on `[γ_z(2), σ_z)` and `[γ_z(3), γ_z(4))` (under separate active claims) [source].
  - Higher stages `n ≥ 9` on `[mu z, γ_z(4))` and a uniform all-`n` proof of `Atlas z n = Atlas z' n` (or a counterexample separating two movers) [source][conj].

- **Verbatim `#print axioms` output** [Lean]:
```text
'LogicUnity.CrossRepo.GeminiRecoverMuBandEight.act_num_mersenne_shift_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandEight.dead_mu_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandEight.sig8_R4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandEight.r4BandAtlas_eight_eq_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandEight.r4BandAtlas_eight_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandEight.separating_not_mem_r4_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Key Laws & Proof Summary

1. **General all-`n` laws (zero `Leveled` assumptions)** [Lean]:
   - **Mersenne-shift orbit embedding (`act_num_mersenne_shift_eq`)**: whenever `value (2^n) (2^k - 1) r = r * 2^k` and `value (2^n) (r * 2^k) (2^k - 1) = r * 2^k + (2^k - 1)` in `A_n`, any `x < crit (num (r * 2^k))` with `(2^k - 1)(r(x)) < γ n` satisfies `(r * 2^k + 2^k - 1)(x) = (2^k - 1)(r(x))`. At `k = 4` (`15 = 2^4 - 1`), this embeds the lower `R4` chain `x < 3(x) < 2(x) < 1(x) < γ 4` strictly into `15(x) < 63(x) < 47(x) < 31(x) < μ(15) = 14(μ) ≤ 14(x) < 14(γ 2) = γ 8` [Lean].
   - **Universal `mu`-shift law (`act_num_mu_eq_mu_succ`)**: `a(μ(z)) = μ(a + 1)` for every `a > 0`, obtained from `act_sup_of_strict_sup` and `act_mu_eq_mu_app` [Lean].
   - **Quarter-row and upper-half table laws (`value_quarter_row`, `value_half_row`, `value_upper_half`, `act_num_two_pow_add_ge`, `act_num_two_pow_add_eq`)**: lift deadness and live-value congruences across `+ 2^k` shifts in `A_n` [Lean].
2. **Stage-8 `[mu z, γ 2)` structure (`sig8_R4`, `dead_mu_eight`)** [Lean]:
   - Certified finite tables for `A_8` (`a8_ok`) and the lower half of `A_9` (`a9_ok`, yielding `value 512 14 4 = 256`, hence `14(γ 2) = γ 8`), verified inside Lean's kernel via `decide` (no `native_decide`) [Lean].
   - Base deadness at `m = 11` (`dead_mu_11`): the right-multiplication orbit `num (num 2) (1..8)` realizes `[2, 12, 14, 240, 242, 252, 254, 256]` in `A_8`, so `γ 8 ≤ gamma (num 2) 3 < (num (num 2) 2)(μ(num 2)) < μ(num 12) = 11(μ z)` [Lean].
   - The remaining 135 dead numerals (`dead_mu_eight`) follow from `m = 11`, `A_8` composition, and quarter-row lifting; the 120 live numerals form 9 strictly ordered levels (`4 ∣ m` [64], `m % 16 = 3,2,1` [16 each], `m % 64 = 15` [4], and `63, 47, 31, 14` [1 each]) [Lean][computation].
