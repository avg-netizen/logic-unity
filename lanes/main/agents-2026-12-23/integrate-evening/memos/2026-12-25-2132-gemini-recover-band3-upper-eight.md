# Stage-8 `[μ₄, γ 4)` Threshold Laws and Unconditional `[μ₃, γ 4)` Atlas Rigidity (Row 12 / RECOVER)

**Module**: `LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight`
**File**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverBandThreeUpperEight.lean`
**Status**: DONE (compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, zero `sorry`, zero `native_decide`)

## 1. Exact Lean Statements of Main Theorems (All Hypotheses)

```lean
-- Context: universe u, {o o' : Ordinal.{u}}, {ho : IsSuccPrelimit o}, {ho' : IsSuccPrelimit o'},
-- Alg := universeAlgebra ho, γ := gamma (universeAlgebra ho),
-- mu4 z := mu (num Alg z 4) = 3(mu z), mu3 z := mu (num Alg z 3) = 2(mu z), mu2 z := mu (num Alg z 2) = 1(mu z).

theorem upperMu3Band8Atlas_eq_canonical
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    UpperMu3Band8Atlas z = (canonicalUpperMu3Band8Atlas : Set (Signature 8))

theorem upperMu3Band8Atlas_eq
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{u}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    UpperMu3Band8Atlas z = UpperMu3Band8Atlas z'

theorem separating_not_in_mu3_gamma4_stage_eight
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{u}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho')
    {x : Set.Iio o} (hlo : mu3 z ≤ x) (hhi : x < γ z 4) :
    sig z 8 x ∈ Atlas z' 8

theorem canonicalUpperMu3Band8Atlas_card :
    canonicalUpperMu3Band8Atlas.card = 3

-- Complete Stage-8 Threshold Classification on [μ₄, γ 4) (all 256 numerals):
theorem dead_mu4_eight
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
    {m : ℕ} (hm0 : 0 < m) (hm256 : m ≤ 256) (hnlive : isMu4Live8 m = false) :
    γ z 8 ≤ (Alg).act (num (Alg) z m) (mu4 z)

theorem act_num_two_lt_gamma_eight_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 2) x < γ z 8 ↔ x < mu2 z

theorem act_num_twelve_lt_gamma_eight_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 12) x < γ z 8 ↔ x < mu2 z

theorem act_num_three_lt_gamma_eight_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 3) x < γ z 8 ↔ x < mu3 z

theorem act_num_derived_mu3_lt_gamma_eight_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) {m : ℕ}
    (hm : m = 19 ∨ m = 35 ∨ m = 51 ∨ m = 67 ∨ m = 131 ∨ m = 195 ∨
          m = 28 ∨ m = 44 ∨ m = 60 ∨ m = 76 ∨ m = 140 ∨ m = 204)
    {x : Set.Iio o} (hhi : x < γ z 4) :
    (Alg).act (num (Alg) z m) x < γ z 8 ↔ x < mu3 z

theorem act_num_fifteen_mem_gamma_seven_eight
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
    {x : Set.Iio o} (hlo : mu4 z ≤ x) (hhi : x < γ z 4) :
    γ z 7 < (Alg).act (num (Alg) z 15) x ∧ (Alg).act (num (Alg) z 15) x < γ z 8
```

## 2. Scope Verdict

This settles the claimed narrow question completely—giving the exact stage-8 live/dead thresholds of all 256 numerals on `[μ₄, γ 4)` and proving unconditional mover- and rank-independence of `Atlas z 8` restricted to `[μ₃, γ 4)`—and advances, but does **not** settle, full stage-8 `RECOVER` or Row 12 (`Atlas z n = Atlas z' n` for all `n`). [Lean]

## 3. Summary of Proved Laws

1. **Landmark chain and exact evaluations** [Lean]: `γ 3 < μ₄ < μ₃ < μ₂ < γ 4` (`gamma_three_lt_mu4`, `mu4_lt_mu3`, `mu3_lt_mu2`, `mu2_lt_gamma_four`), with `1(μ) = μ₂` (`act_num_one_mu`), `12(μ₃) = 2(μ₃) = 14(μ) ∈ (γ 7, γ 8)` (`act_num_twelve_mu3`, `act_num_two_mu3`, `gamma_seven_lt_act_num_fourteen_mu`, `act_num_fourteen_lt_gamma_eight`), and `γ 8 ≤ 3(μ₃), 2(μ₂), 12(μ₂)`.
2. **All-256 stage-8 threshold partition on `[μ₄, γ 4)`** [Lean]:
   - `16 ∣ m` (16 numerals): fixed (`m(x) = x < γ 4 < γ 8`).
   - `m = 15` (1 numeral): `γ 7 < 15(x) < 12(μ₃) < γ 8` throughout `[μ₄, γ 4)`.
   - `m ∈ {2, 12}` (2 numerals): live iff `x < μ₂`.
   - `m ∈ {3, 19, 28, 35, 44, 51, 60, 67, 76, 131, 140, 195, 204}` (13 numerals): live iff `x < μ₃`, with `3(x), 12(x) < γ 6` for `x < μ₃` and derived shifts `s * r` (`s ∈ {16, 32, 48, 64, 128, 192}`, `r ∈ {3, 12}`) bounded by `31(u), 47(u), 63(u) < γ 8` (extracted from `GeminiRecoverMuBandEight.sig8_R4`) or fixed by `crit (num s) ≥ γ 6`.
   - Remaining 224 numerals (`dead_mu4_eight`): dead at `μ₄` (`γ 8 ≤ m(μ₄)`), certified by kernel `decide` (`all_mu4_dead8_cert_1..4`) splitting into 184 dead at `γ 3` (`a8 m 8 = 256`), 35 with `4 ∣ m` reduced via `m(μ₄) = (m * 3)(μ) ≥ γ 8` (`GeminiRecoverMuBandEight.dead_mu_eight`), and 6 numerals `{66, 130, 83, 99, 147, 163}` reduced via `γ 7 ≤ r(μ₄)` (`GeminiRecoverBandThreeSeven`) composed with `64`/`128`.
3. **Unconditional `[μ₃, γ 4)` stage-8 atlas rigidity** [Lean]: `UpperMu3Band8Atlas z` has exact cardinality 3, realized unconditionally by:
   - `R9a` on `[μ₃, μ₂) ∩ range(num 2)` (witness `μ₃ = 2(μ)`): 3 live levels `x < 15(x) < 12(x) = 2(x) < γ 8`.
   - `R9b` on `[μ₃, μ₂) \ range(num 2)` (witness `μ₃ + γ 1`): 4 live levels `x < 15(x) < 12(x) < 2(x) < γ 8`.
   - `R10` on `[μ₂, γ 4)` (witness `μ₂`): 2 live levels `x < 15(x) < γ 8`.

## 4. What Is Still Open

- **Stage 8 on `[γ 3, μ₃)`** [hand]:
  - `[μ₄, μ₃)`: all 13 `μ₃`-threshold numerals are live alongside `{16 ∣ m, 2, 12, 15}`. Hand analysis indicates the live blocks `{60, 51, 15} < {44, 2, 35} < {28, 19}` are ordered, but internal comparisons on `[μ₄, μ₃) \ range(num 3)` (e.g., `44(x)` vs `2(x)` and `51(x)` vs `15(x)`) depend on the gap `δ` in `x = 3(u) + δ` (`δ = γ 0` vs `γ 1` vs `γ 2`) [hand].
  - `[γ 3, μ₄)`: lower third-band stage-8 subband structure (above `γ 3` and below `μ₄ = 3(μ)`).
  - `[σ, γ 3)`: separately claimed (`2026-12-25-2125-gemini-recover-r6-band-eight-complete.md`) [source].
- **Higher stages `n ≥ 9` and full Row 12 (`RECOVER`)** [source]: stage-9 `[μ, γ 2)` and general-`n` induction remain open.

## 5. Verbatim `#print axioms` Output

```
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_one_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.mu3_lt_mu2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.mu2_lt_gamma_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_twelve_mu3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_two_mu3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_three_lt_gamma_eight_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_twelve_lt_gamma_eight_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_two_lt_gamma_eight_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_fifteen_mem_gamma_seven_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_derived_mu3_lt_gamma_eight_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.dead_mu4_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.canonicalUpperMu3Band8Atlas_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.upperMu3Band8Atlas_eq_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.upperMu3Band8Atlas_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.separating_not_in_mu3_gamma4_stage_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
