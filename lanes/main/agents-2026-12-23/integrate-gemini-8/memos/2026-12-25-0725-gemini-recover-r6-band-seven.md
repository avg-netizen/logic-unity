# Row 12 (`RECOVER`): Unconditional Stage-7 `[σ, γ 3)` (`R6`) Atlas Rigidity

**Module**: `LogicUnity.CrossRepo.GeminiRecoverR6BandSeven` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverR6BandSeven.lean`)  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0725-gemini-recover-r6-band-seven.md` (`Status: DONE`)

## Main Lean Statements (with all hypotheses)

With `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, and `Alg := universeAlgebra ho`: [Lean]

```lean
def rk7_R6 : Letters 7 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 8 = 0 then some 0
  else if m % 16 = 4 then some 1
  else if m = 12 || m = 44 || m = 76 || m = 108 then some 2
  else if m = 3 || m = 35 || m = 67 || m = 99 then some 3
  else if m = 28 || m = 92 then some 4
  else if m = 19 || m = 83 then some 5
  else if m = 2 || m = 66 then some 6
  else if m = 60 then some 7
  else if m = 51 then some 8
  else if m = 15 then some 9
  else none

def R6BandAtlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) (n : ℕ) :
    Set (Signature n) :=
  {s | ∃ x : Set.Iio o, sigma z ≤ x ∧ x < gamma (universeAlgebra ho) z 3 ∧ sig z n x = s}

theorem sig_seven_eq_rk7_R6 (z : Self ho) {x : Set.Iio o}
    (hlo : sigma z ≤ x) (hhi : x < gamma (Alg) z 3) :
    sig z 7 x = sigOfRank 7 rk7_R6

theorem r6BandAtlas_seven_eq_singleton (z : Self ho) :
    R6BandAtlas z 7 = {sigOfRank 7 rk7_R6}

theorem r6BandAtlas_seven_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R6BandAtlas z 7 = R6BandAtlas z' 7

theorem not_separating_in_R6_stage_seven {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 7 x ∉ Atlas z' 7) :
    ¬ (sigma z ≤ x ∧ x < gamma (universeAlgebra ho) z 3)
```

## Scope Verdict

This settles **part of** Row 12 (`RECOVER`)—specifically, it unconditionally proves mover- and rank-independent singleton collapse on the `[sigma z, γ 3)` (`R6`) band at stage `n = 7` (excluding `[sigma z, γ 3)` from containing any stage-7 separating point), while leaving other stage-7 bands and all stages `n ≥ 8` open. [Lean]

## What Is Still Open

- **Stage `n = 7` remaining bands**: `[γ 2, sigma z)` (`R5a..R5e`) is open and unclaimed; `[μ, γ 2)` and `[γ 3, γ 4)` are claimed in separate sessions (`[0, μ)` and `[γ 4, o)` were already settled in `GeminiRecoverLowerBand.lean` and `GeminiRecoverThirdBand.lean`). [source]
- **Full Row 12 (`RECOVER`)**: Proving `∀ n, Atlas z n = Atlas z' n` for arbitrary unrelated strong movers `z : Self ho`, `z' : Self ho'`, or constructing a separating witness at some stage `n ≥ 7`, remains open. [source]

## Verbatim `#print axioms` Output

Checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverR6BandSeven.lean` (exit code `0`, zero warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder` import): [Lean]

```text
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.act_sup_of_strict_sup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.act_mu_eq_mu_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.act_num_fifteen_gamma_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.gamma_shifted_sixteen_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.act_num_three_mu4_eq_mu16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.mu16_lt_act_num_two_sigma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.gamma_seven_lt_act_z_sigma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.act_z_lt_gamma_seven_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.act_num_sixteen_lt_act_num_fifteen_sigma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.sig_seven_eq_rk7_R6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.r6BandAtlas_seven_eq_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.r6BandAtlas_seven_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandSeven.not_separating_in_R6_stage_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture & Reusable Stage-7 Laws

1. **Sup-preservation and `15`-shift laws**: Using `Self.act_sup_of_strict_sup` and `act_mu_eq_mu_app : (Alg).act g (mu h) = mu ((Alg).app g h)` (proved from continuity of `act g` on strictly increasing ω-sequences), applying `num 15` shifts `z ↦ 16`, `mu z ↦ mu16 z`, and `gamma z m ↦ gamma (num 16) m`. A pure-kernel `A_8` table verification (`a8_ok_1..4`) gives `value 256 15 8 = 128`, hence `act_num_fifteen_gamma_three : 15(γ 3) = γ 7` and `gamma_shifted_sixteen_three : gamma (num 16) 3 = γ 7`. [Lean]
2. **Exact stage-7 thresholds at `σ` and `μ(16)`**:
   - `act_num_sixteen_lt_gamma_seven_iff : 16(y) < γ 7 ↔ y < mu16 z` and `act_num_thirtytwo_lt_gamma_seven_iff : 32(y) < γ 7 ↔ y < mu16 z`. [Lean]
   - `act_num_three_mu4_eq_mu16 : 3(mu4 z) = mu16 z` and `mu16_lt_act_num_two_sigma : mu16 z < 2(sigma z)`. [Lean]
   - `gamma_seven_lt_act_z_sigma : γ 7 < z(sigma z)` and `act_z_lt_gamma_seven_iff : z(x) < γ 7 ↔ x < sigma z`, via `z(15(γ 3)) = 16(z(γ 3))` and `z(σ) > 15(γ 3) = γ 7`. [Lean]
   - `act_num_sixteen_lt_act_num_fifteen_sigma : ∀ w < mu16 z, 16(w) < 15(sigma z)`, separating `51(x) = 16(16(3(x)))` strictly below `15(x)`. [Lean]
   - `not_mem_range_num_three_of_ge_sigma` and `act_num_twelve_lt_act_num_three : 12(x) < 3(x)` on `[σ, γ 3)`. [Lean]
3. **Complete 128-letter classification on `[σ, γ 3)`**: Exactly 41 numerals are live, collapsing into the 10-step strict chain `x < 4(x) < 12(x) < 3(x) < 28(x) < 19(x) < 2(x) < 60(x) < 51(x) < 15(x) < γ 7`, while the remaining 87 numerals are `≥ γ 7` (75 killed by `value 128 m 4 = 128` via `a7_dead4_of_not_special`, 5 in `{18,34,50,82,98}` killed because `2(x) > mu16 z`, and 7 in `{1,17,33,49,65,81,97}` killed because `z(x) ≥ z(σ) > γ 7`). [Lean]
