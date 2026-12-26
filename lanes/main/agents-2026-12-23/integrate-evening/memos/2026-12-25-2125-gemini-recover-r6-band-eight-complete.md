# Stage-8 `[sigma z, γ 3)` (`R6`) Atlas Rigidity — Row 12 (`RECOVER`)

## Main Lean Theorems (All Hypotheses) [Lean]

Module: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverR6BandEightComplete.lean` (`namespace LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete`, compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, `EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`, never imports `RoadFiniteProofOrder`).

```lean
theorem sig_eight_eq_rk8_R6
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) {x : Set.Iio o}
    (hlo : sigma z ≤ x) (hhi : x < gamma (universeAlgebra ho) z 3) :
    sig z 8 x = sigOfRank 8 rk8_R6

theorem r6BandAtlas_eight_eq_singleton
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    R6BandAtlas z 8 = {sigOfRank 8 rk8_R6}

theorem r6BandAtlas_eight_eq
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R6BandAtlas z 8 = R6BandAtlas z' 8

theorem not_separating_in_R6_stage_eight
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 8 x ∉ Atlas z' 8) :
    ¬ (sigma z ≤ x ∧ x < gamma (universeAlgebra ho) z 3)
```

## Verdict [Lean][hand]

This **settles the claimed question completely**—proving unconditionally across all limit ordinals `o, o'` (in arbitrary universes `u, v`) and all strong movers `z : Self ho`, `z' : Self ho'` that `R6BandAtlas z 8 = {sigOfRank 8 rk8_R6} = R6BandAtlas z' 8` and that no stage-8 separating point lies in `[sigma z, γ_z(3))`—which settles **part of** Row 12 (`RECOVER`), leaving `[γ_z(3), γ_z(4))` at stage 8 and the general stage-`n` (`n ≥ 7`) separation question open.

## What Is Still Open [source][hand]

- **Stage 8 (`n = 8`)**: Combined with the already-settled bands `[0, mu z)` (`GeminiRecoverLowerBand`), `[mu z, γ_z(2))` (`GeminiRecoverMuBandEight`), `[γ_z(2), sigma z)` (`GeminiRecoverR5BandEight`), and `[γ_z(4), o)` (`BarrierBand`), the only remaining open band at stage 8 is `[γ_z(3), γ_z(4))` [source].
- **Stage 7 (`n = 7`) and general `n`**: On stage 7, `[γ_z(3), μ_4(z))` remains open (with `[γ_z(3), γ_z(3) * γ_z(0))` separately claimed in `2026-12-25-2122-gemini-recover-band3-mul-g0-seven`) [source]; finding a genuine stage-`n` separating point (or proving full atlas invariance for all `n`) remains open for Row 12 [hand].

## Key General Laws & Engineering Summary [Lean][hand]

- **General laws proved** [Lean]: `act_sup_of_strict_sup` (general supremum equivariance for elementary self-embeddings), `act_mu_eq_mu_app` (`g(mu h) = mu (app g h)`), `act_z_gamma_three : z(γ_z(3)) = γ_z(8)` (via pure-kernel verified `BTree` realizations of `A_8` and the lower half of `A_9`), `tau z := sup_{y < γ_z(2)} z(y) < γ_z(4)`, `act_num_sixteen_lt_act_num_fifteen_tau : ∀ w < γ_z(6), 16(w) < 15(tau z)`, `act_num_fifteen_tau_lt_act_num_two_mu3 : 15(tau z) < 2(mu3 z)`, and `act_num_eighteen_lt_act_z_sigma : ∀ x < γ_z(3), 18(x) < z(sigma z)`.
- **17-level stage-8 `R6` collapse** [Lean]: Every `x ∈ [sigma z, γ_z(3))` has `89` live numerals partitioned into `17` strictly ordered classes (`v 0 < v 1 < ... < v 16 < γ_z(8)`) and `167` dead numerals (`≥ γ_z(8)`), matching `rk8_R6`.
- **Resolution of prior `2026-12-25-1146` bottleneck** [hand]: Replaced `agree_mul_seven` + literal `num Alg z (2^k)` unification (which triggered recursive unfolding of `num` in `whnf`) with `crit_num_ge_of_dvd`, `crit_num_eq_gamma_of_a8`, and symbolic `act_num_gamma_eq_of_a8` using `agree_a8_lt`, plus resolved `let`-bound `m` rewrites and `k1` definitional matching in `sig_eight_eq_rk8_R6`.

## `#print axioms` Output [Lean]

```text
'LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_sup_of_strict_sup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_mu_eq_mu_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_z_gamma_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_num_sixteen_lt_act_num_fifteen_tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_num_fifteen_tau_lt_act_num_two_mu3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_num_eighteen_lt_act_z_sigma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.sig_eight_eq_rk8_R6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.r6BandAtlas_eight_eq_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.r6BandAtlas_eight_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.not_separating_in_R6_stage_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
