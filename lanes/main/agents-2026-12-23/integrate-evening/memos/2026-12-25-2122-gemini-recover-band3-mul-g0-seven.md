# Row 12 (`RECOVER`): Stage-7 Atlas Rigidity on `[γ 3, γ 3 * γ 0)`

**Module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverBandThreeMulG0Seven.lean` (`LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven`)
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-2122-gemini-recover-band3-mul-g0-seven.md`
**Verification**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverBandThreeMulG0Seven.lean` — `EXIT=0`, 0 errors, 0 warnings, no `sorry`, no `native_decide`, no import of `RoadFiniteProofOrder` [Lean].

## Main Lean Theorems (Exact Statements with All Hypotheses)

In namespace `LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven`, with section variables `variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}` and `Band3MulG0Atlas (z : Self ho) := {s | ∃ x : Set.Iio o, (gamma (Alg) z 3).val ≤ x.val ∧ x.val < (gamma (Alg) z 3).val * (gamma (Alg) z 0).val ∧ s = sig z 7 x}` [Lean]:

```lean
theorem sig_seven_mul_add_gamma_three (z : Self ho)
    {α : Set.Iio o} (hα_pos : (0 : Ordinal.{u}) < α.val) (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    sig z 7 (mulAddG3 z α hα u hu) = liftBand3From5 (sig z 5 u)

theorem band3MulG0Atlas_eq_canonical (z : Self ho) :
    Band3MulG0Atlas z = (canonicalBand3LowAtlas7 : Set (Signature 7))

theorem band3MulG0Atlas_seven_eq {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    Band3MulG0Atlas z = Band3MulG0Atlas z'

theorem separating_not_in_band3_mul_g0_stage_seven {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hsep : sig z 7 x ∉ Atlas z' 7) :
    ¬ ((gamma (Alg) z 3).val ≤ x.val ∧
       x.val < (gamma (Alg) z 3).val * (gamma (Alg) z 0).val)
```

## Scope Verdict

This settles **part of** Row 12 (`RECOVER`): it unconditionally rules out any stage-7 separating point in the sub-band `[γ z 3, γ z 3 * γ z 0)` for all limit ranks `o, o'` and strong movers `z : Self ho, z' : Self ho'` (strictly generalizing and completing the uncompiled `[γ 3, γ 3 + γ 3)` draft `GeminiRecoverBandThreeFourSeven`), while leaving `[γ z 3 * γ z 0, μ₄)` at stage `n = 7` and all stages `n ≥ 8` open [Lean].

## What Is Still Open

1. **Remaining stage-7 gap `[γ z 3 * γ z 0, μ₄)`**: Above `γ z 3 * γ z 0`, the quotient `α = x / γ 3` satisfies `α ≥ γ 0`, so odd live codes with critical point `γ 0` (such as `3`, `19`, `35`, `67`) move `α` rather than fixing it; thus the simple `liftBand3From5` law breaks sharply at `γ 3 * γ 0` [hand]. Note that `γ 3 * γ 0 = 4(γ 2 * γ 0) < 4(γ 2 * γ 2) < 4(γ 3) = μ₄` since `crit(4) = γ 2 > γ 0`, so `[γ 3 * γ 0, μ₄)` is non-empty [hand].
2. **Higher stages `n ≥ 8` and full `RECOVER`**: Even if `[γ z 3 * γ z 0, μ₄)` were also rigid at `n = 7`, Row 12 (`Atlas z n = Atlas z' n` for all `n` vs. an explicit separating stage `n ≥ 7`) remains open for `n ≥ 8` [source].

## `#print axioms` Output (Verbatim)

```text
'LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven.sig_seven_mul_add_gamma_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven.band3MulG0Atlas_eq_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven.band3MulG0Atlas_seven_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven.separating_not_in_band3_mul_g0_stage_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Mechanism (Summary)

- **Kernel-verified `A_7` (`N = 128`)**: The left-distributive table `A_7` is encoded as a binary tree and verified inside Lean's kernel (`by decide`, no `native_decide`), yielding the realization homomorphisms for all numerals `num z m` (`1 ≤ m ≤ 128`) [Lean].
- **Multiplicative-additive decomposition**: Every `x ∈ [γ 3, γ 3 * γ 0)` writes uniquely via `Ordinal.div_add_mod` as `x = γ 3 * α + u` with `0 < α < γ 0` and `u < γ 3` [Lean]. Because `γ 0 ≤ crit (num z m)` for all `m ≥ 1`, every numeral fixes `α`, so `act_add` and `GeminiRecoverTowerMonoid.act_mul` give `num z m (γ 3 * α + u) = (num z m (γ 3)) * α + num z m (u)` [Lean].
- **Four-layer partition of the 31 live codes**: On `γ 3 * α + u`, all 97 dead codes land `≥ γ 7`, while the 31 live codes split into four strictly ordered layers: Layer 0 (`[γ 3, γ 4)`: `8` multiples of `16`, all fixing `x`), Layer 1 (`[γ 4, γ 5)`: `{4,36,68,100}` and `{8,40,72,104}`), Layer 2 (`[γ 5, γ 6)`: `{20,84,24,88,12,76,3,67}`), and Layer 3 (`[γ 6, γ 7)`: `{52,56,44,35,28,19,2}`) [Lean]. Within each layer, left-cancellation of `(γ (3+k)) * α + ·` reduces all pairwise comparisons to stage-5 signature bits of `u`, proving `sig z 7 (γ 3 * α + u) = liftBand3From5 (sig z 5 u)` and hence `Band3MulG0Atlas z = ↑canonicalBand3LowAtlas7` [Lean].
