# Row 12 (`RECOVER`): Unconditional All-`n` Multi-Point Invariance for Band-Separated Composition-Power Families

## Main Theorem (Exact Lean Statement, All Hypotheses)

Module: `LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverBandSeparatedPowers.lean`, compiled cleanly via `/srv/vault/projects/gemini-mcp/bin/lean -j2` with exit code `0`, zero `sorry`, zero `native_decide`, no import of `RoadFiniteProofOrder`) [Lean].

Section parameters: `universe u v w`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`.

```lean
inductive IsCompPower (w : Code) : Code → ℕ → Prop
  | base : IsCompPower w w 1
  | comp {u₁ u₂ : Code} {d₁ d₂ : ℕ} :
      IsCompPower w u₁ d₁ → IsCompPower w u₂ d₂ → IsCompPower w (.comp u₁ u₂) (d₁ + d₂)

theorem fin_invariant_band_separated_powers {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') {W : Set Code}
    (hcritFin : ((fun w => (Alg).crit (RealizeQiSource.eval Cmp z w)) '' W).Finite)
    (P : Pattern I)
    (hband : ∀ w ∈ W, ∀ i j : I, (P.lt i j ∨ P.lt j i) → P.move w i j →
      ∀ v ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z w) <
        (Alg).crit (RealizeQiSource.eval Cmp z v) →
        P.move v i i ∧ P.move v j j)
    (hpow : ∀ w ∈ W, (∃ i j : I, (P.lt i j ∨ P.lt j i) ∧ P.move w i j) →
      ∃ g : Code, ∀ v ∈ W,
        (Alg).crit (RealizeQiSource.eval Cmp z v) = (Alg).crit (RealizeQiSource.eval Cmp z w) →
        ∃ d, IsCompPower g v d) :
    Observes Cmp z W P ↔ Observes Cmp' z' W P
```

Immediate corollaries in the same module [Lean]:
- `fin_invariant_band_separated_comp_union`: unconditional invariance for any subset `W` of `⋃ g ∈ G, {u | ∃ d, IsCompPower g u d}` for any finite family `G : Finset Code` with pairwise distinct critical points and any band-separated `P`.
- `fin_invariant_comp_powers_cor`: recovers single-generator infinite composition-power invariance (`m = 1`).
- `fin_invariant_band_separated_cor`: recovers unique-active-code-per-band invariance (`d = 1`).

## Scope Verdict

This theorem settles our claimed narrow question completely and settles part of Row 12 (`RECOVER`) by proving an unconditional all-`n` multi-point invariance law that strictly unifies multi-band band-separated invariance and infinite composition-power invariance across arbitrary limit ordinals `o, o'` [Lean].

## What Is Still Open

1. **Cross-band active edges (dropping `hband`)**: patterns where a lower-critical code `w` moves `x_i ↦ x_j` while a higher-critical code `v` (`crit(w) < crit(v)`) also moves `x_i` or `x_j` (so `x_i` or `x_j` lies at or above `crit(v)`) [hand].
2. **Same-band non-power movers (dropping `hpow`)**: two distinct active codes `u, v ∈ W` sharing the same critical point `c` that are not composition powers of a common generator `g` (e.g., `u = z`, `v = z · (z · z)` vs. unrelated codes with equal `crit` via right-application) [hand].
3. **Full `RECOVER` for all finite/infinite `W` and stage `n ≥ 7` full-orbit atlases** (`ROW-12-RECOVER.md`) [source].

## `#print axioms` Output (Verbatim)

```text
'LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers.isCompPower_eval_act' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers.isCompPower_crit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers.interior_act_iterate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers.top_act_iterate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers.crit_image_finite_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers.fin_transfer_band_separated_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers.fin_invariant_band_separated_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers.fin_invariant_band_separated_comp_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers.fin_invariant_comp_powers_cor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers.fin_invariant_band_separated_cor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture

1. **Composition-power action and critical-point laws (`isCompPower_eval_act`, `isCompPower_crit`)** [Lean]: Any `u` with `IsCompPower g u d` satisfies `act (eval z u) x = (act (eval z g))^[d] x` and `crit (eval z u) = crit (eval z g)`, regardless of right/left bracketing.
2. **Exact iterate characterization in every critical band (`interior_act_iterate_iff`, `top_act_iterate_iff`)** [Lean]: For any active generator `g` on an interior band `[c_r, c_{r+1})` (resp. top band `[c_{m-1}, o)` with finite level bound `M`), `((Alg).act g)^[d] y₁ = y₂` holds iff `L(y₂) = L(y₁) + d` and `Top(y₁) = Top(y₂)`, where `L` is the `g`-orbit level (`interiorL` / `topL`) and `Top` is the canonical orbit representative (`interiorTop` / `topTop`).
3. **Transfer of finite critical-point set and witness reconstruction (`crit_image_finite_transfer`, `fin_transfer_band_separated_powers`)** [Lean]: Sort the finitely many distinct critical points `c_0 < ... < c_{m-1}` of `W` under `z` (and their transferred counterparts `c'_0 < ... < c'_{m-1}` under `z'`). Map each witness point `u_a` in band `r` to `φ(a) = baseL(a) + tail(a)` in `Iio o'`, where `baseL(a)` uses `κ(g'_r, lvl a)` (shifted by `+ c'_{r-1}` when `r ≥ 2` and `band r` is active) and `tail(a)` encodes `(band a, color a)` via Cantor-style pairing `M_col * band a + color a`. Strict monotonicity, `prelimit_add_nat_inj`, and critical-point arithmetic ensure `act (eval z' w) (φ a) = φ b ↔ act (eval z w) (u a) = u b` for every `w ∈ W` (active or passive, arbitrary power `d`).
