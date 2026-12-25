# Row 11 / Row 30 (`MIXED-MINIMA`): Unconditional `Triple` Non-Monotonicity Laws

**Module**: `LogicUnity.CrossRepo.GeminiMixedTripleNonMono`
**File**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedTripleNonMono.lean`
**Status**: `DONE` (compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, `EXIT=0`, zero warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`).
**Scope note**: The second sub-question originally listed in the claim (`Returns y 4` classification) was dropped without duplication because `2026-12-25-0339-gemini-returns-one-four.md` (`GeminiMixedReturnsBarrier.lean`) completed it first.

## Exact Lean Statements of Main Theorems [Lean]

```lean
theorem triple_pred_relative_barrier {c z p t : ℕ}
    (hc : 2 ∣ c) (hcz : c + 3 < z) (hret : Returns z p)
    (ht : Triple c (z - 1) t) :
    2 * z < p + t

theorem triple_pred_tower_barrier {p c k t : ℕ}
    (hk : 1 ≤ k) (hp : tower k ∣ p) (hc : 2 ∣ c) (hcz : c + 3 < p + tower k)
    (ht : Triple c (p + tower k - 1) t) :
    p + tower (k + 1) < t

theorem triple_nonmono_dyadic {c n : ℕ} (hn : 2 ≤ n) (hc : 2 ^ (n + 1) ∣ c) :
    Triple c (c + 2 ^ n) (c + 2 ^ (n + 1)) ∧
    ∀ t, Triple c (c + 2 ^ n - 1) t → c + 2 ^ (n + 1) < t

theorem triple_nonmono_shifted_tower {p k : ℕ} (hk : 1 ≤ k) (hp : 2 * tower k ∣ p) :
    Triple p (p + tower k) (p + 2 * tower k) ∧
    ∀ t, Triple p (p + tower k - 1) t → p + tower (k + 1) < t

theorem triple_not_monotone_in_second :
    ¬ (∀ c e₁ e₂ t₂, c < e₁ → e₁ < e₂ → Triple c e₂ t₂ →
        ∃ t₁, t₁ ≤ t₂ ∧ Triple c e₁ t₁)
```

All theorems above are unconditional (zero `Leveled` or totality hypotheses) [Lean].

## Verdict

This settles the general question from `seed-criterion/NOTE.md` §5 and `ROW-11-LEAST-COPIES.md` of whether `Triple c e t` is monotone in its second argument `e` (refuting it unconditionally along infinite dyadic and tower families), and settles only that sub-question rather than Row 11 (`MIXED-MINIMA`) as a whole [Lean].

## What Is Still Open

- Whether `BOGainLimit.gainLimit` has a pointwise-least admitted chart (`∃ ys, Least seed ys`) remains open [source].
- Whether `Quad 4 256 t s` is monotone in `t`, and whether any of the five place-criteria in `RoadMixedSeedCriterion.seed_criterion` (places 6–10) holds or fails for the seed, remains open [source].
- `MixedLeast` (Row 11) and transporting a non-monotonicity witness to `(4, 256)` (Row 30) remain open; `GeminiSeedTransport` showed that direct word transport destroys the failure and that any non-saturating transport to `(4, 256)` clears `2^(2^2059)` [source].

## Proof Summary & Concrete Instances

- **Mechanism** [Lean]: Given even `c`, `c + 3 < z`, and `Triple c (z - 1) t`, take a witnessing word `f` at level `t + 1`. Translating `jump_pow 0 : Triple 0 1 2` by `Slide.divides` gives `Triple c (c + 1) (c + 2)`; transporting by `f` gives a word `g` with `sigN (t + 1) g = z - 1` and `actN (t + 1) g z ≤ actN (t + 1) f (c + 2) < t`. Applying `Returns.relative` (for `Returns z p`) yields `2 * z < p + t`, and applying `Slide.square` to `returns_tower k` (for `z = p + tower k` with `tower k ∣ p`) yields `p + tower (k + 1) < t`.
- **Concrete instances matching `triples.log` (`A_22`) [computation] and Row 30** [Lean]:
  - `triple_nonmono_zero_three_four`: `Triple 0 4 8 ∧ ∀ t, Triple 0 3 t → 16 < t` (generalized to `triple_nonmono_zero_tower` for all `k ≥ 1`: `0 ↦ tower k ↦ 2 * tower k` vs `0 ↦ tower k - 1 ↦ > tower (k + 1)`).
  - `triple_nonmono_four_seven_eight`: `Triple 4 8 16 ∧ ∀ t, Triple 4 7 t → 20 < t` (using `Four.jump.square` and `p = 4, k = 1`).
  - `triple_nonmono_eight_eleven_twelve`: `Triple 8 12 16 ∧ ∀ t, Triple 8 11 t → 24 < t`.
  - `triple_nonmono_sixteen_nineteen_twenty`: `Triple 16 20 24 ∧ ∀ t, Triple 16 19 t → 32 < t`.
- **`Quad` corollaries** [Lean]: `quad_to_triple` shows `Quad a b t s → b < t → t < s → Triple b t s` via `.dot g g`, lifting both predecessor barriers directly to `Quad a b (z - 1) s` (`quad_pred_relative_barrier`, `quad_pred_tower_barrier`).

## `#print axioms` Output [Lean]

```text
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_pred_relative_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_pred_tower_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_shifted_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_zero_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_zero_three_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_four_seven_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_eight_eleven_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_sixteen_nineteen_twenty' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_not_monotone_in_second' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.quad_to_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.quad_pred_relative_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleNonMono.quad_pred_tower_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
```
