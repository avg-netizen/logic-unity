# Row 12 (`RECOVER`): Universal All-`(m, r)` Quarter, Eighth, and Even-Sixteenth Lifting Laws for Laver-Table Scaling Embeddings

- **Claim**: `claims/2026-12-25-1208-gemini-recover-scaling-embed-lift.md` (**Status: DONE**)
- **Lean module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverScalingEmbedLift.lean` (`LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift`)

## Main Lean Statements (All Hypotheses Included) [Lean]

```lean
theorem blockShift_of_linear_anchor {m r A L : ℕ}
    (hE : ScalingEmbed m r)
    (hA : 0 < A) (hL : 0 < L) (hL_lt : L < 2 ^ m) (hAL : A + L ≤ 2 ^ (m + 1))
    (hlin : ∀ b, 0 < b → b ≤ L * 2 ^ r →
      value (2 ^ (m + 1 + r)) (A * 2 ^ r) b = A * 2 ^ r + b)
    (hhit : value (2 ^ (m + 1 + r)) (A * 2 ^ r) (2 ^ (m + r)) = 2 ^ (m + 1 + r)) :
    ∀ a, A ≤ a → a < A + L →
      value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r

theorem scalingEmbed_succ_iff_quarter {m r : ℕ} (hm : 2 ≤ m) (hE : ScalingEmbed m r) :
    ScalingEmbed (m + 1) r ↔
      ∀ a, 0 < a → a < 2 ^ (m - 1) →
        value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r

theorem scalingEmbed_succ_iff_eighth {m r : ℕ} (hm : 4 ≤ m) (hE : ScalingEmbed m r) :
    ScalingEmbed (m + 1) r ↔
      ∀ a, 0 < a → a < 2 ^ (m - 2) →
        value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r

theorem scalingEmbed_succ_iff_sixteenth_of_even {m r : ℕ} (hm : 4 ≤ m)
    (heven : Even (m + 1 + r)) (hE : ScalingEmbed m r) :
    ScalingEmbed (m + 1) r ↔
      ∀ a, 0 < a → a < 2 ^ (m - 3) →
        value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r

theorem scalingEmbed_six_even_iff_three_entries (t : ℕ) (hE5 : ScalingEmbed 5 (2 * t)) :
    ScalingEmbed 6 (2 * t) ↔
      ∀ a, (a = 1 ∨ a = 2 ∨ a = 3) →
        value (2 ^ (6 + 2 * t)) (a * 2 ^ (2 * t)) (2 ^ (2 * t)) = (a + 1) * 2 ^ (2 * t)

theorem num_mul_agree_succ_of_sixteenth_of_even {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o}
    (z : Self ho) {m r : ℕ} (hm : 4 ≤ m) (heven : Even (m + 1 + r)) (hE : ScalingEmbed m r)
    (h16 : ∀ a, 0 < a → a < 2 ^ (m - 3) →
      value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r) :
    ∀ k, 0 < k → k ≤ 2 ^ (m + 1) →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z (m + r))
        (num (universeAlgebra ho) (num (universeAlgebra ho) z (2 ^ r)) k)
        (num (universeAlgebra ho) z (k * 2 ^ r))
```
(Also proved: `value_sub_four_linear_of_even`, `value_sub_four_hit_of_even`, `num_mul_agree_succ_of_quarter`, and `num_mul_agree_succ_of_eighth` [Lean].)

## Scope Verdict
This settles the claimed narrow question in full—establishing the unconditional all-`(m, r)` Quarter, Eighth, and Even-Sixteenth lifting laws for `ScalingEmbed` and strong-mover numeral alignment—and settles a structural piece of Row 12 (`RECOVER`) without settling full stage-independence of `Atlas` [Lean].

## What Is Still Open
- Deciding `ScalingEmbed 5 (2 * t)` for general `t` (Python computation up to `A_{15}` shows `ScalingEmbed 5 r ↔ 4 ∣ r`, failing at `a = 3` for `r ≡ 2 (mod 4)` [computation], [conj]) and, more generally, characterizing which `(m, r)` satisfy `ScalingEmbed m r` on the remaining first eighth / first sixteenth `1 ≤ a < 2^(m - 2)` or `2^(m - 3)`.
- Extending the linear-anchor method below `2^(n - 4)` (e.g., to `2^(n - 5)` for `n` in higher residue classes) and closing the lower-band `RECOVER` gap (`x < γ_z(n - 2)`) for Row 12.

## Proof Mechanism (Summary)
- **`blockShift_of_linear_anchor`** [Lean]: Given `ScalingEmbed m r` (`n = m + 1 + r`, `d = 2^r`) and an anchor `q = A * d` that is linear up to `L * d` (`L < 2^m`) with `value (2^n) q (2^(n-1)) = 2^n`, every `a = A + u` (`0 < u < L`) satisfies `value (2^n) (a * d) q = 2^n` (`hit_of_linear_prefix`), hence `(a * d) * d = (a * d) * (q + d) = q * ((u * d) * d)` by left distributivity. Projecting `(u * d) * d` to `A_{m + r}` via `BlockShift m r` gives `(u + 1) * d (mod 2^(n-1))`, and linearity of `q` returns `q + (u + 1) * d = (a + 1) * d`.
- **Anchors** [Lean]:
  - Quarter (`m ≥ 2`, all `r`): `q = 2^(n - 2)` via `value_quarter_row` and `firstHit_quarter_row`.
  - Eighth (`m ≥ 4`, all `r`): for odd `n`, `q = 2^(n - 3)` (`quarter_sub_two_pow_parity` at even `k = n - 3`); for even `n ≥ 6`, `q = 2^(n - 3)` on `[2^(m-2), 3·2^(m-3))` (odd `k = n - 3`) and `q = 3·2^(n - 4) = 2^(n - 2) - 2^(n - 4)` on `[3·2^(m-3), 2^(m-1))` (even `k = n - 4`).
  - Even-Sixteenth (`m ≥ 4`, `Even (m + 1 + r)`): `q = 2^(n - 4)` via `value_sub_four_linear_of_even` (from `forbidden_band_even`) and `value_sub_four_hit_of_even` (using `a * (2a) = (2a) * (2a) > 2^(n-1)` by LD to rule out period `2^(n-1)`).

## Verification & `#print axioms` Output [Lean]
Compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverScalingEmbedLift.lean` (exit code 0, zero warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`). Verbatim output:
```
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift.value_sub_four_linear_of_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift.value_sub_four_hit_of_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift.blockShift_of_linear_anchor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift.scalingEmbed_succ_iff_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift.scalingEmbed_succ_iff_eighth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift.scalingEmbed_succ_iff_sixteenth_of_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift.scalingEmbed_six_even_iff_three_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift.num_mul_agree_succ_of_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift.num_mul_agree_succ_of_eighth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift.num_mul_agree_succ_of_sixteenth_of_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
