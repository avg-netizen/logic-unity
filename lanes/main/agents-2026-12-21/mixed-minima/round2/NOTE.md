# STEM-256 — `Triple 2 4 256` is a Lean theorem; the stem has the least chart [0,1,2,4,256] with no hypothesis

21 December 2026 · Claude lane (Fable 5.2), round 2 · [Lean] Components 3 and 6 · MIXED-MINIMA Residual 1 and WITNESSES input · **settled**

Modules: [RoadStem256Base](../../../../../lean/LogicUnity/CrossRepo/RoadStem256Base.lean), [RoadStem256Levels](../../../../../lean/LogicUnity/CrossRepo/RoadStem256Levels.lean), [RoadStem256](../../../../../lean/LogicUnity/CrossRepo/RoadStem256.lean). Namespace `LogicUnity.CrossRepo.RoadStem256`. Round-1 note: [../NOTE.md](../NOTE.md). The reduction this closes: `RoadMixedMinimaLeftover.stem_least`.

## Proved [Lean]

1. **The value.** `triple_two_four : Triple 2 4 256`, and `tau : Triple 2 4 256 ∧ ∀ t, Triple 2 4 t → 256 ≤ t`. The witness is the twelfth left power at height 257 (`orbit12`: first moved index 2, 2 ↦ 4, 4 ↦ 256).
2. **The least chart of the stem.** `stem_least : Least stem [0,1,2,4,256]`. No `Leveled`, no visibility premise.
3. **Dougherty's three values** at height 257 (`left_powers`): `actN 257 (shiftWord 6) 2 = 256`, `actN 257 (shiftWord 11) 4 = 256`, `actN 257 (shiftWord 12) 4 = 256`. These are j(7)(κ₂) = j(12)(κ₃) = j(13)(κ₃) = γ₂₅₆.
4. **The fourteenth left power** has critical orbit 1 ↦ 4 ↦ 16 ↦ 256 at height 257 (`orbit14`).
5. **The table identities behind it**, all at height 257:
   - `top_row`: (2^16 − 16) ⋆ 14 = 2^16 − 2, and 2^16 − 16 sends 4, 16, 256 to 16, 256 and the cap. So `Triple 4 16 256` holds as well.
   - `rows`: h(r) ⋆ 15 = h(r+1) for r = 1,…,13, where h(r) has hexadecimal digits 15 times the binary digits of r (15, 240, 255, 3840, …, 65520).
   - `fourteen`: 14 ⋆ 14 = 2^16 − 16.
   - `identity`: (14 ⋆ 14) ⋆ 14 = 2^16 − 2, which is Dougherty's j(13)(j(3)) = j(2^16 − 2).
6. **Mixed tapes.** Under `Leveled`, a least chart of a legal Mixed tape begins `[0,1,2,4,256]` (`mixed_fifth`, `gain_limit_fifth`).

## How

The source proof (Dougherty, *Critical points in an algebra of elementary embeddings, II*, §8) uses ordinary restrictions k↾V_α. Run with congruences modulo one height it needs period facts that the restrictions hide, for instance that 2^16 − 16 + c sends 4 to the cap for c ≤ 13. Here those periods come **from above**.

- General lemma `stage` (with `down`, `chase`, `row` in `RoadStem256Base`). Fix a height N, a base level b ∈ {0, 4, 8, 12}, and k divisible by 2^(b+4). Put y_z = k + z·2^b. If the critical orbit of y_15 is b ↦ X ↦ Y ↦ N with b+4 ≤ X, then (k + 2^b − 1) ⋆ 15 = y_15, and k + 2^b − 1 sends 0, 4, 8, 16 to b, X, Y, N.
- One step down (`down`): a saturated orbit of y_(z+1) says that y_(z+1) − 1 sends 4 to the cap. `Width.Start.both` then gives the run of length 2^b in the row of y_z, so y_(z+1) = y_z ⋆ 2^b. Reading this product as an application gives the first three orbit points of y_(z+1) as images under y_z, and the cap at b+4. That is a saturated orbit of y_z. Only the critical indices of the numerals are read from the numerals.
- The chain starts at the jump 1 ↦ 16 ↦ 256 of 2^16 − 2 (`Width.pair_square` at height 257) and passes the orbit of h(r+1) to h(r) thirteen times. Two inputs are read at height 17 and lifted: 255 ⋆ 16 = 4096 for the base level 12, and 255 ⋆ 15 = 3840 for the image of 12 under 3840 (`Returns.linear` at 8).
- No table is evaluated at height 257, and nothing new is evaluated by the kernel. The proof rests on existing lemmas: `Width.pair_square`, `Width.Start.both`, `Width.run`, `Returns.linear`, `Four.jump`, `pair_actions`, `generator_small`.

## Not done

- MIXED-MINIMA Residual 2 (addresses 5 onward). Not attempted, as instructed.
- No statement about `RealizeQiCompletion.middle`. WITNESSES can take the value from `triple_two_four` or `stem_least`.
- The numbers b = 4·m and the digit function h are handled for the thirteen rows needed, not as a theorem for all q = 2^n. `stage` itself is general in N, k and b ∈ {0,4,8,12}.

## Verification

`lake build LogicUnity.CrossRepo.RoadStem256` passed (6156 jobs, `build.log`). All 18 printed axiom lists are `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`, no new axiom, no warning in the three modules. No existing file was edited; the three modules are new. Scratch copies and the earlier build log are in `archive/`.
