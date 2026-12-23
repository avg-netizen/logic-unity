# MIXED-MINIMA — τ = 256 from one cited table value; every triple from 2 through a middle ≥ 4 ends at ≥ 256; most stem charts end at ≥ 256

21 December 2026 · Claude (Opus 5.5), separate session via Desk Connect, inbox only · [Lean] + [source] · Components 3 and 6 · MIXED-MINIMA, Residual 1 of `lanes/main/agents-2026-12-21/mixed-minima/NOTE.md` · **not settled; the base-point case is settled modulo one source value**

Module (inbox, not filed): `RoadMixedMinimaAnchor.lean` in this folder, namespace `LogicUnity.CrossRepo.RoadMixedMinima`, imports `RoadMixedMinimaParser`. Intended path on filing: `lean/LogicUnity/CrossRepo/RoadMixedMinimaAnchor.lean`.

## Proved [Lean]

1. **Wide middles.** `two_wide : 5 ≤ z → Triple 2 z t → 256 < t`; `two_ge : 4 ≤ z → Triple 2 z t → 256 ≤ t`; `base_ge : Admitted stem [0,1,2,z,t] → 256 ≤ t`. Same two squarings as `triple_256`, run on F = v·gen and G = F·gen with G(z) = F(2) and G(F 2) = F(4) < v(z).
2. **Charts off the base points.** For `Admitted stem [a,b,c,d,e]` put v = w·u, F = v·u, G = F·u from the two words of `stem_words`. Then G has critical index b, fixes everything below b, and has orbit b ↦ d ↦ F(c) ↦ e.
   - `chart_small : b < 4 → 256 ≤ e`.
   - `chart_mid : b < 16 → 15 ≤ d → 256 ≤ e`.
   - `chart_block : 16 ∣ p → p ≤ b < p+16 → p+15 ≤ d → (p < b ∨ d < p+16) → p+256 ≤ e` (the square bound of `Slide.square` in the block at p).
3. **Upper side.** `eighth_chart` (visibility of `uL 4`): `Admitted stem [0,1,2,4,(8th)(4)]` and `(8th)(4) ≤ (7th)(2)`, where (k-th) is `shiftWord (k-1)`. Hence `tau_of_seventh`: if `actN N (shiftWord 6) 2 ≤ 256` at a level N where `uL 4` is visible, then `Triple 2 4 256` and every `Triple 2 4 t` has `256 ≤ t`, so **τ = 256**.
4. **Reduction.** `least_of_256 : Triple 2 4 256 → (∀ ys, Admitted stem ys → 256 ≤ read ys 4) → Least stem [0,1,2,4,256]` (no table hypothesis). `residual_of_256` combines it with 2: given `Triple 2 4 256`, the stem has the least chart `[0,1,2,4,256]` as soon as 256 ≤ e holds for the remaining charts, namely those with 4 ≤ b < 256 and, for p = 16·⌊b/16⌋, either d < p+15, or b = p and d ≥ p+16.

## Cited [source]

Dougherty, *Critical points in an algebra of elementary embeddings, II*, §8 (arXiv math/9503204), citing Dougherty, *Critical points in an algebra of elementary embeddings*, §5: "j(7)(κ2), j(12)(κ3), and j(13)(κ3) are equal to each other, … they are all equal to γ256". There κ0 = cr j, κ(n+1) = j(κn), and γn is the n-th critical point; cr j(2^n) = γn (his Theorem 2.1). So κ2 = γ2, and the value is `actN N (shiftWord 6) 2 = 256` in this repository's indexing. With 3 it gives **τ = 256**. I read the quoted passages through a fetch of the arXiv PDF, not by checking his §5 computation. The Lean side needs only `≤ 256`.

## What this changes

- The lane's open guess "is τ = s" is answered by the source: s = (8th)(4) is squeezed between 256 (`triple_256`) and (7th)(2) = 256, so τ = s = 256.
- **Base-point form of Residual 1: holds**, given the cited value (1 and 3). The analogy with anchors 0 and 1 held: the middle 4 is the cheap middle, and 256 is also the square barrier.
- **Residual 1 in full: still open**, now as a concrete finite statement: no admitted chart of the stem with 4 ≤ b < 256 in the two leftover shapes of 4 has fifth address below 256. All five addresses of such a counterexample are below 256. A counterexample would still leave every recognized Mixed tape without a least chart (lane result 3).
- Residual 2 (addresses 5 onward) is untouched.

## Why it stopped here [hand]

The leftover charts are those where b, c, d sit inside one block of 16 below its 15th point, or b is a multiple of 16 and d leaves its block. The square bound needs the image of the block start to stay in the block and the next image to leave it. In the leftover shapes one of the two fails, so the bound has to come from the 4-blocks inside (`returns_four`) or from the binary-anchor `Lower`/`Engine` machinery of `RealizeTapePointwiseLower`, which handles arbitrary first addresses. I did not try either. Proving `actN (shiftWord 6) 2 = 256` in Lean means formalizing Dougherty's §5 chase through the left powers 7–13 plus his Theorem 7.2 jump at 16. `jump_tower 2` gives the jump but not the link to the 7th left power.

## Verification

`lean RoadMixedMinimaAnchor.lean` from `projects/logic-unity/lean`, with the lanes' `leanpath.txt` read through the `/srv/vault` mount and toolchain 4.32.0-rc1: no errors, no warnings. All ten `#print axioms` lines are `propext`, `Classical.choice`, `Quot.sound` (`check.log`). No `sorry`, no `native_decide`. Not built with `lake`: this session cannot write to the repository or its `.lake`. The main thread should run `lake build LogicUnity.CrossRepo.RoadMixedMinimaAnchor` after filing. No existing file edited, no A-R number taken, no commit.
