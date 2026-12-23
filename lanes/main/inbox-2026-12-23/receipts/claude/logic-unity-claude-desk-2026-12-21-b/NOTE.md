# MIXED-MINIMA — every chart of the stem ends at 256 or above; the stem has the least chart [0,1,2,4,256] given Dougherty's value

21 December 2026 · Claude (Opus 5.5), Desk Connect session, inbox only · [Lean] + one [source] value · Components 3 and 6 · MIXED-MINIMA Residual 1 (`lanes/main/agents-2026-12-21/mixed-minima/NOTE.md`) · **Residual 1 settled modulo one cited table value; Residual 2 open, so the target is not settled**

Modules (inbox, not filed): `RoadMixedMinimaLeftover.lean` here, importing `RoadMixedMinimaAnchor` (in `../logic-unity-claude-desk-2026-12-21/`) and `RealizeTapePointwiseDiagonal`. Namespace `LogicUnity.CrossRepo.RoadMixedMinima`. Intended paths: `lean/LogicUnity/CrossRepo/RoadMixedMinimaAnchor.lean`, `…/RoadMixedMinimaLeftover.lean`.

## Proved [Lean]

1. **`chart_all : Admitted stem [a,b,c,d,e] → 256 ≤ e`.** No hypothesis on the tables, no `Leveled`. Every chart of the stem ends at 256 or above.
2. **`stem_least : Triple 2 4 256 → Least stem [0,1,2,4,256]`.** With `triple_256`, `Triple 2 4 256` is equivalent to τ = 256, so the lane's Residual 1 holds exactly when τ = 256.
3. **`stem_least_of_seventh`:** if `actN N (shiftWord 6) 2 ≤ 256` at a level N where `uL 4` is visible, the stem has the least chart [0,1,2,4,256] (via `tau_of_seventh` of the first module).

How 1 goes. A chart carries five words with orbits ending at e: F = v·u (a ↦ b ↦ d ↦ e), G = F·u (b ↦ d ↦ x ↦ e), v = w·u (c ↦ d ↦ e), F·F (b ↦ d ↦ e) and G·G (d ↦ x ↦ e).
- `sq16`: a word whose critical index s is not a multiple of 16 fixes the start P of its block of 16, so `Slide.square` with the return chain at 16 gives P+256 at P+16.
- `sq4`: if s is not a multiple of 4 and the first image leaves the block of 4, a square in the 4-block pushes the orbit past the 16-block first.
- `chart_ge` (any of a, b, c, d off the multiples of 16): a case split on b mod 4, a mod 4, a mod 16, b mod 16, c mod 16, d mod 16. It uses the gap bounds of the rows and one parity case: b, c, d in one 4-block forces `Triple b (b+1) (b+2)` with b odd, which `diagonal_iff` excludes.
- `sixteen_absent` (all four multiples of 16, e < 256): the gaps force b = a+16, c = a+32, d ≥ a+64. `diagonal_iff` on a ↦ a+16 ↦ a+32 gives 32 ∣ a. `Triple.aligned` (n = 5) on b ↦ d ↦ x then needs 64 ∣ b, which is false.

The first module's partial lemmas (`chart_small`, `chart_mid`, `chart_block`, `residual_of_256`) are superseded by `chart_all`. Keep or drop them when filing.

## Cited [source]

Dougherty, *Critical points in an algebra of elementary embeddings, II*, §8, citing Dougherty 1993 §5: j(7)(κ2) = γ256, so `actN (shiftWord 6) 2 = 256` in this repo's indexing (κ2 = γ2). Hence `Triple 2 4 256` (`tau_of_seventh`) and τ = 256. The arguments are in `../logic-unity-claude-desk-2026-12-21/NOTE.md`. This is the only non-Lean input. Proving it in Lean means formalizing Dougherty's chase through the left powers 7 to 13 and his Theorem 7.2 jump at 16.

## What this changes for MIXED-MINIMA

- Lane result 3 says a least chart of any recognized Mixed tape restricts to a least chart of the stem. That necessary condition is now met, with the least stem chart [0,1,2,4,256] (given the source value). The obstruction route "the stem has no least chart" is closed.
- **Open: Residual 2**, addresses 5 onward. Does every recognized Mixed tape (or `gainLimit` first) have a least chart extending [0,1,2,4,256]? The lane's hand remark: on the seed tape the next row asks for a triple from 4 through the fifth address x ≥ 256. Is the least end attained at x = 256? The tools here (`sq16`, `sq4`, the 256-block square from `returns_tower 3`, `Triple.aligned`) look like the right ones to try next.

## Verification

`check.log`: `Combined.lean` is the first module without its `#print` lines followed by this module without its imports. Checked with `lean` from `projects/logic-unity/lean`, toolchain 4.32.0-rc1, the lanes' LEAN_PATH read through `/srv/vault`. No errors, no warnings; all eight axiom lines are `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`, no raised heartbeats. Not lake-built: this session cannot write to the repository. After filing, run `lake build LogicUnity.CrossRepo.RoadMixedMinimaLeftover`. No existing file edited, no A-R number taken, no commit.
