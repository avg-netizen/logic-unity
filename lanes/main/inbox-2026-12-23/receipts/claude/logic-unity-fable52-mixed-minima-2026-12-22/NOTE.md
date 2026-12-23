# MIXED-MINIMA Residual 2 — not settled; every chart of the gain limit has fifth-row address x5 ≥ 2^(2^2059), and the only possible "cheap" least chart is named

21 December 2026, 19:20–19:51 CST · Claude (Fable 5.2, high effort), Desk Connect session, inbox only · [Lean] + [source] + [hand] · Components 3 and 6 · MIXED-MINIMA Residual 2 · **target not settled: lower bounds for addresses 4 to 9 of every chart, a sufficient condition for a least chart, and the exact open statements. Paused at Joe's request after this round.**

Module (inbox, not filed): `RoadMixedMinimaResidualColumns.lean` in this folder, namespace `LogicUnity.CrossRepo.RoadMixedMinima`, imports `RoadMixedMinimaLeftover` and `RealizeTapePointwiseTower`. Intended path: `lean/LogicUnity/CrossRepo/RoadMixedMinimaResidualColumns.lean`.

## What the first half rests on (unchanged)

The least chart `[0,1,2,4,256]` of the stem rests on one value cited from Dougherty (`Triple 2 4 256`, from j(7)(κ₂) = γ₂₅₆). I did not verify it. The lane `2026-12-21-1901-claude-lane-stem-256` is formalizing it. **Nothing proved below uses it**: every [Lean] statement here is unconditional.

## Setting

`gainLimit` has ten addresses x0…x9 and eight rows. A chart is admitted when each row has a word: u: x0 ↦ x1 ↦ x2 ↦ x3; w: x0 ↦ x2, x1 ↦ x3, x2 ↦ x4; p: x0 ↦ x3, x1 ↦ x4, x2 ↦ x5; q: x3 ↦ x4 ↦ x5 ↦ x6; r: x3 ↦ x5, x4 ↦ x6, x5 ↦ x7; s: x5 ↦ x6 ↦ x7 ↦ x8; t: x0 ↦ x6, x1 ↦ x8, x2 ↦ x9.
`tower n = 2^(2^n)`. `C2 0 = 0`, `C2 (n+1) = C2 n + 2^(C2 n)`: 0, 1, 3, 11, 2059, 2059 + 2^2059, …

## Proved [Lean]

1. **Dougherty's counting lemmas, in the vocabulary of triples, with no hypothesis on the tables** (paper I §2, Lemmas 2–5). `Chain.count`: n triples c ↦ aᵢ ↦ aᵢ₊₁ end at or above c + 2^n. `double_chain`: m triples from e above a triple c ↦ e ↦ b₀ give 2^m triples from c. `QChain.column`: n words c ↦ e ↦ dᵢ ↦ dᵢ₊₁ give `C2 n` triples from e. `quad_chain`: n triples a ↦ εᵢ ↦ εᵢ₊₁ above a word c ↦ e ↦ a ↦ ε₀ give 2^n words c ↦ e ↦ δᵢ ↦ δᵢ₊₁. So n such triples end at or above c + tower (C2 (2^n)) (`Chain.column_count`).
2. **Every admitted chart of `gainLimit`** (`gain_columns`, `gain_lower`): with v = w·u and g = t·u, the words v, q·v, q·(q·v), s·(q·(q·v)), s·(s·(…)), g·(s·…), g·(s·(s·…)) are triples from x2 through x3, x4, x5, x6, x7, x8, a point y with x8 < y < x9, and x9. Hence
   **256 ≤ x4, 2^(2^2059) ≤ x5, tower (C2 8) ≤ x6, tower (C2 16) ≤ x7, tower (C2 32) ≤ x8, tower (C2 128) ≤ x9** (each plus x0). Rows p and r are not used.
3. **Anchor 4** (`four_far`): `Triple 2 4 s → Triple 4 s t → 2^(2^2059) ≤ t`. In particular every triple from 4 through 256 ends at or above 2^(2^2059). The square bound (65536) that the earlier note expected to be the right tool is far too low.
4. **A second proof of `chart_all`** (`chart_all'`): every chart of the stem ends at 256 or above, from two column-3 words and the count. Six lines instead of the case analysis.
5. **Sufficient condition** (`gain_floor`, `gain_least_of_admitted`): every admitted chart lies pointwise at or above
   `floorChart = [0, 1, 2, 4, 256, 2^(2^2059), tower (C2 8), tower (C2 16), tower (C2 32), tower (C2 128)]`
   (written there with `tower (C2 (2^k))`), and **if `floorChart` is admitted it is the least chart of `gainLimit`**.

Also in the module, found first and now superseded by 2 and 3: the column-3 chain of a chart (`gain_quads`, `gain_counts`, `four_ge`, `four_orbit_ge`), which gives only 2^2048 at x5.

## Not proved

**Residual 2 is open in both directions.** No least chart of `gainLimit` and no pair of incomparable minimal charts.

Whether `floorChart` is admitted is open. It asks for four things at once:
- (U1) a word 4 ↦ 256 ↦ 2^(2^2059). [source, not proved there] Dougherty II §8 says that if his irregular construction is optimal then j(11)(γ₄) = γ at index 2^(2^2059); with q = (12th)·(12th) that is exactly a triple 4 ↦ 256 ↦ 2^(2^2059). So the lower bound 3 is equal to his expected value. He proves the analogous statement only one level down (his Conjecture 8.1 for n ≤ 1) and says the method does not generalize.
- (U2) the same word continuing to tower (C2 8);
- (U3) words r and s through tower (C2 16) and tower (C2 32);
- (U4) a triple tower (C2 8) ↦ tower (C2 32) ↦ tower (C2 128).

If some Ui fails, a least chart may still exist above the floor, or may not. Nothing here decides that.

## Why it stopped here [hand]

- The lower side is now as far as this method goes. The next column of Dougherty's construction would need a word 1 ↦ 2 ↦ 4 ↦ 256, and none exists: by `orbit_pull` every five-point orbit lies pointwise at or above the generator orbit, so no word has orbit 0, 1, 2, 4, 256 (the fifth point is at least the fourth generator iterate, which is above 256 by `eighth`).
- The upper side has no usable words. For any word v with 2 ↦ 4 the orbit chart `[0,1,2,v2,v²2,v³2,v⁴2,v⁵2,v⁶2,v⁸2]` is admitted (q = v·v, s = v·(v·(v·v)), the stride-two rows by composites). But v⁴2 is the fifth point of an orbit, so its x6 is at or above the fourth generator iterate, far above tower (C2 8). Any q = v·v′ with v(256) least has the same defect. A word reaching the floor at x6 is not of that form.
- The exact values needed are critical points at indices 2^(2^2059) and beyond. No table reaches them, and the source has only conjectures there. Settling (U1) alone is a new case of Dougherty's open column-3/column-4 optimality.
- So the earlier judgement "stalled" stands, for a sharper reason: Residual 2 with the floor chart is a strengthening of an open conjecture in the source, not a finite leftover.

## What this changes

- Residual 2, first coordinate: every chart has x5 ≥ 2^(2^2059) [Lean]; a chart attaining it needs (U1).
- WITNESSES (F) on `middle` (not taken here): its orbits 4, 256, r, p have r ≥ 2^(2^2059) by `four_far`. The "exact least end" it needs is the same open value.
- A cheap next step if the lane is resumed: the same floor for every tape `stem ++ U` with U linked (the first five addresses already follow from `stem_quads`); and stating (U1)–(U4) as Lean propositions with `floorChart` admitted ⟺ their conjunction given `Triple 2 4 256`.

## Verification

`check.log`: `lean RoadMixedMinimaResidualColumns.lean` from `projects/logic-unity/lean`, toolchain 4.32.0-rc1, the lanes' LEAN_PATH read through `/srv/vault` (`check.sh`). Exit 0, no errors, no warnings, about 9 s. All 16 printed axiom lists are `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`, no raised heartbeats. Not lake-built: this account cannot write to the repository. After filing, run `lake build LogicUnity.CrossRepo.RoadMixedMinimaResidualColumns`. No existing file edited, no A-R number taken, no commit.

Sources read: Dougherty, *Critical points in an algebra of elementary embeddings* (arXiv math/9205202), §2 and §4; *…, II* (arXiv math/9503204), §6–§8. Text copies were in `/tmp/fable-mm/papers/` on this machine (not kept in the vault).

Other files here: `WORKING.md` (log, including the corrected first attempt), `work/` (probe files, earlier check logs, `Columns-v1-column3-only.lean`).
