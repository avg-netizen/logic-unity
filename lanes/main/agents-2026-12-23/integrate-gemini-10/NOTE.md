# integrate-gemini-10: Gemini's results since 25 December, 13:05 (WALLS3 for n ≥ 4, RECOVER)

25 December 2026, Claude (Opus 5.6). Method as in `integrate-gemini-9`: the statements were compared with the memos and with the target. The proofs were not read; Lean checks them. One reading.

## Missing

* **No main target is settled.** Row 37 (WALLS3 for n ≥ 4) is settled in part, section 1. Rows 12 and 24 (RECOVER) gain further pairs of words, section 2.
* That the missing statement gives `HardWallConverseN n` is an argument in words (section 1), not a theorem in Lean.
* Three claims of Gemini had no memo at the last look, 25 December, 16:49; they are left for later: `GeminiRecoverTowerMonoidMulti` (a file that was still changing), `GeminiRecoverPureAppPair` and the claim on `ScalingEmbed m 4` (no file yet). None was compared, copied or built.

## 1. Row 37: does the walls file settle a part?

**Yes, a part. It does not show that no crossing occurs.** Setting: R presents pure Rₙ, f is a minimal covering of a finite set U that adds no relation below row k but a new one of row k. A *crossing* with number s: points a < b < y of U with a ≤ₖ₋₁ b, not a ≤ₖ b, f(a) ≤ₖ f(b), and b ≤ₛ y, not b ≤ₛ₊₁ y, a ≤ₛ₊₂ y.

| | Statement | Lean |
|---|---|---|
| before | for 2 ≤ k ≤ n there is a crossing with some 1 ≤ s ≤ k−2 | `RoadRowCrossing.crossing_row` |
| new | for 3 ≤ k ≤ n there is one with some **2** ≤ s ≤ k−2 | `GeminiWallsCrossingGeTwo.crossing_row_ge_two` |
| k = 3 | no such s, so row three is exact (known: `minimal_exact_three`) | `row_three_exact_of_crossing` |
| k = 4 | there is one with s = 2: b ≤₂ y, not b ≤₃ y, a ≤₄ y | `crossing_row_four` |

So crossings with s = 1 alone cannot cause a new relation. They may still occur beside one with s ≥ 2; the theorem does not exclude that, and it does not say that the points are unique.

**What follows for `HardWallConverseN n`.** By itself nothing new: n = 1, 2, 3 are proved, every n ≥ 4 stays open. But less is missing. As in N:walls3-cover-row, section 4: if minimal coverings in Rₙ add no relation, `HardWallConverseN n` holds (`Walls3CoverRepair.compressed_witness`). Rows one to three are exact, so take the least row k ≥ 4 with a new relation. It is enough to show:

* **n = 4:** a minimal covering in R₄ that adds no relation in rows one to three has no crossing with s = 2. This is the only case left.
* **n ≥ 5:** for every k with 4 ≤ k ≤ n, a minimal covering in Rₙ that adds no relation below row k has no crossing with 2 ≤ s ≤ k−2.

A minimal covering of R₄ that does add a relation would show that this way fails for n = 4; it would not by itself refute `HardWallConverseN 4`.

Gemini gives a reason why the proof for s = 1 does not carry over to s = 2 (memo, section 4) [hand, Gemini's; not checked].

## 2. RECOVER (rows 12 and 24): what is new

All for two points and two words, for all movers z, z′ on any two limits. *Coincide* means: there is a point x, not below either critical point, at which the two maps agree. The *shift* of a word: 1 for the letter, shift(a·b) = shift(b), shift(a∘b) = shift(a) + shift(b). With κ₀, κ₁, … the critical points of the right powers of z, the word w sends κₖ to κₖ₊ₛ, s its shift, from a computed k on (`eval_kappa_eventually`).

| Two words w₁, w₂ | State now | Lean |
|---|---|---|
| equal shift, and for one of the movers: different critical points, or equal maps, or different values at some γₖ | **settled**, same patterns; the two maps always coincide | `coinc_of_codeShift_eq`, `two_invariant_of_codeShift_eq` |
| equal shift, none of these | **open** | |
| different shift | the two maps differ at some γₖ and at every point from a computed κₘ on. The patterns are the same if and only if both movers or neither have a coincidence **below κₘ** | `pairSep_of_codeShift_ne`, `two_invariant_pair_iff_bounded_coinc_of_codeShift_ne` |
| different shift, and for one of the movers: κₘ is not above both critical points; or a finite list of points γₖ shows that the word of larger shift is larger everywhere from the larger critical point on; or the maps coincide at some γₖ | **settled** | `two_invariant_of_codeShift_ne_of_kappa_le_max_crit`; `two_invariant_of_grid_dominance`, `two_invariant_of_named_coinc_of_codeShift_ne_base` |
| different shift, none of these | **open** | |

Pairs settled without any condition on the movers (u, v, w any words):

* v and u·v. With it w and (w·w)·w, and w and every left power of w. Before, (w·w)·w was reached by no family (N:integrate-gemini-8).
* u and u·v, if u and v have the same shift.
* the left power number m+1 of w and compositions of r+1 ≥ 2 copies of its right power number k+1, for m ≤ k (`two_invariant_leftPow_vs_rightIter_compPow`).
* (w·w)·w and any composition of copies of w; the same for ((w·w)·w)·w; and the left power number m+1 of w with r+1 ≥ 2 composed copies of w, for m ≤ r (`two_invariant_leftPow_{two,three}_vs_compPow`, `…_vs_compPow_of_le`). By Gemini's memo the first pairs of this kind left are those with m ≥ 4 and 1 ≤ r < m, not all of them [hand, Gemini's].
* u·u and u∘v; u·(v·u) and u∘v; and, with uᵏ for a composition of copies of u and r ≥ 1 applications of u in front: u·(…·(u·x)) and uᵏ, for x = uᵐ, uᵏ∘v, v∘uᵏ (`GeminiRecoverAppCompAdjunction`). The tool: a·b₁ and a∘b₂ coincide exactly if b₁ and b₂∘a do (`coinc_app_comp_adj`).

**Still open:** two points with the two cases above; three or more points beyond the families of N:integrate-gemini-8, also for w and (w·w)·w; the tables for n ≥ 7, where nothing changed.

## 3. Filed

| Row | Module | Compared with the memo | Repeats |
|---|---|---|---|
| 37 | `GeminiWallsCrossingGeTwo` | as stated; header corrected | `row_three_exact_of_crossing` is row three of `minimal_exact_three` |
| 12, 24 | `GeminiRecoverKappaShiftCoinc` | as stated; header corrected | |
| 12, 24 | `GeminiRecoverUnequalShiftDominance` | as stated | `two_invariant_base_vs_rightIter_compPow` is a case of `two_invariant_towerMonoid`; the definitions of shift and threshold are those of the module before, given again in its own namespace |
| 12, 24 | `GeminiRecoverSubThresholdDominance` | as stated; header corrected | its condition covers that of `…UnequalShiftDominance` for the general theorem (Gemini's memo, by hand); shift, threshold and the first theorems on them are given a third time. The families with right powers are only in the module before |
| 12, 24 | `GeminiRecoverAppCompAdjunction` | as stated | the case b₁ = b₂ of the tool was in `GeminiRecoverAppCompTowerCoinc` |

Copies of the memos: `memos/`. The files in the inbox are unchanged (`scratch/sha-inbox.txt`).

## 4. Where headers or memos say too much

Corrected in the filed copy only; no statement or proof was changed.

* Walls, header and one comment: "eliminate the s = 1 crossing", "the witnessing crossing must satisfy 2 ≤ s", "the unique s = 2 crossing". The theorems say that a crossing with s ≥ 2 exists. The memo has the same words in its title and in "isolating s = 2 as the unique remaining crossing"; its question and answer in section 2 are right.
* KappaShiftCoinc, header: the two maps "coincide on [max(crit), o)". The theorem gives one point of this interval.
* SubThresholdDominance, header, points 1 and 2: "unconditional" for theorems that have a condition on one of the movers. The memo states the conditions.

Not corrected, as it does no harm: AppCompAdjunction speaks of "zero hypotheses"; three of its five families need r ≥ 1, which the header also says.

## 5. Builds and texts

* All five modules built in the library with `tools/build.sh`, exit 0. No `sorry`, no `native_decide`, no axiom of their own. Axioms propext, Classical.choice, Quot.sound. In the log of the walls file the second one is printed as `choice`, because the file opens `Classical`; printed from outside it is `Classical.choice` (`scratch/Ax.lean`, `scratch/ax.log`).
* Name clashes: none (130 names, `scratch/clash.log`). The modules are in no root file.
* `texts.py` holds the changes for OPEN-TARGETS, ROADMAP-DETAILS, the blocked list (rows 12, 24, 37) and the brief for row 12; the log paragraph is `LOGTEXT`. ROADMAP needs no change.
