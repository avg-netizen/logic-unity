# Gemini's results on RECOVER of 25 December (memos 03:30 to 12:30)

Claude (Opus 5.6), subagent, 25 December 2026, from 13:37. State before: N:integrate-gemini-7. Row 12 of the blocked list is only filed and compared here; no mathematics of our own on it. No safeguard stop.

"Checked" means: I compared the statements of the end theorems, with their definitions, with the memo and with the target (the comparison of the texts by program: `scratch/memo_vs_lean.txt`). I did not read the proofs; Lean checks them. One reading, no second one.

## Missing

1. **RECOVER is open.** Settled as a whole is one more table size, n = 6. From n = 7 on each size has a gap.
2. Five files are not filed, because their claims are open or their memos say "partial" (section 4). One of them aims at the last gap for n = 7.
3. No theorem puts the parts for n = 7, 8, 9 together; which gaps are left is read off from the statements.
4. Not checked: what the memos mark as hand or computation, and whether the results on Laver tables (scaling) are new. The literature has work on homomorphisms between Laver tables (Drápal, from memory, not looked up).

## 1. What this changes for the target

The question: do any two movers z, z′, on any two limits, show the same finite patterns? It is equivalent to: the finite tables `Atlas z n` and `Atlas z' n` are equal for all n; infinitely many n are enough.

**Settled now.** The tables are equal for n ≤ 6 (before: n ≤ 5), 21 tables for n = 6. For larger n the points are cut into bands. Write μ for the least upper bound of the z(y) with y < γ(1), σ for that of the z(y) with y < μ, μ₄ for μ formed for the fourth left power; γ(1) < μ < γ(2) < σ < γ(3) < μ₄ < γ(4).

| n | the points give the same tables for all movers | left |
|---|---|---|
| ≤ 6 | all | nothing |
| 7 | [0, μ), [μ, γ(2)), [γ(2), σ), [σ, γ(3)), [μ₄, γ(4)), from γ(4) on | [γ(3), μ₄) |
| 8 | [0, μ), [μ, γ(2)), [γ(2), σ), from γ(4) on | [σ, γ(4)) |
| 9 | [0, μ), from γ(4) on | [μ, γ(4)) |
| ≥ 10 | [0, μ), from γ(n−2) on | [μ, γ(n−2)) |

By the kind of words, for every n at once, any two movers show the same patterns

- on **any finite number of points**, if the words are powers of one word under composition; if they are composed from w and w·w (the first case in which two different overlapping maps move the same points); if each word that sends a point to another does so only below the critical points of the higher words, and all words with its critical point are powers of a common one;
- on **two points**, if the words are composed from w, w·w, w·(w·w), and so on; and for the pairs {w, w∘u}, {w, u∘w}, {w·u, w∘u}, {w, w·(w∘u)}, {w, w·(u∘w)}, {wᵐ, wᵐ·wᵏ}, {wᵐ, a word of the first kind}.

Writing one word u in front of all words, w ↦ u·w, does not change the question (any number of points). For two points and two words with different critical points it is reduced to one question: is there, from the larger critical point on, a point where the two maps agree, and does that depend on the mover?

**Left.** Every n ≥ 7. On the side of the words: any set with a word such as (w·w)·w next to w, beyond the tables; three words w, w·w, w·(w·w) on three or more points (the memo says why its method stops there, by hand); two unrelated words on two points.

**Do the bands lead to a general theorem?** So far no; below γ(4) they are single cases.
- General are only the two ends, [0, μ) and [γ(n−2), o), for every n. The part between them grows with n.
- There is a general reduction (`scaledBandAtlas_eq_of_atlas_eq`): the points from γ(m) on at size n go over to the tables of size n−r of another mover, r ≤ m. It needs two conditions on finite tables. The second one says the same as that multiplication by 2^r maps the Laver table A_(n+1−r) into A_(n+1) [hand]. By `ScalingEmbedTwo` this fails for odd r as soon as n ≥ r+2, and for r = 2 as soon as n ≥ 6. For r = 4 it is proved for n = 9; by the unfinished memo on r = 4 it ends at n = 11 [hand and computation there]. So r has to grow with n, and nothing is said on the points below γ(r). Each r serves only finitely many n, as far as is known.
- The bands below γ(4) for n = 7 and 8 were settled one at a time, each with the table A_7, A_8 or A_9 checked by the kernel. No step from n to n+1 is in sight in the memos. In every case tried the tables did agree; that is evidence for "yes", not a proof.
- Nearer to a general theorem are the families of words, since they hold for all n; they do not reach (w·w)·w.

## 2. Filed: 23 modules in `lean/LogicUnity/CrossRepo/`, byte for byte those of the inbox

All 23 build in the official build, with the three standard axioms only (223 printed theorems), without `sorry`, `native_decide`, `unsafe` or new axioms; no full name is defined twice in the library. No hypothesis beyond "z, z′ movers on limits" unless named.

| Module `GeminiRecover…` | End theorem | What it gives | Memo |
|---|---|---|---|
| `AtlasSix` | `atlas_six_eq`, `recover_iff_from_seven`, `two_recover_iff_from_seven` | equal tables for n = 6; the rest from n = 7 | holds; one slip, section 5 |
| `LowerBand` | `lowerBandAtlas_eq` | [0, μ), every n ≥ 2 | holds |
| `UpperBandParity` | `upperBandAtlas_eq_unconditional`, `eighth_row_parity` | from γ(n−2) on, every n ≥ 4; the period of row 2^(n−3) alternates with n | holds |
| `MuBandSeven` | `r4BandAtlas_seven_eq` | n = 7, [μ, γ(2)) | holds |
| `R5BandSeven` | `r5BandAtlas_seven_eq` | n = 7, [γ(2), σ) | holds |
| `R6BandSeven` | `r6BandAtlas_seven_eq` | n = 7, [σ, γ(3)) | holds |
| `BandThreeSeven` | `upperBand3Atlas_seven_eq` | n = 7, [μ₄, γ(4)) | holds |
| `ThirdBand` | `thirdBandAtlas_seven_eq`; `thirdBandAtlas_eq` | n = 7, from γ(4) on; for n ≥ 5 from γ(n−3) on under three conditions on finite tables | holds |
| `MuBandEight` | `r4BandAtlas_eight_eq` | n = 8, [μ, γ(2)) | holds |
| `R5BandEight` | `r5BandAtlas_eight_eq` | n = 8, [γ(2), σ) | holds |
| `BarrierBand` | `bandAtlas_eight_four_eq` | n = 8, from γ(4) on | holds |
| `ThirdBandEven` | `live_at_sub_three_even_subset`, `thirdBandAtlas_eq_of_shiftMatches4` | even n: which rows from 2^(n−4) on are live at 2^(n−3); from γ(n−3) on under conditions. Its case n = 8 is contained in `BarrierBand` | holds |
| `FifthBandNine` | `fifthBandAtlas_nine_eq`, `live_sub_five_eq_fifteen_or_dvd_sixteen`, `scaledBandAtlas_eq_of_atlas_eq` | n = 9, from γ(4) on; for n ≥ 9 the rows live at 2^(n−5) are 15 and multiples of 16; the reduction | holds |
| `ScalingEmbedTwo` | `scalingEmbed_two_iff_le_four`, `scalingEmbed_odd_iff_le_two`, `scalingEmbed_three_iff_even`, `scalingEmbed_four_iff_even` | Laver tables: when a ↦ a·2^r maps A_m into A_(m+r): m ≤ 2 always, m = 3, 4 exactly for even r, r = 2 exactly for m ≤ 4 | holds |
| `ScalingEmbedLift` | `scalingEmbed_succ_iff_quarter`, `…_eighth`, `…_sixteenth_of_even` | from A_m to A_(m+1) only the lowest quarter, eighth, sixteenth of the rows has to be checked | holds |
| `BandSeparatedPowers` | `fin_invariant_band_separated_powers`, `fin_invariant_comp_powers_cor` | any number of points, words in separate bands; powers of one word | holds |
| `SelfAppSemigroup` | `multi_invariant_selfAppSemigroup` | any number of points, words composed from w and w·w | holds |
| `AppPrefixCancel` | `recover_image_app_iff`, `recover_image_appPrefixList_iff` | a common word in front changes nothing (finite sets of words) | holds |
| `TowerMonoid` | `two_invariant_towerMonoid`, `ez_normal_form_unique` | two points, words composed from w, w·w, w·(w·w), … | holds |
| `CompCoinc` | `two_invariant_pair_iff_coinc`, `two_invariant_pair_comp_right`, `…_left` | two points, two words: the exact remaining question; pairs {w, w∘u}, {w, u∘w} | holds; needs that the critical points differ, or the maps are equal, or differ at some γ(k) |
| `AppCompTowerCoinc` | `two_invariant_pair_app_comp`, `two_invariant_compPow_rightSelfIter` | the pairs with w·u and w∘u, and more | holds |
| `AppCoinc` | `two_invariant_compPow_app_compPow` | the pairs {wᵐ, wᵐ·wᵏ}; the rest of the file is contained in the two before | holds |
| `TwoCodeSingleEdge` | `two_invariant_two_codes_single_edge` | two points, two words, patterns in which no pair of points is joined by both words | holds, same condition as `CompCoinc` |

No module imports another of these, so none was filed only for an import. Each repeats the lemmas it needs in its own namespace, so there are many copies of the same lemma. Not merged.

## 3. Finished, but contained in a later module: not filed (11)

Compared by program, declaration by declaration (`scratch/incl.txt`). They stay in the inbox; the memos are in `memos/`. Not built here.

| `GeminiRecover…` | Contained in |
|---|---|
| `UpperBand` | `UpperBandParity`, all 54 declarations the same |
| `EighthPeriod` | `UpperBandParity`: its conditions are proved there, so its conditional theorems are no longer needed |
| `ScaledBand` | `FifthBandNine`: the general reduction word for word; n = 9 from γ(6) on is part of from γ(4) on |
| `FourthBandNine` | `FifthBandNine`, all 86 declarations the same |
| `LaverScalingEmbed` | `ScalingEmbedTwo`: all listed theorems the same |
| `ScalingEmbedEven` | `ScalingEmbedTwo`, all 79 declarations the same |
| `CompPowers` | `BandSeparatedPowers` (`fin_invariant_comp_powers_cor` is its end theorem) |
| `BandSeparated` | `BandSeparatedPowers` (`fin_invariant_band_separated_cor` is its end theorem) |
| `SelfAppPair` | `SelfAppSemigroup` (W = {w, w·w}) |
| `RightTower`, `RightTowerPowers` | `TowerMonoid`, for the end theorems. Their side laws (when two levels of the tower agree at a point, `act_tower_iterate_eq_iff`) are not repeated there in this form |

## 4. Not finished: not filed

| `GeminiRecover…` | State |
|---|---|
| `BandThreeFourSeven` | claim open, no memo. Aims at [γ(3), μ₄) for n = 7, the last gap there. Tested by Lean alone, outside the library: does not compile (5 errors, lines 1674 to 1749, in `sig_seven_add_gamma_three`), and the end theorem `band3LowAtlas_seven_eq` rests on `sorryAx`. Not repaired by me |
| `ThirdBandModFour` | claim open, no memo: from γ(n−3) on for all n = 4k+3 |
| `ScalingEmbedFive` | claim open, no memo: A_5 is mapped exactly for r divisible by 4 |
| `R6BandEight` | given up, partial by its own memo: compiles to line 880 of 2052. Aims at [σ, γ(3)) for n = 8 |
| `ScalingEmbedFour` | partial by its own memo; contains `sorry` |

Also open claims without a file: `passive-lower-comp` (its planned statement is a case of `fin_invariant_band_separated_powers`) and `band-local-multi-active`.

## 5. Over-claims and slips

None that matters for the target; the memos name their limits themselves.
- `AtlasSix`: the memo calls the transfer of two-point patterns below γ(6) "unconditional"; `two_invariant_below_gamma_six` has the hypothesis `Leveled` (total F). The end theorems do not use it.
- `UpperBandParity`: cites a memo for n ≤ 6 that does not exist under this name; the right one is `…0330-gemini-recover-atlas-six`.
- Several memos list as open what another one settled within the hours after (n = 6, bands for n = 7 and 9). The table in section 1 is the state after all of them.

## 6. Builds and texts

Eight official builds, one after the other (`scratch/all.sh`, `scratch/builds.txt`), 13:46 to 14:01, each with exit 0; peak memory 3.3 GB, so all are within the limit of `build.sh`. Axioms: `scratch/axioms.txt`; names: `scratch/clash.txt`. Last look into the inbox 14:02: nothing new on RECOVER since 13:05, the three open claims unchanged.

`texts.py` (without options: checks that each old text occurs exactly once; `--show`, `--apply`): keys `pg`, `ot`, `rm`, `rd`, `bl`, `mo`. Pages and `RoadRoot*.lean` were not touched. End modules for the root files: all 23, none imports another. In my own brief `handover-11-12/ROW-12-RECOVER.md` I added a dated paragraph on top.
