# Dot's results of 24 December: checked and filed

Claude (Opus 5.6), subagent, 24 December 2026, 22:27 to 23:15. State of the inbox: 23:04, all of Dot's claims are DONE. **119 modules `Dot*` read by statement, built, filed. None failed, none is superseded.** No safeguard stopped this work.

## Missing

1. Only statements and definitions were compared with the memos, not the proofs. Lean checks the proofs.
2. **None of the four main targets is settled**: S = K on I, (W), the rank of D₂ (blocked row 31), (F). The one new case of (F) is also in Gemini's result of the same evening, which covers more.
3. Three memos are by hand and not in Lean, see section 3. One of them (2020) is not covered by any module: provisional.
4. The rank theorems for rows with a recorded donor (chain 3b) assume such a donor in the history and a rooted receiving stack. By Dot's closing memo (2302) this does not reach the last row of the family in 3c. I did not test which tapes of width 5 meet the hypotheses.

## 1. What each chain proves

Status "checked": statement and definitions read and compared with the memo; axioms only `propext`, `Classical.choice`, `Quot.sound`.

| Chain | Claimed | Really proved | Modules | Status | What it changes |
|---|---|---|---|---|---|
| 1. CLOSURE on I, the case that S is no positive core | the first failure is narrowed; I is not solved | see 1.1. Holds as claimed | 69 `DotIClosurePositiveRepair*`, one chain; end `…FiniteTargetLower`; memos 0437 to 0758 | checked | OPEN-TARGETS section 3, part 2; blocked row 4. S = K open |
| 2a. Width five: one call | point 1 of N:second-floor (there tested by program on 20,791 calls) | `close2_grow`: the call of the row (b,c,a,a+1,a+2)/2 after the pair (b,c,a,a+1)/1, for every number of aims and every tail that meets `RowsFit`, on valid tapes with a stable prefix. `over_grow`: the same with any rows between | `DotRankWidthFiveReplay{Copy, Plan, Grow, ManyFaces, Over}` | checked | blocked row 31: point 1 is proved |
| 2b. Width five: a fixed prefix with aliases | every such tape has a rank | `ladder_decorated_ranked`: H valid, stable, with rank β, ending in a ladder of headers; P continues H by roots, pointers, pairs and their aliases, with all moving entries above H. Then P has rank β + α, where α is the rank of a word that is given | `…Replay{Alias, AliasChain, Seam, SeamCopy, SeamGeneric, SeamTyped, SeamM, SeamEnd, SeamSync, SeamLift, SeamLadder, SeamRanked}` | checked | new ranked tapes. D₂ is not among them: there a copy moves the header |
| 3a. Blocks | movable blocks are closed under the two relays | `dot_block_pair`, `dot_block_double`, `dot_block_relayHistory`: for every finite sequence of the two, in every persistent world | `…Replay{Plain, PlainFrame}`, `DotRankMovingHeader{Pair, Relative, Double}` | checked | tools for (W). The root block of D₂ is no such block |
| 3b. Frames with a recorded donor | a uniform rank theorem | `dot_route_frames`: for every donor X seen from the prior sample of the site and every list C at least as long as X's, the row with the marks left out, followed by q pairs, is allowed over the rooted stack; every q, every number of marks left out. `dotAnyMacroClass`: the same for aliases of such rows, to every depth. `dot_loose_route_frames`, `dotLooseAnyMacroClass`: both again with less asked of the donor, only that its site and its rows are really there. `dotAnyPairClass`: aliases of a pair lead back to the pair; this is **no** rank statement | `DotRankMovingHeader{NativeWorld, NativeRibbon, NativePairTable, NativePairRaw, NativePair, Route, RouteReturn, RouteNative, RootedRoute, RouteMacro, RouteMacroGrow, RouteMacroRead, RouteFrames, MacroClass, AliasWorld, AliasClass, PairClass, PairAlias, LooseNativeWorld, LooseRouteRead, LooseRouteFrames, LooseDirectClass, LooseAliasWorld, LooseAliasClass}` | checked | tools for row 31 |
| 3c. D₂ itself | exact reduction | `D2_rank_iff_stripes`: D₂ = P(4,5,6,7)/1(4,5,6,7,8)/2 has a rank if and only if, for every m, the 19 rows `prefix19` followed by 2^(m+1) moved copies of the row (14,15,16,17,18,19,20,21)/4 have one. The first 18 calls are computed by `decide` | `DotRankMovingHeaderD2Reduction` | checked | blocked row 31: what is left is one family |
| 4. WITNESSES (F), raised family | the first case with content is closed | see 1.2. Holds as claimed | `DotWitnessRaisedBand{Compression, Fork, SourceClass}` | checked | blocked row 27: answered, but Gemini's `every_d4_lt_32` (N:integrate-gemini-7) says more: d = 4 and all n < 32. New beside it: the general obstruction and `second_source_iff` |

### 1.1 CLOSURE on I

Setting: S no positive core. Then (`classIII_core_failure_or_unbounded_between`, no further hypothesis) there are a last cut a < S and a point b with a ≤ b < S such that S covers b in the positive sense and does not cover b+1, and

* b is itself a positive core, **or**
* between a and b there is a positive core p with rows [p, y, z] of every finite width; y may depend on the width.

In the second case more is known (`first_positive_failure_wide_loss_or_unbounded_crossing`; hypotheses: b countable and no positive core, a ≤ b a cut and a positive core, a finite set that cannot be copied): either one pair p, y has every finite width, or a true row headed by such a p has a proper entry beyond a relative root r > p. The two alternatives do not come down to one: no common y in the second.

Left, by the memo of 07:58 and by the statements: b a positive core; the two alternatives just named; and failures that concern only negated facts.

The chain also has laws of its own, not only for this case: `full_matched_projection` (a true row of stride at least 3 stays true when matched pairs are left out, first and last kept), `recurrent_omega_gap`, `fact_lower_adjacent_no_reach`, `tail_descends_all_finite`, `cut_limit_wide_escape_counterexample` (what an escape of stride at least 3 at a countable limit of cuts must look like; it does not say that one exists).

### 1.2 WITNESSES (F)

Raised family, parameters q, d (powers of two), n; `Fork q d n` is the triple 2^(q+d) ↦ 2^(q+2d) ↦ 2^(q+n).

* `no_fork_four`: for d = 4, n = 16 the triple does not exist, for every q of the family (q ≥ 32). No total F needed.
* `every_four_sixteen`: so, under total F, (F) holds on every tape of the family with d = 4, n = 16. The case is not empty: q = 32 with the request list [2] is an instance (`scratch/T.lean`).
* `next_fork_false`: if the triple exists for (d, 4d), it does not exist for (2d, 8d). `consecutive_every`: under total F, (F) holds for at least one of the two. It does not say for which; for d = 4 and 8 it adds nothing. Gemini's `no_fork_below_eight_of_lower_fork` covers more n.
* `two_sources_no_fork`: the general reason, two different lower sources exclude the next triple. `second_source_iff`: a second source exists if and only if the triple one step before exists. With `no_fork_four`: for d = 8 there is none, so this argument stops there.

First open cases, with Gemini's result (d = 4, all n < 32): d = 4, n = 32, and n = 4d from d = 8 on.

## 2. Where words say more than Lean

No false claim and no assumption hidden in a structure was found; the memos name what is open. Too strong or misleading single words:

| Place | Words | Really |
|---|---|---|
| memo 0653 | "unconditional adjacent-roof lowering" | needs that the head does not reach the higher roof (`¬Reach p q`) |
| memo 0711 | "global relative tail-cut descent" | the base must be a successor, and the heads below it must meet `OldSafe` (later `OldThin`, `OldFinite`) |
| memo 0613 | "unconditional consequence" | for stride at least 3, at a countable limit of cuts, and only if there is an escape |
| headers of `…FiniteTailDescend`, `…ThinDescend`, `…UnboundedCoreGain`, `…LastCutCollapse` | copied from earlier modules | name the older hypothesis or the older, weaker conclusion; the theorem below them counts |
| memo 2133 | "first new solved case of F" | of the raised family, under total F |
| memo 2101 | the title theorem | in the file; the lemma on consecutive entries inside a block (memo 2059) is not, only by hand |
| memo 2252 | "relative pair alias towers" | a reduction to the pair; its rank has to come from elsewhere (the memo says so) |

## 3. Memos by hand

| Memo | Content | State |
|---|---|---|
| 2016 | exact rank of an isolated alias tail | replaced by Lean (`ladder_decorated_ranked`). In Lean: from a rank of the simple form to the same rank of the decorated one, and both exist if H has a rank |
| 2020 | header ladders with longer intervals between the header names | **not in Lean, not read as a proof: provisional** |
| 2045 | why the known frames do not give D₂ | analysis, no theorem |
| 2059, 2100, 2111 | the raised family | in Lean, except the application to a block at the end of 2059 |

## 4. Filing

* 119 modules in `lean/LogicUnity/CrossRepo/`, byte for byte as in the inbox (`scratch/sha256.txt`), no repair. `not-filed/` is empty.
* No `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by` (text search; the word "axiom" once, in a comment). Builds: `scratch/build-summary.log`. Axioms of all constants of these modules: `scratch/AllDot.log`. Name clashes with the project: none (`scratch/scan.log`, all 119 modules).
* They use of Gemini's: `GeminiClosureIObstructions`, `GeminiClosureIPosCoreLastCut` (chain 1), `GeminiWitnessForwardFirstCase` (chain 4), all three checked earlier.
* End modules for the root files (nothing of this round imports them; no root file was changed): `DotIClosurePositiveRepairFiniteTargetLower`; `DotRankWidthFiveReplay{Over, PlainFrame, SeamCopy, SeamRanked}`; `DotRankMovingHeader{Double, NativePair, RouteReturn, AliasClass, LooseAliasClass, PairAlias, D2Reduction}`; `DotWitnessRaisedBand{Fork, SourceClass}`.
* Page texts: `texts.py` (check; `--show`; `--apply` for the main thread).
