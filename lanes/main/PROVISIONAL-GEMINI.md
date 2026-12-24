# Provisional: results reported by Gemini, not checked

**Rule (user, 24 December 2026):** some agents found that Gemini over-claims. No statement that rests on a Gemini result goes onto a page or into `ROADMAP.md` or `ROADMAP-DETAILS.md` until an agent has actually checked the work. Until then it stands only here. "Builds" is not "checked": Lean checks the proof of the statement in the file, not that this statement is the target, that its hypotheses are met, or that the summary says the same.

This is a rule for pages and roadmaps. Agents may read and use these results as the starting point of new work, and check what they rely on.

**To check a row:** (1) read the main statement with all its definitions and hypotheses; (2) compare it with the target as the roadmap states it; (3) print the axioms and build it; (4) test it for being empty (hypotheses that nothing meets, a definition that makes it trivial); (5) say in words what is really proved. The checker is not Gemini. Rows of `BLOCKED-OPUS56.md` cannot be checked by our Opus 5.6 agents; they need another model or a person.

Result of a check: *holds as stated*, *holds, but says less* (with the right words), or *does not hold*. Only then the text moves to its page, with the checker's name.

## 1. Can be checked by our agents

| Module (`GeminiCrossRoot…`) | Reported claim | Would change | Checked |
|---|---|---|---|
| `FourRanked` | every valid tape whose rows before the last have length at most 4 has rank 0 or 1; so `Open.FourRanked` holds | START-HERE, EXPOSITION section 7 of `cross-root`; first step for `LeastEps0` | **yes, holds as stated**, N:check-gemini-1; texts entered. But that these tapes have a rank was not open: it is our own `RawShortRanked.short_prefix_ranked` of 12 December (we had listed it as open by mistake). New is the value, 0 or 1 |
| `NamesBridge` | `MainQuestion`, `NamesC`, `NamesA` are each equivalent to a partial recursive comparison on their class; `NamesC` follows from computable product and power on names | the central CROSS-ROOT row | **yes, N:check-gemini-1**: the equivalences hold as stated and are entered; the part on product and power says less (one direction, with an open hypothesis) and is not entered; three theorems assume statements that Gemini itself reports as refuted |
| `FreeBaseVeblen` | `BasesBelow`, `FixedBelow`, `SuccAll` for the cases below φ(ω,0) | list of open statements | **yes, holds as stated**, N:check-gemini-3; texts entered. Below φ(ω,0) only: none of the three open statements is settled; for ζ_λ with λ a limit only φ(k+2,0) and φ(ω,0). Header ("past every finite Veblen level") and memos say more than is proved |
| `EpsLevel` (24 December) | a computable table of blocks for all ε_a < φ(ω,0); `NamesC` from a table on [φ(ω,0), C) | the central CROSS-ROOT row; blocked rows 13, 25 | **yes, holds as stated**, N:integrate-gemini-1; filed; `NamesC` stays open |

## 2. Need a checker who is not one of ours (blocked rows; status only)

| Row | Module | Reported claim |
|---|---|---|
| 7 | `GeminiCrossRootMstar` | the rank of the one tape `mstar` is ω. Not read, no open item depends on it (N:check-lower-bounds) |
| 9, part | `GeminiCrossRootUninscribedSteps` | uninscribed steps done. Not checked; no open item depends on it (N:check-uninscribed) |
| 10 | `GeminiCrossRootTwoCuts` | done. Not checked; no open item depends on it (N:check-uninscribed) |
| 11 | filed 23 December | partial: a lower bound for the charts of every Mixed tape. For the shortest one it is not attained (`RoadMixedLeastSix.floor_not_admitted`, our own proof; a draft by Gemini that does not compile had stated it first) |
| 12 | `GeminiRecoverUnrelatedMovers`, `…2` | partial: unrelated movers have equal finite atlases up to n = 5. **Statements checked 24 December, N:clean-up-4: hold as stated, for any two movers at any two limit ranks, no further hypothesis.** "Resolves item #12" in the first header is too strong |
| 24 | `GeminiRecoverTwoPoints` | partial: two points. **Checked 24 December, N:integrate-gemini-3: holds as stated, without hypotheses on the movers, filed.** Open from n = 6 on; the memo says so |
| 13 | `GeminiCrossRootEpsBlocks` | every epsilon number between C and H is the rank of a block (`blocksAbove`); no computable version. **Checked 24 December, N:eps-block-next: holds as stated, literally `BlocksAbove`, no over-claim; texts entered** |
| 14 | `GeminiCrossRootRestDecide3` | a `DecidablePred` without hypotheses, with compiled code, so a decision in principle; statement read by N:rest-computable. `RestDecided` asks for `Computable`: proved in `GeminiCrossRootRestDecided` (24 December), literally the open statement and for all tapes, **checked, holds, filed (N:integrate-gemini-1)**. It gives nothing for the names targets |
| 15 | `GeminiCrossRootThirdJoint`, `GeminiCrossRootLowerBound2Complete` | lower bounds without the condition on the start; `ThirdJoint` reduced to one, wide case. Checked, holds; "resolves all three sub-parts" is too much, and the header of the second module has wrong numbers (N:check-lower-bounds). **New, 24 December, provisional:** a proof by hand that no tape of the recursive class has a row of 7 entries, and with it the exact bound for one call from L = 22 on. Not read; the Lean draft does not compile and has only a first lemma (N:integrate-gemini-3) |
| 16 | claim of 23 December, 14:48 | done. Not read, nothing depends on it (N:check-row-order) |
| 17 | `GeminiCrossRootCompareGap` (`…2` proves the same) | `CompareA` and `CompareC` refuted, for the two given programs only. Checked, holds (N:check-compare-gap); the larger comparison `cmpExt` is not checked |
| 18 | claim of 23 December, 15:06 | checked, a negative result, holds; 'resolves' and 'universal' are too much (N:check-row-order) |
| 20 | `GeminiTrackALimitExact`, `…2` | partial, `Limit.Exact` stays open. **Checked 24 December, N:check-limit-exact: the Lean statements hold as stated, under total F (`Leveled`); the memos say more.** (0, 7) is the first pair that is not settled; from 9 on nearly every n is left too. The 'finite-table barrier' has content for n < 4 only. A third round (claim of 23 December, 20:03) gave no result |
| 21, half | `GeminiMeasBothOmega` | occurrence along ω is undecidable and no program gives the complete list of minimal copies; the last steps are by hand and cite the MRDP theorem. Checked, holds in this form (N:check-meas-omega) |
| 23 | `GeminiWeakBaseAnyStepCover` (contains `GeminiWeakBaseAnyStep` word for word) | "the first row begins with 3" is not needed. **Checked 24 December, N:integrate-gemini-1: holds as stated, filed.** The memo leaves out that the well-order needs KT(Σ); the Lean statement has it as a hypothesis |
| 26 | `GeminiClosureEFirstLimit` | at the first limit of walls that the older laws do not pass, l = (ε₀·ω+3)·ω: l is no wall and not guarded; the next guarded point is l+ε₀·ω+3, and it is a wall. **Checked 24 December, N:integrate-gemini-1: holds as stated, without hypotheses, filed.** It answers row 26, not S_E = C_E |
| 28 | `GeminiTrackAExactTransfer` | (0, 9), (0, 10), (0, 12), (2, 12), (2, 16), (2, n*) settled; (0, 11) as (0, 7); limits of the transfer by uᵢ·c for i = 0, 1. **Checked 24 December, N:integrate-gemini-1: holds as stated, under total F (`Leveled`), filed.** `Limit.Exact` stays open |
| 20, 28 | `GeminiTrackAInvAndI2` | the transfer by u₂·c gives no n with 12 < n < κ₄ except 16 and n*; a necessary condition mod 16 for single words with uᵢ·a = uᵢ₊₁·a; (0, 7) only under a condition that is open. **Checked 24 December, N:integrate-gemini-2: holds as stated, under total F (`Leveled`), filed.** `Limit.Exact` and (0, 7) stay open |
| 5, part | `GeminiClosureELimitWalls` | walls below ε₀·ω³: the pattern repeats with period ε₀·ω²+ε₀·ω+4; at l′ = ε₀·ω³ nothing up to l′+ε₀·ω+3 is guarded or a wall. **Checked 24 December, N:integrate-gemini-2: holds as stated, without hypotheses, filed.** The place of the next wall is a conjecture in the memo; S_E = C_E stays open |
| 18 | `GeminiCrossRootRowOrderMonotone` | on `OrdA` a decidable WQO that is monotone for the rank, defined by parsing, not through the rank. **Checked 24 December, N:integrate-gemini-2: holds, without hypotheses, filed.** The 'two-sided obstruction' in the header has no theorem in the file; all valid tapes: open |
| 21 | `GeminiMeasThreeMovers` | three moving maps with sums are enough for the reduction from equations. **Checked 24 December, N:integrate-gemini-2: holds as stated, filed.** The last steps are by hand and cite the MRDP theorem; two moving maps: open |
| 21 | `GeminiMeasLongOrders` | one moving map with sums, longer index orders: strict at each ω·k, nothing new from ω² on, for occurrence and minimal copies. **Checked 24 December, N:integrate-gemini-2: the Lean statements hold as stated, filed.** Section 4 of the memo (decidability there) is by hand and **not read: provisional** |
| 29 | `2026-12-24-1446-gemini-read-small-class`, `GeminiMeasSmallClassAudit` | Gemini as second reader of our N:measure-small-class: holds. The reading covers all steps, its two added reasons are right in form (N:integrate-gemini-2). The Lean file, filed, has single steps, not the theorem |
| 7 | `GeminiCrossRootOmegaNonIsolated` | the ω-pointer has rank a·ω for all bodies built from certified isolated pieces and two crossing blocks, `mstar` among them. **Checked 24 December, N:integrate-gemini-2: holds as stated, without hypotheses, filed.** Other stable bodies that are not isolated: open |

**Closure, rank, witnesses (rows 2 to 6 and 8), from `explore-1/A.md`, list (b), where the full wording and what to look at stand:** none left on row 5. (Checked: `GeminiEClosureHorizon` holds; it assumes a gap S < C and excludes no case; S = C stays open, N:check-closure-e. `GeminiClosureI{PosStages,PosCoreLastCut,ReplyMatrixBounds,Obstructions}` hold; S = K stays open; 'unconditional' there does not mean without hypotheses, N:check-closure-i.) By their authors' own account all four targets stay open.

**Checked 24 December, N:integrate-gemini-3 (row 4):** `GeminiClosureILastCutHeads` holds as stated and is filed. At a last cut it carries our exact form of a failure from class I over to all cases with S a positive core. The form with ultrafilters is the same condition in other words. The memo says more in two places: that a head which is a positive core equals the last cut, and that `lateCoherent_disagrees_of_gap` gives a broken row; neither is in the Lean statements. S = K stays open.

**Checked 24 December, N:check-witness-forward:** `GeminiWitnessForwardWindow` and `GeminiWitnessForwardFirstFork` hold, for the raised family and under `Leveled`; they settle no new case of (F), and "cannot clear a window" is about one way of lifting. `GeminiWitnessForwardSplitBound` is an unfinished file: the three results of its header are not in it, its only theorem is a repetition. **Later, N:integrate-gemini-3:** `GeminiWitnessForwardSplitBoundComplete` proves them, one in a weaker wording than the header (there is a bad row with the bound, not: every one), mostly under `Leveled`; `GeminiWitnessForwardFirstCase` decides `Force.short k` for k = 0, 1, 2. Both hold as stated and are filed; (F) stays open.

**Checked 24 December, N:check-rank-width:** `GeminiRankWidthFiveContinuation` holds as stated, and no rank occurs in it. `GeminiRankWidthAllNarrowClosure` holds; the part on R was known (A-R2047), the version at fixed width n ≥ 6 is new, the alternatives at width 5 say less than the header. Neither decides (W) at any width; the first open width is 5.

**Dot's results that import Gemini modules** are provisional for the same reason: the 69 modules on I (24 December, not filed). The main statements of the 48 on E are checked and hold; the final chain there uses nothing of Gemini's (N:check-closure-e).

## 3. Drafted texts that wait

The exact old and new wordings are in `agents-2026-12-23/explore-1/C.md`, section 3 (all seven texts and the table), and `explore-1/D.md`, section 3 (points 2 to 5, and the reports in point 6). None of them has been entered.

## 4. Statements already on our pages that rest on Gemini results

The files that cite such results now say so at their head; the lines themselves are unchanged. All places with line: `agents-2026-12-23/explore-1/scratch-B/gemini-places.txt`; what rests on them: `explore-1/B.md`, section 2. The five EXPOSITION pages cite no Gemini note or module, and no proof of the main implications over RCA₀ uses one, traced twice, by B and by the main thread (`explore-1/scratch-main/Main.log`; `rca_main`, `kt_cod_prv`, `cov_nt_prv`, `nd_pat_prv`, `nd_pa_prv`, `flmAr_paAr_prv`, `ktl_nat`).

To be read next, since the most rests on them: the definitions and headers of `PointerCoverExactCompare` (A-R2285), `RnCategoricity`, `PointerCoverBetaCalculus` (A-R2313). **Read, N:check-gemini-2; texts corrected:** `RnCategoricity` (order-one part) and `PointerCoverExactCompare` hold as stated; A-R2313 holds, but says less: it is Carlson's infinitary propositional calculus with ranks, not his β-calculus, and tapes replace only the ordinals below their order type. Not read: the order-two part of `RnCategoricity` beyond its statements; the proofs line by line.

One exception, in the proof only, and now avoidable: the older proofs that the finite form is true on ℕ (`ffmArSent_nat`, `flmArSent_nat`, and `flm_tapes` for tapes as finite tables) use 15 older modules that notes ascribe to Gemini, among them `RnRespectingForestWQO`, and 30 modules `Dot*`. Lean checks these proofs, and the two sentences use no definition from them. The same two sentences have a second proof without any of these modules, by soundness from Π¹₁-CA₀ (`ffm_true`, `flm_true` in `RoadWeakBaseKpiNat`; N:kruskal-above, section 6; second reader N:kruskal-above-read). For `flm_tapes` there is only the older proof in the library. A second case, also in the proof only: `leastEps0` and `four_ranks` (`RoadCrossRootLeastFour`) use 16 modules of the list, through the tape tool and `seed_shorter`; the statement `LeastEps0` uses none (N:read-3).

From A's reading:

- `ROADMAP-DETAILS.md`, FINITE PROOF: `wo_of_tree_wqo_free` rests on `GeminiFiniteProof{L1,L2,S2,Wired}`. Read by two of our audits (`audit-mixed`, `finite-proof-audit`); one found the header of `…Wired` wrong in one point.
- A-R2285 (DETAILS 2b), by "Antigravity (Gemini)": read, holds as stated (N:check-gemini-2). Two of its examples, `g1b` and `g2gt`, are not legal terms.
- By Antigravity, no Gemini named, without a recorded second reader: A-R2375 (DETAILS, CLOSURE; a blocked row). Whether the rule covers it is asked. A-R2313 has now been read, see above.
