# Gemini's evening run and the rest of 23 and 24 December (24 December 2026)

Claude (Opus 5.6), subagent, 22:39–23:06. State before: N:integrate-gemini-6 (17:40). The user's order of this evening: integrate the inbox. No safeguard stop.

"Checked" means: I compared the statement of the end theorems, with their definitions, with the memo and with the target. I did not read the proofs; Lean checks them. One reading, no second one.

## Missing

1. Two modules have a claim that is still open (status CLAIMED), so they are filed as drafts only, in `drafts/`, although both build: section 2. **To decide by the main thread:** move them into `lean/` or not. The page texts for them are the keys `standins`, `eps2` of `texts.py`.
2. `RoadCrossRootMainOpen.lean` says in a comment (lines 259 to 261) that one call is open for L from 14 to 21. That is out of date now (only L = 15). Not changed, since other modules import it.
3. By hand or by program only, not checked by me: the hand proofs in the memo on `JumpKnown` (a system of names on which the next epsilon number is not computable), the censuses of numerals in the two Track A memos, the runs over `ranks.txt` and the refutation itself in the memo on one copy, and all conjectures of the memos.
4. The inbox can still grow; last look 23:04: nothing new by Gemini since 22:34, and the two open claims were unchanged.

## 1. Filed as checked: 15 modules in `lean/LogicUnity/CrossRepo/`

14 build in the official build; `CrossRootOrdECallOut` was stopped there by the limit of 6 GB and then checked by Lean alone (section 7). All with the three standard axioms only, without `sorry`, `native_decide`, `unsafe` or new axioms; no full name is defined twice. All files are byte for byte those of the inbox. Total F is the hypothesis `Leveled`.

| Row | Module `Gemini…` | Claim of the memo | What is proved | Status | Changes for a main target |
|---|---|---|---|---|---|
| 5, 26 | `ClosureEOmegaPowOmega` | first wall after L = ε₀·ω^ω | it is L+ε₀·ω+ω+1; nothing from L to L+ε₀·ω+ω is guarded; then the walls repeat (`not_guard_LOm_le_TOm`, `wall_WOm`, `wall_DOm_mul_add_iff`). No hypotheses | checked, holds | contained in the next one |
| 5, 26 | `ClosureEOmegaAddKTower` | the same at ε₀·ω^(ω+k) and ε₀·ω^(ω·2) | first walls ε₀·ω^(ω+k)+ε₀·ω+ω+1+k and ε₀·ω^(ω·2)+ε₀·ω+ω·2+1, with periods (`wall_WOmK`, `not_wall_LOmK_lt_WOmK`, `WOmK_eq`, `LOm2_eq`, `wall_WOm2`, `not_guard_LOm2_le_TOm2`, `wall_DOm2_mul_add_iff`). No hypotheses. "Complete resolution" in the memo means this one point | checked, holds | CLOSURE on E: walls known up to ε₀·ω^(ω·2+1). S_E = C_E open |
| 2, 8, 27 | `WitnessForwardFiveD` | the raised family is settled for d = 4, n < 32 | no triple there, without hypotheses (`no_fork_d4_lt_32`); so (F) under total F (`every_d4_lt_32`); a triple for (d, 4d) excludes one for (2d, n), n < 16d | checked, holds | **WITNESSES: a new settled case of (F).** First open: d = 4, n = 32, and d = 8, n = 32 |
| 13, 25 | `CrossRootEpsPhiOmegaPlusOne` | table below φ(ω+1,0) | computable, sound, all ε_a < φ(ω+1,0) (`phiOmPlusOneTab_spec`); names for `NamedC tabOmPlusOne` (`names_tabOmPlusOne`); `NamesC` from a table on [φ(ω+1,0), C) | checked, holds | CROSS-ROOT: smaller gap. `NamesC` open |
| 1 | `CrossRootOrdECallOut` | a call leads out of `OrdE` | `call_leads_out`: from 24 rows in `OrdW` to 25 rows outside `OrdE`, rank below H. No hypotheses | checked, holds; compiled outside the official build | answers the open point of N:limit-entries; candidate and method are ours |
| 7 | `CrossRootOmegaNonIsolatedGeneral` | the a·ω law is false in general | for D₃ (two rows, rank ω^ω) no rank of the pointer is ω^ω·ω, any rank is larger (`omegaPointer_D₃_rank_gt`, `not_forall_nonisolated_omegaPointer_mul_omega`). That the pointer has a rank is not shown, and the memo says so | checked, holds | row 7 answered: no |
| 15 | `CrossRootThirdCallExact` | exact bound for one call | L ≥ 14, L ≠ 15 (`third_one_call_ge_14_ne_15`); at most 2p−5 rows (`treeIn_call_five`); L = 15 with a condition on the rows | checked, holds; one wrong remark in the memo, see section 4 | `ThirdJoint` open |
| 15 | `CrossRootThirdTwoCalls` | sharp bound for two calls | at most 4p−9 rows, factor 4 needed (`treeIn_two_calls_four`, `…_not_factor_lt_four`); `l15_lawful_witness`: 10 rows lead to 15, though by its own wording not that this tape is in the class or has the rank | checked, holds | shows that lengths alone do not give two calls |
| 12 | `RecoverMultiPoints` | patterns on finitely many points | no word between points (`fin_invariant_of_no_edge`, W finite); one word (`fin_invariant_singleton`); points on one orbit below γ(5) | checked, holds, for any two movers | RECOVER: first results for three or more points. In general open |
| 20, 28 | `TrackAInvObstructions` | the W 66 bridge is refuted | W 66, W 108 and others are not in `Inv 0`. Total F | checked, holds | (0, 7) loses its two known ways to a yes; open |
| 20, 28 | `TrackAInvSeparation` | tables up to κ₄ do not decide `Inv` | `dyadic_4_separates_above_kappa4` and others; for i = 3 no new n by transfer. Total F | checked, holds; "bridge #2" is void, see section 4 | no new pair |
| 3 | `RankWideSideFiveRows` | 11 of the 23 tapes | 5 have a rank below the supremum at width 5; 6 have such a rank or none; 12 reduced to 9 limit tapes. The 23 are those of N:wide-side (compared with `hard.txt`) | checked, holds | none for width 5; (W) open |
| 4 | `ClosureIBrokenSuitable` | broken rows are suitable | `broken_suitable`, `cutLimit_gap_iff_brokenEscapes`, class I statements | checked, holds | narrows, excludes no case |
| 11 | `MixedSeedPlaces` | places 7 to 10 | upper bounds and four necessary laws; hypotheses `Greedy`, partly total F | checked, holds | nothing decided |
| 30 | `SeedTransport` (15:20) | a single word cannot carry the failure over | `transport_destroys_failure`, `transport_to_seed_four_far`, `fix_seed_cannot_beat_{six,seven}`; `no_least_of_returns` has an open hypothesis | checked, holds. Left out in round 6 until the user decides; the user has decided | row 30 open |

## 2. Drafts: they build, but the claim is open (`drafts/`)

| Row | Module `GeminiCrossRoot…` | What is proved | Remark |
|---|---|---|---|
| 1 | `StandIns19` | `same_rank_14`: 14 of the 19 tapes with 7 rows outside `OrdG` have the rank of a tape in `OrdE`; 6 of them ε₀, one ε_(ω^(ω^ω)), 7 only "below H" | memo complete but for the list of axioms. The 14 are in our list `AllG.7.log` (compared). For 8 of the 14 the tape in `OrdE` is not given |
| 13, 25 | `EpsPhiOmegaTwo` | the table up to φ(ω+1,φ(ω,0)) (`phiOmPlusOneTopTab_spec`, `namesC_of_phiOmPlusOneTop_gap`) | no memo. The claim aims at φ(ω·2,0): **not reached**, and the header of the file says so. It would replace `EpsPhiOmegaPlusOne` |

## 3. Not filed (`not-filed/`)

| File | Reason |
|---|---|
| `GeminiCrossRootOneCopy` | **claim marked done, but the file does not compile.** Its memo says "Lean-checked" and breaks off where the output of Lean should stand. Here `P1_rank`, `P2_rank`, `P2_copies` and the end theorem `refute_one_copy_section3` rest on `sorryAx`. I repaired the names (a missing `open … BOPath`, `BOPath.Above.leaf` written double, `List.pairwise_nil`); real errors in the proofs remain (52 messages, lines 150 to 853), so I stopped (`….partly-repaired.lean.txt`; the messages: `scratch/failures.txt`). **The conjecture of N:one-copy is not refuted by this.** The memo has ranks for both tapes that a program found; as a hint it is worth a look. Without errors: `one_copy_section1_finite`, `section2_*`, `P1_copies` |
| `GeminiCrossRootCovECovAAgree` | claim open, no memo, does not compile (32 messages, `scratch/failures.txt`); `covE_ne_covA_on_ordA` rests on `sorryAx`. Point 1 of N:cove-computable stays open |
| `GeminiCrossRootJumpKnown` | given up by its author; does not compile (`run_program_table`, `no_direct_false_to_true`). Only `am_program_uncond`, `coreBound_eps_of_spine`, `rank_le_of_reaches` go through |
| `GeminiCrossRootCmpCMixed`, `…LiftOrdV4`, `GeminiMeasTwoMovers`, `GeminiMeasFinFnCalculusComplete`, `GeminiRecoverStageSix` | the five cut-off drafts of N:integrate-gemini-6; unchanged since, not built again |
| `GeminiMeasFinFnCalculus` | given up, partial by its own memo |
| `GeminiCrossRootThirdCallSeven` | draft, superseded by `…ThirdCallSevenLean` |
| `GeminiWeakBaseAnyStep` | contained word for word in `GeminiWeakBaseAnyStepCover`, which is filed |
| `older/` (14 files, 23 and 24 December) | left out by an earlier round because none builds; its table with the first errors is `older/README.md`. Not read again |

`processed/GeminiCrossRootDepthLeastJoint` is already in the repository, byte for byte, as `inbox-2026-12-24/originals/….lean.txt` (does not compile).

## 4. Over-claims and slips

But for the first, small; the evening memos name their limits themselves.
- `OneCopy`: "Lean-checked" in the memo; the delivered file does not compile, see section 3. This is the one real over-claim of the evening.
- `EpsPhiOmegaTwo`: file name and claim say φ(ω·2,0), proved is φ(ω+1,φ(ω,0)).
- `TrackAInvSeparation`: a "positive bridge #2" through W 108. Its hypothesis is false by `TrackAInvObstructions.W108_not_mem_inv_0`, written the same hour; the "sharp dichotomy" is empty on the positive side.
- `ThirdCallExact`: the memo says that rows with six entries and a high first entry come from one place only; `ThirdTwoCalls` corrects this (`readAt_high_six`). The Lean statements do not use it.
- `RankWideSideFiveRows`: "Resolution of 11 of 23" includes 6 tapes for which no rank is shown.
- `ClosureEOmegaAddKTower` proves the result of `…OmegaPowOmega` again, under the same short names in another namespace.

## 5. Memos

`memos/`: the 17 memos of the evening and the one on row 30, which I relied on, and 24 older ones of 23 and 24 December that were in no folder of the repository (their results were checked in rounds 1 to 5).

## 6. End modules for the root files

`GeminiClosureEOmegaPowOmega`, `GeminiClosureEOmegaAddKTower`, `GeminiClosureIBrokenSuitable`, `GeminiCrossRootEpsPhiOmegaPlusOne`, `GeminiCrossRootOmegaNonIsolatedGeneral`, `GeminiCrossRootOrdECallOut` (see section 7 first), `GeminiCrossRootThirdCallExact`, `GeminiCrossRootThirdTwoCalls`, `GeminiMixedSeedPlaces`, `GeminiRankWideSideFiveRows`, `GeminiRecoverMultiPoints`, `GeminiSeedTransport`, `GeminiTrackAInvObstructions`, `GeminiTrackAInvSeparation`, `GeminiWitnessForwardFiveD`. None imports another. If the drafts are moved: also `GeminiCrossRootStandIns19`, `GeminiCrossRootEpsPhiOmegaTwo`.

## 7. Builds and texts

One official build for each group of modules (`scratch/builds.txt`, `scratch/all.sh`): the 14 modules of section 1 and both drafts pass; `OneCopy` (twice, as delivered and with the names repaired) and `CovECovAAgree` fail. Axioms were read from the logs by `scratch/axioms.py`; the names were compared with the whole library by `scratch/clash.py` before the builds.

**`CrossRootOrdECallOut`:** the official build stopped it at 6 GB. The one retry, alone, was Lean itself on the file against the built library, without lake (`scratch/big.sh`, through `guard.sh` and `bigrun.sh`): exit 0, standard axioms, peak 12.3 GB. So there is no compiled file of it in the build folder, and **a root file that imports it will not build through `build.sh` with its present limit**. Leave it out of the root files, or raise the limit for this one module.

`texts.py`: without options it checks that each old text occurs exactly once; `--show`, `--apply`. It says nothing about `OneCopy` and `CovECovAAgree` but that they failed. Keys `pg`, `pg-open`, `ot`, `rm`, `rd`, `bl`, `cr`; held back `standins`, `eps2`. `MODULES.md` and `RoadRoot*.lean` were not touched.
