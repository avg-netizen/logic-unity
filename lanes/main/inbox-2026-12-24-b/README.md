# Logic Unity inbox filing, 24 December 2026, second batch

This second batch follows [the first filing of the day](../inbox-2026-12-24/README.md). Claim: `_Inbox/gemini/logic-unity/claims/2026-12-24-0542-claude-inbox-filing-2.md`. It takes no A-R number. The user confirmed that no Gemini web agent is still active, so every Gemini claim still marked CLAIMED was treated as stale. The 19 claims are now marked ABANDONED, each with a closing line.

[The axiom audit](checks/CheckInbox.log) covers 24 modules and 924 declarations, 775 of them theorems. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. [A load check](checks/CheckJointLoad.log) imports these 24 together with the 129 modules of the first batch and passes. [The build log](checks/build.log.gz) is gzipped.

## Filed

| Source | Memos | Modules | Disposition |
| --- | ---: | ---: | --- |
| Dot, E claim 0202 (DONE at 04:31) | 17 | 22 | integrated |
| Gemini `0310-third-joint` (DONE) | 1 | 1 | integrated |
| Gemini `2034-witness-forward-split-bound` (stale; no memo) | 0 | 1 | integrated: the module builds and passes the audit, but the results named in its header are not in it (N:check-witness-forward) |
| Held back on 23 December by Codex | 3 | 0 | moved: Codex had integrated them; the inbox Lean still matches the hashes Codex recorded |
| Gemini `1949-stage3-terms` (stale) | 1 | 0 | rejected: `GeminiMeasTermUnified` does not build |

The modules are listed in [modules.tsv](modules.tsv), and they are byte-identical to the originals in `processed/`. [receipts/](receipts/) holds the 22 memos with their Disposition blocks.

The inbox Lean originals of the first batch's 26 Dot E terminal modules were held back because Dot's E claim was live, together with `DotEClosureTerminalImported`, which duplicates the repo's `JointPinsClosureTerminalPin`. That claim has ended, so they have now moved to `processed/`. The live Dot I claim imports nothing from the inbox.

## Not filed

- **14 stale Gemini drafts.** Thirteen fail to build. `GeminiCrossRootEpsBlocksComp` contains a `sorry` and was not built. They are parked unchanged in `_Inbox/gemini/logic-unity/processed/not-filed-2026-12-24/`, whose README lists each file's claim and first error. Taken together they mean these targets got no checked result from Gemini: rank-width dichotomy, first-limit classes, row-order tree base, the stage-3 bench, bounded and terms rounds, track-A limit 3, LiftOrd 3, the mixed-names and floor-refutation rounds, FourExact, and the computable RestK/eps-blocks rounds.
- **Dot's live I claim**, `2026-12-24-0434-dot-i-positive-failure-native`: the `DotIClosurePositiveRepair*` files and the memos from 04:47 onward.
- **`JointPinsClosureNativeSweep`**: agy's file, still uncommitted and still failing to build, as noted in the first batch.

## What the results change

- **CLOSURE on E stays open.** Dot's handoff (memo 0431) has the details.
  - The far-roof guard removes exact-cap immediacy from uses of covered pieces. A strict-subcap piece with a `PacketCover` closed under unions supports the full native sweep and the terminal seed.
  - The first missing piece is an actual `StrictPinFailure` or an exact `AnchorResidual`.
  - Under a normal measure, sources below S_E carry infinitely many native pin origins above any d. That rules out finite-origin and finite-height strategies; it does not refute E.
  - New: roots reaching a fixed cap carry a transitive, positively reflecting pin relation, and their joint rows have the forward positive response property (`DotEClosureCommonRoot*`).
- **CROSS-ROOT.** `GeminiCrossRootThirdJoint` drops `Stable P.dropLast` from `calls_bound` and `third_calls`. It also proves the factor-1 lower bound on `Assembled` tapes. ThirdJoint and ThirdAll stay open.
- **WITNESSES (F).** The split-bound module studies whether the `Triple (2^(q+d+i)) z p` split produces bad `Low` rows below the good-row floor. It came without a memo, so its theorem statements are the only account of what it proves.

## Reproduce

~~~sh
cd lean
awk -F '\t' 'NR > 1 { print $1 }' ../lanes/main/inbox-2026-12-24-b/modules.tsv | xargs lake build
lake env lean ../lanes/main/inbox-2026-12-24-b/checks/CheckInbox.lean
lake env lean ../lanes/main/inbox-2026-12-24-b/checks/CheckJointLoad.lean
~~~
