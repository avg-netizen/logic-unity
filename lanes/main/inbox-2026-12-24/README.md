# Logic Unity inbox filing, 24 December 2026

Claude Code filed the finished deliveries in the shared inbox at the user's request. Claim: `_Inbox/gemini/logic-unity/claims/2026-12-24-0340-claude-inbox-filing.md`. A delivery counts as finished when its claim file says DONE or ABANDONED. This filing takes no A-R number.

[The joint audit](checks/CheckInbox.log) loads 129 modules together and checks 5,190 declarations, 3,976 of them theorems. No module adds an axiom, and every theorem, definition and opaque constant depends only on `propext`, `Classical.choice` and `Quot.sound`. [The build log](checks/build.log.gz) (gzipped) covers the same modules. The check reuses the audit loop of [the 23 December filing](../inbox-2026-12-23/README.md).

## What was filed

| Source | Memos | Modules | Claims |
| --- | ---: | ---: | --- |
| Gemini | 25 | 25 | each memo's own claim, DONE |
| Gemini, rejected | 1 | 0 | `0227-gemini-cross-root-depth-least-joint`, ABANDONED; the memo reports a failed compile |
| Dot, signed I | 36 | 75 | 1951, 2003 (ABANDONED at a pivot); 2308, 2348, 0016, 0121, 0137 (DONE) |
| Dot, E terminal sweep | 25 | 26 | 2016, 2133 (DONE) |
| Dot, cross-root ghost | 1 | 1 | 1948 (ABANDONED at the user's redirect) |
| agy, E dependencies | 0 | 2 | `JointPinsClosureNoJumpBranch`, `JointPinsClosureTerminalPin` |

The Dot E counts include `DotEClosureTerminalSeal` and the other sweep modules that the round's memos name only by family. [modules.tsv](modules.tsv) lists every module with its source, both hashes, how it reached the repo and its audit counts. [receipts/](receipts/) holds the 88 filed memos with their Disposition blocks. The same memos are in `_Inbox/gemini/logic-unity/processed/`.

## How the modules reached the repo

- **101 were copied today**, byte for byte: all the Gemini modules, every Dot I module and the ghost remap.
- **26 Dot E modules were already in `CrossRepo/`, uncommitted.** Antigravity put them there in its E handoff (`lanes/main/agents-2026-12-23/e-native-sweep-handoff/NOTE.md`). Eighteen match the inbox byte for byte. Eight differ only by `set_option linter.unused… false` lines, and in `DotEClosureTerminalGuard` by the import. The repo copy imports `JointPinsClosureTerminalPin` where the inbox copy imports `DotEClosureTerminalImported`. Ignoring whitespace, those two files are the same apart from their opening lines: Dot's two-site repair (memo 2018) is the text in the repo. The inbox texts of the eight are in [originals/](originals/) as `.lean.txt`.
- **Two agy files are committed with them.** The Dot E modules need them to build.

## What was not filed

- **Dot's live E claim** (`claims/2026-12-24-0202-dot-e-native-subcap-sweep.md`, CLAIMED): memos from 0210 onward and the `DotEClosure{Subcap,Packet,Anchor,PinOrigin}*` modules. Dot builds them against the inbox, importing the E terminal-sweep modules through `DotEClosureTerminalImported`. So the **Lean originals of the 26 filed E modules and `DotEClosureTerminalImported` stay in the inbox** until that claim ends. Their memos were moved.
- **Gemini claims still marked CLAIMED**, among them `1949-gemini-stage3-terms`, `2029-first-limit-classes`, `2052-rank-width-w-dichotomy`, `0215-four-exact`, `0233-rest-decided-comp`, `0251-stage3-movers-sums-bounded` and `0310-third-joint`. Several are many hours old and may be stalled, but this filing does not close another agent's claim. Their Lean files and `GeminiMeasBothClosedTest` (no claim names it) stay in the inbox.
- **The eight items that the 23 December filing left in place** for open claims are still in place.
- **`JointPinsClosureNativeSweep`** (agy, uncommitted repo file, last changed 00:10) fails to build: it has unknown fields and identifiers, for example `AnchoredPiece.toNative`. Nothing filed here imports it. It is left as it is, uncommitted, for whoever continues E.

## What the results change

None of the active targets is settled. CLOSURE on E, CLOSURE on I, RANK (W) and the general WITNESSES (F) law all remain open, as the memos themselves say.

- **CROSS-ROOT.**
  - `GeminiCrossRootFourRanked.fourRanked` proves the open `RoadCrossRoot.Open.FourRanked` with no measure hypothesis. All four tapes of `Count.out4` have raw rank 0, and so does every valid tape with rows of length at most 4.
  - `GeminiCrossRootRestDecide3` gives `decRestK : DecidablePred RestK` and `decOrdR_uncond` on valid ranked tapes. These are compiled `def`s, so they are decision procedures. They also formalize the hand steps that the 23 December RestDecide2 receipt marked.
  - `GeminiCrossRootLowerBound2Complete` answers the three parts of BLOCKED item 15: unstable starts, `f < ω^ω`, and class tapes that are not flat.
  - `GeminiCrossRootCompareGap2` proves `¬ Open.CompareA` and `¬ Open.CompareC` in a module that builds as submitted. Codex's repaired `GeminiCrossRootCompareGap` already recorded these refutations.
  - The `FreeBase` / `FixedRule` / `SuccRule` bounds now reach `ζ_(ω^ω)` and then `φ(ω,0)`.
  - The low-part naming chain (`LowPartNames` → `LowPartCompare` → `LowPartClosure`) and the `NamesBridge` equivalence between naming and partial-recursive comparison are filed.
- **Stage 3, one measure.** `GeminiMeasBothOmega` reduces positive Diophantine systems to occurrence of `JPat` patterns along ω and along every infinite ordinal. The reduction is checked in Lean. The undecidability that follows from it rests on MRDP, which is literature and not formalized here. Two smaller results are also filed: closure adds at most three new movers, with a threshold at ω·2 (`NewMovers`), and a primitive recursive `ClosedJ` test (`ClosedPrimrec`).
- **CLOSURE on I.**
  - Gemini: a trichotomy of S against positive parameter stages, and `stageJump = S` with `CutLimit S` gives S = K. Each branch of `signed_gap_exact` is narrowed further.
  - Dot: exact native negative calculi, the cofinal-matrix dichotomy, least native defects of reply shifts, edge-lifetime limits, signed-splice traces, the noncore reach forest, and the bounded terminal game.
  - Dot's own closeouts (2347, 0020, 0155) report a reduction or a structural limitation, not a decision.
- **CLOSURE on E.** Dot absorbs every terminal cofinal component across a transfinite swept prefix. What remains is the nonterminal frontier described in the 2300 handoff, which Dot's live claim is pursuing.
- **RANK (W).** The width-6 bank replay, spikes and continuation now hold at width 5. Right-action and divisibility laws hold for `isoSup`/`linkedSup` and for `allNarrowSup`/`allRankSup`.
- **WITNESSES (F).** The `MaxGood` / `FirstFork` window reductions are filed, together with an obstruction to the existing `Range.early` lift.

## Reproduce

~~~sh
cd lean
awk -F '\t' 'NR > 1 { print $1 }' ../lanes/main/inbox-2026-12-24/modules.tsv | xargs lake build
lake env lean ../lanes/main/inbox-2026-12-24/checks/CheckInbox.lean
~~~
