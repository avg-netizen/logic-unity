# explore-1, A: CLOSURE on E and I, RANK (W), WITNESSES (F)

24 December 2026, Claude (Opus 5.6), subagent. Reading only. For rows 2 to 6 and 8 this is status, in the authors' words; no proof was checked. "Builds": run today. It means that Lean accepts the file, not that the statement says what the memo says.

## 1. Unlocked

**Nothing.** All four targets are open by their authors' own account, and no waiting item gets by with a partial result. Nothing new since `next-needs-2` (24 December, 08:31). Dot's last round on I (07:58) is older, but not filed and not in the roadmap.

| Target, row | Latest reports | Still lacking, in the authors' words | Builds |
|---|---|---|---|
| **CLOSURE on I**, 4 | Dot reports, 24 Dec 07:58, claim DONE: a first positive failure at a point that is no core needs an older positive core of unbounded finite width. 69 modules `DotIClosurePositiveRepair*`, **only in the inbox** | "I is NOT solved": the core-predecessor case, the crossing by a core of unbounded width, signed closure | 69 of 69, standard axioms, no `sorry` (`scratch-A/check-dot-i.txt`) |
| | Gemini reports, 24 Dec 01:58 to 02:45, DONE: `GeminiClosureI{PosStages,PosCoreLastCut,ReplyMatrixBounds,Obstructions}` | "remains open"; neither obstruction is excluded | yes |
| **CLOSURE on E**, 5 | Dot reports, 24 Dec 04:31, DONE: the first missing piece gives a `StrictPinFailure` or an `AnchorResidual`. 48 modules `DotEClosure*` | "No proof or refutation of S_E=C_E yet" | yes |
| **RANK (W)**, 3 | Gemini reports, 24 Dec 02:05, 03:01, DONE: width 5, and ε₀-divisibility from width 6. The draft `…WDichotomy` does not build and is parked | "Full RANK (W) is not decided here" (23 Dec 20:10) | yes, without the draft |
| **WITNESSES (F)**, 2 and 8 | Gemini reports, 23 Dec 20:18, DONE: reductions on the raised family. `…SplitBound` (20:34): stale claim, no memo | "Does this settle WITNESSES (F)? No." | yes |

**Dot's rounds stand on Gemini files.** By their imports, all 69 modules on I need `GeminiClosureIPosCoreLastCut` or `GeminiClosureIObstructions`, and all 48 on E need `GeminiEClosureHorizon`. Dot's earlier 75 modules on I, and the Dot and Codex files on ranks and witnesses, need none.

**What waits behind them:** CLOSURE: least copies with lower parameters fixed, invariance of the core (components 3, 6, 9). (W): whether R = U, whether the display bound is exact (4, 6, 8). (F): whether minimal charts go forward (2, 3, 6, 12); the raised family is only one test of it. No partial result covers a part of these.

## 2. Free work

**No mathematics here is free.** An upper bound for R without displays is no blocked row, but has no first step. D against S on I is in no row by name, but Gemini's stages are about it: too near row 4, not proposed.

## 3. Integration and cleaning

1. **One result stated twice.** "A least chart of a completion projects to a least chart" is quoted from a scratch file of ours. Dot had it in the library: `DotWitnessReverseLeast.target_least_projects_least`, same hypotheses (`scratch-A/Same.lean`). It belongs to the refuted half (R), not to (F). Texts a1, a2.
2. **Unfiled:** Dot's 69 modules and 44 memos on I. The claim is DONE. Who files them is for you or the user.
3. **Antigravity on E:** `JointPinsClosureNativeSweep.lean` (untracked) does not build, 21 errors; its handoff note (untracked) says it was compiled. Claim `2026-12-23-1753-agy-closure-e-continue` still says CLAIMED. For the owner or the user.
4. **Duplicates:** 90 theorem statements occur in two or more modules of these families, 44 of them with a module of Dot or Gemini. They are mostly helper lemmas in files of others on blocked rows; merging serves no obstacle. Leave them.
5. The roadmap does not mention the two filings of 24 December (153 modules; all build today).

### (a) Texts that rest on nothing by Gemini (each old text occurs exactly once)

- a1, ROADMAP. Old: "definitions read by N:witness-read, the second part in its scratch file" New: "definitions read by N:witness-read; the second part is `DotWitnessReverseLeast.target_least_projects_least`"
- a2, DETAILS. Old: "(scratch of N:witness-read, `least_projects`)" New: "(`DotWitnessReverseLeast.target_least_projects_least`; proved again in N:witness-read)"
- a3, DETAILS, CLOSURE, a status without any result. Old: "`JointPinsClosure{Horizon*,LimitHorizon}` on E, partial by their own account, not audited." New: "`JointPinsClosure{Horizon*,LimitHorizon}` on E, partial by their own account, not audited. Later rounds by Dot and Gemini are filed (`lanes/main/inbox-2026-12-24`, `-b`) or in the inbox (Dot on I, 24 December, 07:58); by their own account both equalities stay open. Not checked by us."

### (b) Provisional: rests on Gemini. Not for a page or the roadmap until checked

All lie on blocked rows, so for each: **needs a checker who is not one of ours.**

| Module, main theorem | Claimed, in words | What a checker has to look at |
|---|---|---|
| `GeminiRankWidthFiveContinuation.repeated_wide_five_uncond` | for all n, m a valid stable tape with rows of length ≤ 5 reaches in four steps a limit tape whose m-th expansion has at least 2^m rows longer than 6 + 2n | the definitions of width and stable; that nothing on (W) is concluded |
| `GeminiRankWidthAllNarrowClosure.allNarrowSup_mod_eps0` | for n ≥ 6 the supremum of the ranks of all valid tapes of width ≤ n, stable or not, is divisible by ε₀ | the definition of `allNarrowSup` (only ranked tapes, bounded set?); the word "unconditional" |
| `GeminiClosureIPosStages.CutLimit.eq_of_stageJump_eq` | if cuts are cofinal below S and `stageJump` = S, then S = K | whether `stageJump` = S is a restatement of the goal; the three classes |
| `GeminiClosureI{PosCoreLastCut,ReplyMatrixBounds,Obstructions}` | sharper forms of the two obstructions | statements against the memos; the first and last carry Dot's round |
| `GeminiEClosureHorizon` (23 December) | a maximal interval in a gap of E | the same; all of Dot's 48 modules import it |
| `GeminiWitnessForward{Window,FirstFork}` | reductions on the raised family; the existing lift cannot clear certain windows | that "cannot" is about one method, not about (F) |
| `GeminiWitnessForwardSplitBound` | no memo: only its statements say what it claims | everything |
| Dot: `classIII_core_failure_or_unbounded_between` (I); the residuals of the E round | as in section 1 | the imported Gemini definitions first, then Dot's statements |

### (c) Places that already state a Gemini or Antigravity result as settled

- **DETAILS, CLOSURE, "Done [Lean]. E: a strict gap forces an unpassed path …" (A-R2375):** the claim is Antigravity's; no second reader is named. Also in `E-RESIDUAL.md`. Provisional mark: after "(A-R2375)" add ", reported by Antigravity, not read by a second reader". On a blocked row, so not for us to check.
- DETAILS, head and CLOSURE, A-R2458 and A-R2459: by Codex, using arguments of Antigravity; already marked "not audited". No change.
- **Outside my area, found by the same search** (note headers that name Gemini or Antigravity, against ROADMAP and DETAILS):
  - A-R2313, a ranked β-calculus on the canonical tapes (ROADMAP, stage 2b, column "Has"; DETAILS, 2b; the Mixed page cites its theorems as `beta_…`), and A-R2285, base change (DETAILS, 2b): by Antigravity. I did not look for a second reader.
  - DETAILS, FINITE PROOF: `wo_of_tree_wqo_free` rests on `GeminiFiniteProof{L1,L2,S2,Wired}`. It was read by `audit-mixed` and `finite-proof-audit`; the second found the header of `…Wired` wrong in one point (it does use ranks of tapes, through one lemma). `RoadMixedCostChain` also imports `…S2`.
  - DETAILS, single mentions: A-R1495, A-R1810, A-R2131, A-R1589, and under "Pruned" A-R1493, 1494, 1564, 1588.
  The search sees only notes that name the author in their first lines, so it can miss some.

## 4. Not free, and why

- S = K, S_E = C_E, (W), (F), and the checks under (b): blocked for us.
- Upper bound for R: open mathematics, no first step.
- Filing Dot's round, Antigravity's leftovers: the user or the owner.
- A new round on CLOSURE: decision 1 asks for a new idea.
