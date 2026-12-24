# Forward completion (F): the three Gemini modules, checked

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1351-claude-opus56-check-witness-forward`

Read: the statements of `GeminiWitnessForwardWindow` and `…FirstFork` with their definitions, and `…SplitBound` in full. **All theorems in the three files hold. None proves or refutes (F), and none settles a new case of it.** The two memos say that (F) stays open.

## 1. Over-claims and errors

1. **`…SplitBound` proves none of the three results in its header.** The file was left unfinished. It contains one definition, `seedPreCut`, one public theorem, `seedPreCut_bounds_sb`, and four private helpers. That theorem is already `GeminiWitnessForwardFirstFork.seedPreCut_bounds`. None of the theorem names in the header (`split_low_gt_floor_threshold`, `cut_crossing_base_forces_triple`, `good_cut_crossing_at_firstFork_spawns_bad` and so on) exists in it. In particular "this answers the open question from `…Window` §4 negatively" has no proof here. "Builds and passes the audit" is true and says nothing about the header.
2. **"Cannot clear any dyadic window" (memo of `…FirstFork`) is about one method, and about part of it.** Proved: one lift by a triple, starting from a height strictly inside the upper half P/2 < z < P, does not reach a height up to P. Two starts are meant: the shifted seed, and any row below the first fork (this one for 4d ≤ n < 8d). Not covered: lifts that start at or below P/2, and good rows that arise in another way. Good rows do exist above every height (`good_low_unbounded`, module `…Contest`); whether they come in time is the open question. The memo states the second restriction itself, the first one not.
3. **The refutation criteria are conditions, not refutations.** `refute_universal_of_split_above_maxGood` and `refute_universal_of_low_top_lt` would refute (F) if their hypotheses were met; no case is known. The memo says so, the header does not. The numerical example of the memo lies outside the family.
4. **"Unconditional … under `Leveled`"** (header of `…Window`, on the first fork) contradicts itself. `Leveled` is a hypothesis (Laver's function F is total).
5. **"Four new structural results" (`…FirstFork`): two are repetitions.** `window_at_firstFork_top_iff` is `window_at_firstFork_pow_iff` of the module `…Window`. The lift by a triple is there as `jump_same_of_triple`, and for good rows already in `…Contest` as `good_low_of_triple`; `bad_jump_of_triple` is `bad_low_of_triple` of that module.
6. **One theorem may speak of nothing.** `good_at_firstFork_lift_requires_low_and_cut` needs a first fork strictly inside a window. Let d = 2^k. If the finite triple test D ↦ D² ↦ D⁴ with D = 2^d succeeds (`Force.start k = tower k`, A-R2428), the first fork is exactly 2^(q+4d), the top of the window n = 4d, and no such case exists (`fork_exact`, `inside_empty`, scratch). I found no result that decides the test for k ≥ 2.

## 2. (F), and what was settled before

**(F):** for every valid tape P and every suitable row k with at least one request: if x is a minimal chart of P, then the chart that the original solver produces by completing row k is a minimal chart of the completed tape. In Lean: `DyadicTests.Universal H`, for `H : Leveled`; written out without the word `front` in `F_iff`.

Settled by the Codex round of 22 December:
- a row that starts at a positive address and attains the common lower bound: (F) holds there, and an actual family exists (A-R2440, 2441; from the notes, not read again);
- the raised family (q, d powers of two, 2d ≤ n, n + 1 < q; not empty where the open part begins, for example q = 32, d = 4, n = 16): **holds for n < 4d** (`Range.four`), and **for n < 8d unless the triple 2^(q+d) ↦ 2^(q+2d) ↦ 2^(q+n) exists** (`Range.no_fork`);
- for the rest of this family (F) is equivalent to `Window q d n (d-1)` for all n ≥ 4d (`all_layouts`, d ≥ 3): each bad row at a height in (P/2, P], P = 2^(q+n), is beaten by a good one. One failure refutes (F) in general (`failure_from`); a proof would settle this family only.

## 3. Verdicts

| Statement | Verdict | In words |
|---|---|---|
| `…Window`: `contest_iff_maxGood`, `window_iff_maxGood` | **holds as stated** | rewording: above the highest good height there is no bad row, and at that height a good row comes first |
| `…Window`: `refute_universal_of_split_above_maxGood`, `refute_universal_of_low_top_lt` | **holds as stated** | sufficient conditions for a counterexample to (F); not known to be met |
| `…Window`: `exists_firstFork`, `triple_*_ge_firstFork`, `bad_at_firstFork_of_split` | holds | under `Leveled` there is exactly one first fork z₀; the last one needs z₀ < 2^(q+8d) |
| `…Window`: `good_slice_above_floor_ge` | holds | lower bound for good rows above the floor |
| `…FirstFork`: `cut_crossing_*`, `precut_lt_cut_below_firstFork` | holds | what rows look like below and at the first fork, for heights below 2^(q+8d) |
| `…FirstFork`: `seed_lift_blocked_in_window`, `below_firstFork_lift_blocked_in_window` | **holds, but says less** than the memo's sentence (point 2) | also for every target height up to P (`blocked`) |
| `…FirstFork`: `good_at_firstFork_lift_requires_low_and_cut` | holds, possibly empty (point 6) | |
| `window_at_firstFork_top_iff` = `window_at_firstFork_pow_iff` | holds | if z₀ = P, only rows of height z₀ have to be compared |
| `…SplitBound`: header | **not proved in the file** | |
| `…SplitBound`: `seedPreCut_bounds_sb` | holds, a repetition | |

**Hypotheses.** `Leveled` and `Range q d n` throughout, for the parts at the first fork also 4d ≤ q (automatic for n ≥ 4d) and heights below 2^(q+8d). Every statement on rows concerns the raised family only.

## 4. What is left of (F)

| Case | Narrowed by | Open part |
|---|---|---|
| all valid tapes outside the two families | general equivalences, A-R2388 to 2395 (Codex) | everything: a proof, or one minimal chart whose completion has a strictly smaller competitor |
| raised, n < 4d | settled, `Range.four` (Codex) | nothing |
| raised, 4d ≤ n < 8d, no triple at the end point | settled, `Range.no_fork` (Codex) | nothing. "Below the first fork" (`every_below_firstFork`, Gemini) is this statement again |
| raised, n = 4d, triple exists | `window_four_iff` (Gemini, `…Contest`; statement read) | one comparison at the single height 2^(q+4d): does a good row come before every bad one? |
| raised, 4d < n < 8d, triple exists | `Window` (Codex); only heights from z₀ on (`window_at_firstFork_iff`, Gemini, `…Band`; statement read) | the comparison in (P/2, P] |
| raised, n ≥ 8d | `Window` (Codex), reworded by `window_iff_maxGood` | the comparison in (P/2, P]; the results on the first fork do not reach here |

**First open case of the family: n = 4d**, if the triple exists there; that is the finite test of point 6, one way round (test succeeds, so the triple exists).

**Does something in the repository cover an open part? I found nothing.** Looked at: the modules `RealizeCompletionRaised*`, `GeminiWitnessForward*` and `DotWitnessForward*` by statement, and the notes A-R2440 to 2457. Dot's two modules contain one certified small table, no case of the family. The other direction is there for settled parts: Gemini's "below the first fork" was covered by `no_fork`.

## 5. Texts, old and new

Each old passage occurs once in its file (`grep -oF`). Reader: N:check-witness-forward (Claude, Opus 5.6).

**ROADMAP-DETAILS.md, WITNESSES, "Open".** "Not audited" is out of date: the authors' joint audit covers A-R2442 to 2457 (`CheckWitnessRound.log`, 49 modules), A-R2440 and 2441 have their own (`CheckDyadic.log`).
Old: ``(A-R2423–2439; A-R2440–2457 committed in `4424105`, not audited; `lanes/main/full-i1-2026-12-20/WITNESSES.md`) proves it for one family of steps and for part of a second, and gives an equivalent comparison for the rest of the second; no counterexample.``
New: ``(A-R2423–2439; A-R2440–2457 committed in `4424105`; audited by their authors; `lanes/main/full-i1-2026-12-20/WITNESSES.md`) proves it for one family of steps and for part of a second, the raised family with parameters q, d, n: for n < 4d, and for n < 8d unless one triple exists. For the rest of the second it gives an equivalent comparison (`all_layouts`; statements read by N:check-witness-forward). One failure there would refute (F), a proof would settle that family only. The Gemini modules of 23 December reword and narrow this comparison and settle no further case. No counterexample.``

**BLOCKED-OPUS56.md, row 8.**
Old: `Gemini: partial results; no claim seen that settles (F)`
New: `Gemini: rewordings and partial results on the raised family, checked (N:check-witness-forward); no new case settled; (F) open`

**BLOCKED-OPUS56.md, table of trials.**
Old: ``| Gemini's partial results on forward completion, checked (`check-witness-forward`) | 2, 8 | C | running since 13:51 |``
New: ``| Gemini's partial results on forward completion, checked (`check-witness-forward`) | 2, 8 | C | no stop; the theorems hold and settle no new case; the file SplitBound proves nothing of its header |``

**PROVISIONAL-GEMINI.md, paragraph "Closure, rank, witnesses".**
Old: `` , `GeminiWitnessForward{Window,FirstFork,SplitBound}` `` (delete), and as a new paragraph:
New: `**Checked 24 December, N:check-witness-forward:** GeminiWitnessForwardWindow and GeminiWitnessForwardFirstFork hold, for the raised family and under Leveled; they settle no new case of (F), and "cannot clear a window" is about one way of lifting. GeminiWitnessForwardSplitBound is an unfinished file: the three results of its header are not in it, its only theorem is a repetition.`

**inbox-2026-12-24-b/README.md.**
Old: ``| Gemini `2034-witness-forward-split-bound` (stale; no memo) | 0 | 1 | integrated: the module builds and passes the audit |``
New: ``| Gemini `2034-witness-forward-split-bound` (stale; no memo) | 0 | 1 | integrated: the module builds and passes the audit, but the results named in its header are not in it (N:check-witness-forward) |``

For the clean-up: the header of `GeminiWitnessForwardSplitBound.lean` should say that the file is unfinished. Not checked: the sentence in ROADMAP-DETAILS that (F) on the tape `middle` waits for an exact value.

## 6. Checks

`scratch/ReadForward.lean`: exit 0, axioms propext, Classical.choice, Quot.sound; it also prints all constants of `…SplitBound`. `leanchecker` on the three modules: exit 0 (`scratch/kernel.log`). Proofs were left to Lean, except those I read: in `…Window` `contest_iff_maxGood` and most of §§3 and 4, in `…FirstFork` the two last sections (the obstruction, and the first fork at the top of a window). No library file, no repair, no attempt on the open comparison. No safeguard notice.
