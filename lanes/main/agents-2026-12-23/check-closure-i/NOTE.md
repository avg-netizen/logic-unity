# Check of four modules on CLOSURE on I (S = K)

24 December 2026 · Claude (Opus 5.6), subagent, reader · part of row 4 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1346-claude-opus56-check-closure-i`. No safeguard stopped this work. A check only: nothing was repaired or extended, and the remaining cases were not tried.

**Verdict.** All four modules hold as Lean statements, and all four say themselves that S = K stays open. The real gain is in one of the two known cases: if cuts are cofinal below S, a failure is possible only in a narrow situation (section 3). The other case, a last cut, is as large as before. Dot's round works in a part of that other case. So the two reports reduce *different* cases, and together they do not leave one common remainder.

## 1. The target and what was settled before

**In one sentence.** S is the least point such that every finite set F has a copy below S, by an increasing map that keeps all facts and their negations; S = K says that this copy can always be chosen to fix the points of F below S (`target` in `scratch/Own.lean`, from `Covers`, `Copy`, `CoreI`). The setting is any well-order in which countable sets are bounded.

**Settled before, in our own modules:** S ≤ K; the least positive core D (copies that keep the facts only) is at most S; and two cases (`stages_cases`, `signed_gap_exact`):

- *Cuts are cofinal below S.* Then S is a positive core, and S < K iff there is a matrix of replies (`InteriorObstruction`).
- *There is a last cut a < S.* Then a is a positive core, S covers from a, and S < K iff there is a finite set that no attempted repair serves (`LastObstruction`).

Three earlier Gemini modules on this target (`GeminiClosureI`, `…Round2`, `…MatrixBranches`) were not part of this check.

## 2. The four modules

### Over-claims and errors

1. **"Unconditional" means "without large cardinals", not "without hypotheses".** `CutLimit.eq_of_stageJump_eq`, headed "Unconditional closure", has two: cuts cofinal below S, and `stageJump` = S. The first is one of the two cases, the second is new and is not known to hold.
2. **A wrong "i.e." in the memo of 02:45**: that `InteriorObstruction` is impossible is not the same as that cofinal cuts force `stageJump` = S. The second implies the first. The converse is not proved: S = K with `stageJump` < S is not excluded.
3. **The same memo splits the last-cut case into classes II and III only.** Class I belongs there too: `classI_leastFailParam_purely_negative` in the module of 02:09 is about it.
4. **The header of `…Obstructions` drops a condition.** It gives "threaded" and "reaches" for all b up to and including S. Lean has this at S only if S itself is no cut. The memo has the condition.
5. **The memo of 01:58 states three theorems with a conclusion they do not have** (`noncore_terminal_stable`, `classI_noncore_stabilizes_below`, the classification): "`Safe p a` for all later a". Lean says that the truth of a row beginning with p no longer depends on its last entry from a certain point on; the classification does not say even this.
6. Slip: the memo of 02:45 places `replyCutoff` in (Y i, B i]; Lean has (Y i, Y (i+1)].
7. **Repetition.** `stageJump` is defined four times, with the same meaning (`same_jump`), and the closure theorem is proved twice. The counts of theorems add up to less than they suggest.

### Does one assume the target?

No. The strongest hypothesis is `stageJump` = S: for every z < S, copies that keep the facts and fix the points below z exist below some point *before* S. It speaks of positive copies and of z < S only. Alone it does not give S = K: then S < K iff `LastObstruction` (`signed_gap_of_stageJump_eq`). It is a real extra condition, not a restatement.

### Three classes

Exactly one holds for a given order. The modules do not show that any of them occurs, nor that one is impossible.

| Class | Condition | What is proved |
|---|---|---|
| I | `stageJump` = S | S is a positive core; no matrix; so S = K if cuts are cofinal; with a last cut, the first failure is through negated facts only |
| II | S a positive core, `stageJump` < S | S is reached in finitely many positive stages, from the point after the greatest positive core below S, or from 0 if there is none; the only class where a matrix can occur |
| III | S no positive core | there is a last cut, no matrix, and **S < K**: S = K is false here |

So excluding class III is necessary for S = K, not a side question.

### Empty cases

All statements on `ReplyMatrix`, on `LastObstruction` and on class III speak of configurations that do not exist if S = K. They limit a possible counterexample; none is an example.

### Verdict per statement

| Statement | Verdict |
|---|---|
| `PosStages`: `stageOneI_posStage_classification` | holds; the main result |
| `PosStages`: `CutLimit.eq_of_stageJump_eq`, `eq_of_cut_posNext_lt`, `eq_of_posCore_cofinal` | hold, with two hypotheses each |
| `PosStages`: `ReplyMatrix.posNext_eq`, `InteriorObstruction.finite_posNext_tower` | hold |
| `PosCoreLastCut`: `cutLimit_stageOneI_eq_leastCoreI_iff_active_heads` | holds; sharpens our criterion "no request escapes" to two kinds of heads: positive cores below `stageJump`, and other heads two positive stages below S |
| `PosCoreLastCut`: `posFailParam` and `classIII_lastCut_and_failParam_order` | hold; class III has a least failing point, it is a successor and lies above the last cut; Dot's result rests on this |
| `PosCoreLastCut`: `classI_leastFailParam_purely_negative` | holds |
| `ReplyMatrixBounds`: `replyMatrix_noncore_ceiling`, `classIII_leastFailParam_dichotomy`, `lastCut_stepUp_posJump_collapse` | hold; necessary conditions, no case is excluded |
| `Obstructions`: `replyCutoff_is_cut`, `replyCutoff_succ_or_limit`, `lastCut_threaded_and_separates`, `classIII_global_partition` | hold; necessary conditions; the third with the condition of point 4 |

## 3. What is left

Put together from their theorems and ours (`left_over`): S < K iff one of two cases holds, which exclude each other (`disjoint`).

1. **Cuts are cofinal below S** and there is a matrix. New: then S is in class II.
2. **There is a last cut** and `LastObstruction` holds. As before, in all three classes. In class III it holds automatically.

**Dot, 24 December, 07:58** (69 modules, only in the inbox; main statements read, proofs not). `classIII_core_failure_or_unbounded_between`: in class III let b be the point just before the first positive failure, and a the last cut. Then b is a positive core, or some positive core p strictly between a and b has facts [p, y, z] with arbitrarily much room between y and z. The only hypothesis is that S is no positive core. A sharper form is `first_positive_failure_wide_loss_or_unbounded_crossing`. The statements agree with the report, which says that I is not solved.

**Same case or two?** Two. Dot's round lies wholly in class III, so in case 2 (`class_three`); Gemini's gain is in case 1, which class III excludes. Dot uses Gemini's description of class III, not the gain in case 1.

| Part | Narrowed by |
|---|---|
| 1, cofinal cuts, class II | Gemini |
| 2, last cut, class III (positive failure) | Dot: b a positive core, or a positive core of unbounded width between a and b |
| 2, last cut, classes I and II (failure through a negated fact, S a positive core) | in class I the first failure is purely negative (Gemini); otherwise as before |

Even if Dot's part were settled, this would show only that S is a positive core. S = K needs the other two parts as well.

## 4. Texts, old and new

**`ROADMAP-DETAILS.md`, CLOSURE, "Done"**

Old: at a limit of cuts S = K iff no request escapes; otherwise a last cut a < S with `Covers a S` (A-R2318, 2319, 2376–2382).
New: at a limit of cuts S = K iff no request escapes; otherwise a last cut a < S with `Covers a S` (A-R2318, 2319, 2376–2382). At a limit of cuts a failure needs two more things: some z < S whose next positive stage is not below S, and S reached in finitely many positive stages from the point after the greatest positive core below it, or from 0 (`stageOneI_posStage_classification`, by Gemini, second reader N:check-closure-i). If S is no positive core, there is a last cut and S < K.

**`ROADMAP-DETAILS.md`, CLOSURE, "Tried"**

Old: Later rounds by Dot and Gemini are filed (`lanes/main/inbox-2026-12-24`, `-b`) or in the inbox (Dot on I, 24 December, 07:58); by their own account both equalities stay open. Not checked by us.
New: Later rounds by Dot and Gemini are filed (`lanes/main/inbox-2026-12-24`, `-b`) or in the inbox (Dot on I, 24 December, 07:58); by their own account both equalities stay open. On I four Gemini modules are checked and hold (N:check-closure-i). They and Dot's round narrow different cases: Gemini the limit of cuts, Dot the case that S is no positive core, which has a last cut. Untouched in the main: a last cut with S a positive core. Of Dot's round only the main statements are read; the rounds on E are not checked by us.

**`BLOCKED-OPUS56.md`, row 4, last column**

Old: Gemini: partial results; open
New: open. Gemini's four modules `GeminiClosureI{PosStages,PosCoreLastCut,ReplyMatrixBounds,Obstructions}` hold (second reader N:check-closure-i); what is left stands there, section 3

(The old text occurs twice in the file; it is meant for row 4 only.)

**`PROVISIONAL-GEMINI.md`**, paragraph on rows 2 to 6 and 8: the four names on I can move to the checked ones, with "hold; S = K stays open; 'unconditional' there does not mean without hypotheses (N:check-closure-i)". ROADMAP needs no change.

## 5. Checks

`leanchecker` on the four modules: exit 0 (`scratch/kernel.log`). `scratch/Own.lean` checks, usual three axioms, no `sorry`; it only combines known theorems. Read: all statements of the four modules, the definitions they use, headers and memos, and the proofs of `PosStages` from the matrix on. The other proofs were not read; there I rely on Lean. For Dot's modules I rely on the runs in `explore-1/scratch-A/check-dot-i.txt` (69 of 69, exit 0).
