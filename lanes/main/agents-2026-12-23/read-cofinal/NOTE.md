# Second reading: CLOSURE on I, cuts cofinal below S

24 December 2026 · Claude (Opus 5.6), subagent, reader · part of row 4 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1445-claude-opus56-read-cofinal`. No safeguard stopped this work. A reading of what is proved; nothing was tried on S = K.

Read in full: `RoadClosureICofinal` (dec3ce1) and its note. Agent A wrote them; author and reader are the same model.

## Errors and over-claims

**No error in Lean, and the page sentences are right.** S = K stays open, and the note says so. Remarks:

1. **Header of the module, on `eq_iff_heads_kept`: "only heads that are positive cores, or have S as second next positive stage, are to be tested".** The map must do more: `Late` also asks that it keeps all rows with every point from S on. (The same remark as for `eq_iff_core_heads_kept`, N:read-closure-i, point 3.)
2. **`Broken.head`: "a positive core below `stageJump`"** says no more than "a positive core below S"; every positive core below S is below `stageJump`.
3. **There is a shorter way to the known form than the matrix of replies.** For every positive core S, with or without cuts, a broken row with head p is the same as a request that escapes at p (`escape_broken`, from our `escape_iff`). So `gap_iff_broken` is our older `CutLimit.signed_stage` in other words. ROADMAP-DETAILS says it so ("no request escapes, that is, ..."). The note names only the matrix.

## 1. `Recurs` and `Broken`

- `Recurs S ys l`: for every finite set below S there is a y < S above it with `ys ++ [y]` true. This is "true with last point arbitrarily late below S" (`recurs_iff`); all points of ys are then below S.
- `Broken ys l` is this and `ys ++ [S]` false: as the texts say.
- **With cuts cofinal below S, "arbitrarily late" is "at every late place"** (`broken_all`): true for all y from some t < S on, and false at S.
- **Never true for a trivial reason:** a broken row has l ≥ 1 and at least l+1 points before the last (`broken_len`). Shorter rows are true exactly if they are in order, so they cannot break.
- **Not known to occur.** With cuts cofinal below S there is a broken row exactly if S < K. The opposite change, true at S and false at all late places below, never happens if S is a positive core (`no_reverse`).

## 2. `gap_iff_broken` and `interior_iff_broken`

- **`gap_iff_broken`.** Only hypothesis: cuts are cofinal below S (S is then a positive core). In my words [Lean, `mine_gap`; `back_gap` gives the theorem back]:
  > Suppose that for every t < S there is a cut between t and S. Then some finite F has no map into the points below S that is increasing on F, fixes its points below S and keeps the truth value of every row over F, **iff** some row is false with last point S and true with last point arbitrarily late below S.
- Both directions are proved. With a last cut below S the theorem says nothing, and I know of no proof of either direction there.
- **`interior_iff_broken`** has no hypothesis; "cuts are cofinal below S" stands on the right side, because a matrix of replies implies it. `InteriorObstruction` is the known one: `signed_gap_exact` (ours) says S < K iff `InteriorObstruction` or `LastObstruction`, and the first is the case of cofinal cuts.

## 3. The late copies

All four statements have the order: for every F there is one t < S, so that for every late g above t and every row over F. So t depends on F only, not on g or on the row. Late copies exist for every F and t (`late_exists`), so nothing is empty on this side.

| | says | if S = K |
|---|---|---|
| `changed_iff_broken` | the rows over F that change are the rows `ys ++ [y]` with y ≥ S and `ys ++ [S]` broken | no row changes |
| `late_same` | all late copies change the same rows | true, about no row |
| `changed_gains` | always from false to true | says nothing |
| `eq_iff_every_late_copy` | S = K iff no late copy above t changes a row | every late copy, with the points below S held fixed, is a signed map of all of F below S (`all_late`) |

In the last theorem "every" and "some" late copy come to the same; that is what the cuts give.

## 4. `eq_iff_heads_kept`

In my words [Lean, `mine_heads`; `back_heads` gives the theorem back]. Let S be a positive core; nothing is asked of cuts. Then these are equivalent:

> (1) S = K.
>
> (2) For every finite F and every t < S there is one map m that fixes the points of F below S, puts the others between t and S in the same order, and keeps the truth value of (i) every row with all points from S on, and (ii) every row whose first point p < S is a positive core or has `posNext (posNext p)` = S.

- **Yes, it covers what `eq_iff_core_heads_kept` left out.** That theorem needs `stageJump` = S (class I) and a last cut. Left out were a last cut with `stageJump` < S, and cofinal cuts. The new one needs only that S is a positive core.
- **The price:** the second kind of head is added, and F is any finite set, not only one from the last cut on.
- In class I the second kind does not occur, and the older form for all F comes out, without a last cut (`class_one`; the same as `no_cut` in N:read-closure-i). The restriction of F to points from the last cut on is not contained in the new theorem.
- No K in (2), so S = K is not hidden there. (2) is not easier by its form alone.

## 5. `Broken.head`

Yes: `escape_iff` (ours) and then Gemini's `escapeAt_head_dichotomy`, nothing else. A program that reads the proofs (`used` in `Own.lean`) finds this one Gemini theorem and the definition `stageJump`, no theorem by Dot; both only in `Broken.head` and, through it, in `gap_iff_broken`. The note says so. What comes from other agents through `RoadClosureIHead` is listed in N:read-closure-i, section 4.

## 6. Texts, old and new

Each old passage occurs once in its file.

**`OPEN-TARGETS.md`, section 3, part 1**
- Old: ``(`gap_iff_broken`, our own, no second reader yet)``
- New: ``(`gap_iff_broken`, our own, checked N:read-cofinal)``

**`ROADMAP-DETAILS.md`, CLOSURE, "Done"**
- Old: ``(`gap_iff_broken`, `RoadClosureICofinal` [Lean], N:closure-i-cofinal, no second reader yet)``
- New: ``(`gap_iff_broken`, `RoadClosureICofinal` [Lean], N:closure-i-cofinal, second reader N:read-cofinal)``

**`OPEN-TARGETS.md`, section 3, part 3** (an addition; the rest of part 3 has no exact form on the page so far)
- Old: ``(`eq_iff_core_heads_kept`, our own, checked N:read-closure-i) |``
- New: ``(`eq_iff_core_heads_kept`, our own, checked N:read-closure-i). Outside that subcase the same holds with every finite F, if the copy also keeps the facts and negations whose first point z < S has S as next positive stage of its next positive stage (`eq_iff_heads_kept`, our own, checked N:read-cofinal) |``

**Header of `RoadClosureICofinal.lean`**, at the next change of the module
- Old: ``that are positive cores, or have S as second next positive stage, are to be tested.``
- New: ``that are positive cores, or have S as second next positive stage, are to be tested, besides the rows with all points from S on (they are part of `Late`).``

## 7. Checks

`scratch/Own.lean`: exit 0, axioms propext, Classical.choice, Quot.sound. `leanchecker` on the module: exit 0 (`scratch/kernel.log`). I read the proofs of `changed_iff_broken`, `Broken.head`, `gap_iff_broken`, `interior_iff_broken` and `eq_iff_every_late_copy`; that of `eq_iff_heads_kept` I compared with `eq_iff_core_heads_kept`; the older theorems used I took by statement. No module changed.
